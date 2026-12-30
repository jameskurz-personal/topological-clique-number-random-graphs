#!/usr/bin/env bash
# lean/verify_all.sh: 4-gate Lean 4.37.0 verification for TCLGnp.
set -euo pipefail

DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$DIR"
export PATH="$HOME/.elan/bin:$PATH"

SKIP_BUILD=0
BUILD_ONLY=0
JOBS=""
while [[ $# -gt 0 ]]; do
  case "$1" in
    --skip-build) SKIP_BUILD=1 ;;
    --build-only) BUILD_ONLY=1 ;;
    --keep-build) ;;
    --jobs) shift; JOBS="${1:-}" ;;
    --jobs=*) JOBS="${1#--jobs=}" ;;
    *) echo "Unknown option: $1" >&2; exit 2 ;;
  esac
  shift
done

echo "=== Gate 1: Toolchain and source hygiene ==="
TOOLCHAIN="$(tr -d '[:space:]' <lean-toolchain)"
[[ "$TOOLCHAIN" == "leanprover/lean4:v4.37.0" ]] || { echo "FAIL: expected v4.37.0, got $TOOLCHAIN" >&2; exit 1; }
LEAN_FILES=(TCLGnp.lean TCLGnp/DeterministicCore.lean TCLGnp/ProbabilityCore.lean Audit.lean)
for f in "${LEAN_FILES[@]}"; do
  head -n 1 "$f" | grep -qx 'module' || { echo "FAIL: $f missing 'module' header" >&2; exit 1; }
  if grep -En '\b(sorry|admit|native_decide|implemented_by|extern|unsafe|sorryAx|ofReduceBool|trustCompiler)\b' "$f" >/dev/null; then
    echo "FAIL: forbidden token in $f" >&2
    grep -En '\b(sorry|admit|native_decide|implemented_by|extern|unsafe|sorryAx|ofReduceBool|trustCompiler)\b' "$f" >&2
    exit 1
  fi
  if grep -En '^\s*axiom\b' "$f" >/dev/null; then
    echo "FAIL: custom axiom declaration in $f" >&2
    exit 1
  fi
done
echo "  PASS: All ${#LEAN_FILES[@]} files have 'module' headers and zero forbidden tokens."

if [[ "$SKIP_BUILD" -eq 0 ]]; then
  echo "=== Gate 2: Strict build (lake build --wfail) ==="
  if [[ -n "$JOBS" ]]; then
    LEAN_NUM_THREADS="$JOBS" lake build --wfail
  else
    lake build --wfail
  fi
  echo "  PASS: lake build --wfail succeeded with zero warnings."
fi

if [[ "$BUILD_ONLY" -eq 1 ]]; then
  echo "Build-only mode complete (Gates 1-2 passed)."
  exit 0
fi

echo "=== Gate 3: Independent kernel replay (leanchecker -v) ==="
if [[ -n "$JOBS" ]]; then
  LEAN_NUM_THREADS="$JOBS" lake env leanchecker -v TCLGnp.DeterministicCore TCLGnp.ProbabilityCore TCLGnp Audit
else
  lake env leanchecker -v TCLGnp.DeterministicCore TCLGnp.ProbabilityCore TCLGnp Audit
fi
echo "  PASS: leanchecker -v replayed all 4 modules cleanly."

echo "=== Gate 4: Axiom audit (Audit.lean + AxiomSweep.lean) ==="
AUDIT_OUT="$(lake env lean Audit.lean 2>&1)"
if printf '%s\n' "$AUDIT_OUT" | grep -E '(^|[[:space:]])(warning|error):|sorryAx' >/dev/null; then
  echo "FAIL: warning/error/sorryAx in Audit.lean output" >&2
  printf '%s\n' "$AUDIT_OUT" >&2
  exit 1
fi
AX_COUNT="$(printf '%s\n' "$AUDIT_OUT" | grep -Ec '(depends on axioms:|does not depend on any axioms)')"
EXPECTED_COUNT="$(grep -Ec '^#print axioms ' Audit.lean)"
if [[ "$AX_COUNT" -ne "$EXPECTED_COUNT" ]]; then
  echo "FAIL: expected $EXPECTED_COUNT audited declarations, saw $AX_COUNT" >&2
  printf '%s\n' "$AUDIT_OUT" >&2
  exit 1
fi
if printf '%s\n' "$AUDIT_OUT" | grep "depends on axioms:" | grep -Ev '\[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$' >/dev/null; then
  echo "FAIL: non-standard axiom detected!" >&2
  printf '%s\n' "$AUDIT_OUT" | grep "depends on axioms:" >&2
  exit 1
fi
SWEEP_OUT="$(lake env lean --run tools/AxiomSweep.lean TCLGnp Audit 2>&1)"
printf '%s\n' "$SWEEP_OUT"
printf '%s\n' "$SWEEP_OUT" | grep -q 'AXIOM SWEEP PASSED' || { echo "FAIL: AxiomSweep failed" >&2; exit 1; }
echo "  PASS: All $AX_COUNT audited declarations + full reachable sweep use strictly [propext, Classical.choice, Quot.sound]."
echo "ALL 4 LEAN GATES PASSED."
