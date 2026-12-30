module

public import Lean
/-! Kernel-level axiom sweep over EVERY constant (public, private, auto-generated) of the
`TCLGnp` and `Audit` modules. Loads the full private `.olean` data, walks type and value of
every reachable constant, and fails unless the reachable axioms are contained in
`{propext, Classical.choice, Quot.sound}`. -/

@[expose] public section
open Lean

partial def visit (env : Environment) (todo : Array Name) (seen : Std.HashSet Name) (ax : NameSet) :
    Std.HashSet Name × NameSet := Id.run do
  let mut todo := todo
  let mut seen := seen
  let mut ax := ax
  while todo.size > 0 do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    match env.find? n with
    | none => ax := ax.insert (`MISSING ++ n)
    | some ci =>
      if let .axiomInfo _ := ci then ax := ax.insert n
      let mut used := ci.type.getUsedConstants
      if let some v := ci.value? (allowOpaque := true) then used := used ++ v.getUsedConstants
      if let .inductInfo i := ci then used := used ++ i.ctors.toArray
      for m in used do
        if !seen.contains m then todo := todo.push m
  return (seen, ax)

def isInternalName (n : Name) : Bool := (privateToUserName n).isInternalDetail

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let roots := args.toArray.map String.toName
  let env ← importModules (roots.map fun m => { module := m }) {}
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut total := 0
  let mut pubThm := 0; let mut privThm := 0; let mut defs := 0; let mut aux := 0; let mut other := 0
  let mut mods := 0
  let mut names : Array Name := #[]
  for (m, d) in env.header.moduleNames.zip env.header.moduleData do
    let r := m.getRoot
    if r == `TCLGnp || r == `Audit then
      mods := mods + 1
      for n in d.constNames do
        total := total + 1
        names := names.push n
        let some ci := env.find? n | throw <| IO.userError s!"not in environment: {n}"
        if ci matches .axiomInfo _ then throw <| IO.userError s!"PROJECT AXIOM: {n} in {m}"
        if isInternalName n then aux := aux + 1
        else match ci with
          | .thmInfo _ => if isPrivateName n then privThm := privThm + 1 else pubThm := pubThm + 1
          | .defnInfo _ => defs := defs + 1
          | _ => other := other + 1
  let (seen, ax) := visit env names {} {}
  IO.println s!"project modules: {mods}"
  IO.println s!"project constants swept: {total} (public theorems {pubThm}, private {privThm}, definitions {defs}, auxiliary {aux}, other {other})"
  IO.println s!"constants reachable including Mathlib and core: {seen.size}"
  IO.println s!"axioms reachable: {ax.toList}"
  let bad := ax.toList.filter fun a => !allowed.contains a
  if bad.isEmpty then IO.println "AXIOM SWEEP PASSED"
  else throw <| IO.userError s!"AXIOM SWEEP FAILED: {bad}"
