import LeanChecker.Replay

/-! Independent kernel replay of a collection of project modules.
Run from the project root with the library modules on LEAN_PATH. -/
open Lean

unsafe def main (args : List String) : IO Unit := do
  if args.isEmpty then throw <| IO.userError "Pass all library module names as arguments"
  let names := args.map String.toName
  let mut deps : Array Import := #[]
  let mut cs : Std.HashMap Name ConstantInfo := {}
  let mut count := 0
  for name in names do
    let file ← findOLean name
    let parts ← readModuleDataParts #[file]
    if h : parts.size = 0 then throw <| IO.userError s!"Missing {name}" else
    let m := parts[0].1
    for dep in m.imports do
      if !names.contains dep.module && !(deps.any fun d => d.module == dep.module) then
        deps := deps.push dep
    for c in m.constants do
      if c.isAxiom then throw <| IO.userError s!"Local axiom {c.name}"
      if (match c with | .thmInfo _ => true | _ => false) then count := count + 1
      cs := cs.insert c.name c
  IO.println s!"Replaying {names.length} modules with {count} theorem entries."
  let env ← importModules deps {} 0
  for name in names do
    if env.header.moduleNames.contains name then
      throw <| IO.userError s!"Unexpected preexisting project module {name}"
  let checked ← env.replay' cs
  for (n, c) in cs do
    if (match c with | .thmInfo _ => true | _ => false) && (checked.toKernelEnv.find? n).isNone then
      throw <| IO.userError s!"Theorem absent after replay {n}"
  IO.println "Kernel replay passed."
