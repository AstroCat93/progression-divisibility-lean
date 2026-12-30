import Lean.Replay
import Lean.Util.Path
import Lean.Util.CollectAxioms

/-!
# Replay the project constants into a fresh kernel environment

Invoke from the project root after lake build. Only external dependencies
are imported into the initial environment. No project module is imported
by this file. We inspect the built data with Lean's own module reader.
-/
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let mut paths : Array Name := #[`Detectors]
  for entry in ← System.FilePath.readDir "Detectors" do
    if entry.path.extension == some "lean" then
      let some base := entry.path.fileStem | throw (IO.userError "Missing module name")
      paths := paths.push (`Detectors ++ Name.mkSimple base)
  let mut sources : Std.HashMap Name ConstantInfo := {}
  let mut dataByModule : Array (Name × ModuleData) := #[]
  let mut upstream : Array Import := #[]
  let mut skipped : Array Name := #[]
  let mut duplicated : Array Name := #[]
  for moduleName in paths do
    let (data, _) ← readModuleData (← findOLean moduleName)
    dataByModule := dataByModule.push (moduleName,data)
    for dep in data.imports do
      if (`Detectors).isPrefixOf dep.module then
        unless paths.contains dep.module do throw <| IO.userError s!"Missing source {dep.module}"
      else if !upstream.any (fun t => t.module == dep.module) then
        upstream := upstream.push dep
    for ci in data.constants do
      -- Compiler internals never enter the environment used for this check.
      if ci.isUnsafe || (ci.isPartial && ci.name.toString.endsWith "._unsafe_rec") then
        skipped := skipped.push ci.name
        continue
      if ci.isPartial then throw <| IO.userError s!"Partial declaration {ci.name}"
      if ci matches .axiomInfo _ then throw <| IO.userError s!"Unexpected project postulate {ci.name}"
      if let some prior := sources[ci.name]? then
        -- The compiler can generate the same equational lemma in two files.
        unless prior.isTheorem && ci.isTheorem && prior.levelParams == ci.levelParams &&
            prior.type == ci.type && prior.value? == ci.value? do
          throw <| IO.userError s!"Conflicting declaration {ci.name}"
        duplicated := duplicated.push ci.name
      sources := sources.insert ci.name ci
  IO.println s!"Project modules including root {paths.size}. Stored declarations {sources.size}."
  IO.println s!"Omitted compiler-only symbols {skipped.size}. Identical repeated theorems {duplicated}."
  -- Require every name appearing in the per-theorem audit to be a theorem in the replay map.
  let audit ← IO.FS.readFile "Audit.lean"
  let marker := "#print axioms "
  let mut total := 0
  for line in audit.splitOn "\n" do
    if line.startsWith marker then
      let n := (line.drop marker.length).toName
      let some decl := sources[n]? | throw <| IO.userError s!"Name outside the replay map {n}"
      unless decl.isTheorem do throw <| IO.userError s!"Expected a theorem {n}"
      total := total + 1
  if total = 0 then throw <| IO.userError "Empty theorem inventory"
  IO.println s!"Named source theorems in the replay map {total}."
  let external ← importModules upstream {} (trustLevel := 0)
  if external.header.moduleNames.any ((`Detectors).isPrefixOf ·) then
    throw <| IO.userError "A project module entered the imported dependencies"
  for (n,_) in sources.toList do
    if external.contains n then throw <| IO.userError s!"Existing declaration {n}"
  IO.println s!"External modules {external.header.moduleNames.size}. Trust level {external.header.trustLevel}."
  -- Respect source module boundaries. Two different modules may generate
  -- private helper names with the same unqualified spelling. The elaborator
  -- keeps a per-module index of such names. Keep the checked kernel environment
  -- while starting a fresh elaborator index after each replay.
  let mut checked := external
  let mut done : NameSet := {}
  let mut count := 0
  for _ in [:paths.size] do
    if count = paths.size then break
    let before := count
    for (mod,data) in dataByModule do
      if done.contains mod then continue
      unless data.imports.all (fun d => !(`Detectors).isPrefixOf d.module || done.contains d.module) do
        continue
      let mut group : Std.HashMap Name ConstantInfo := {}
      for ci in data.constants do
        if sources.contains ci.name && (checked.toKernelEnv.find? ci.name).isNone then
          group := group.insert ci.name ci
      let updated ← checked.replay group
      checked := Environment.ofKernelEnv updated.toKernelEnv
      for (name,_) in group.toList do
        unless (checked.toKernelEnv.find? name).isSome do
          throw <| IO.userError s!"Failed to replay {name} in {mod}"
      done := done.insert mod
      count := count + 1
    if count = before then throw <| IO.userError "No further module can be replayed"
  unless count = paths.size do throw <| IO.userError "Incomplete module traversal"
  let names := sources.toList.map Prod.fst
  for (name,expected) in sources.toList do
    let some actual := checked.toKernelEnv.find? name
      | throw <| IO.userError s!"Missing replayed declaration {name}"
    unless actual.type == expected.type && actual.levelParams == expected.levelParams do
      throw <| IO.userError s!"Changed signature {name}"
  let (_,st) := ((names.forM Lean.CollectAxioms.collect).run checked).run {}
  IO.println s!"Dependencies of {names.length} replayed declarations {st.axioms}"
  for a in st.axioms do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
      throw <| IO.userError s!"Unexpected dependency {a}"
  IO.println "Kernel replay passed."
