import Detectors.Requests

/-!
# A small command-line calculator

For example, sh scripts/gcd.sh all 16 7
-/
open Detector

private def usage : IO UInt32 := do
  IO.eprintln "Use sh scripts/gcd.sh WEIGHT STEP SHIFT"
  IO.eprintln "WEIGHT must be all or an even integer at least 6. STEP must be positive."
  IO.eprintln "Use sh scripts/gcd.sh examples for a short self-test."
  return 2

private def runExamples : IO UInt32 := do
  for (k,a,b,n) in Detector.examples do
    let some m := evaluate k a b | throw (IO.userError "Rejected a valid example")
    unless m = n do throw (IO.userError s!"Expected {n}, obtained {m}")
    IO.println s!"{k} {a} {b} -> {m}"
  for (k,a) in ([("5",2),("7",2),("0",1),("all",0),("abc",5)] : List (String × ℕ)) do
    unless (evaluate k a 1).isNone do throw (IO.userError "Accepted invalid input")
  return 0

def main (args : List String) : IO UInt32 := do
  match args with
  | ["examples"] => runExamples
  | [k,a,b] =>
    let some A := a.toNat? | usage
    let some B := b.toInt? | usage
    let some n := evaluate k A B | usage
    IO.println n
    return 0
  | _ => usage
