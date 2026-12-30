#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
# Exactly the direct mathlib imports in Detectors/*.lean, plus their closure.
lake exe cache get \
  Mathlib.Data.Nat.Lattice \
  Mathlib.Data.ZMod.Basic \
  Mathlib.FieldTheory.Finite.Basic \
  Mathlib.NumberTheory.ArithmeticFunction \
  Mathlib.NumberTheory.LSeries.PrimesInAP \
  Mathlib.NumberTheory.LegendreSymbol.Basic \
  Mathlib.NumberTheory.Multiplicity \
  Mathlib.NumberTheory.Padics.PadicVal.Basic \
  Mathlib.Tactic.FinCases \
  Mathlib.Tactic.GCongr \
  Mathlib.Tactic.IntervalCases \
  Mathlib.Tactic.Linarith \
  Mathlib.Tactic.LinearCombination \
  Mathlib.Tactic.NormNum \
  Mathlib.Tactic.Positivity \
  Mathlib.Tactic.Push \
  Mathlib.Tactic.Ring \
  Mathlib.Tactic.Zify
