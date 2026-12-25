module

public import Nullity.Tree
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Polynomial.BigOperators

@[expose] public section

noncomputable section

namespace Nullity.Tree

open Polynomial

variable {K : Type} [Field K] [DecidableEq K]

variable (K) [Fintype K]

end Nullity.Tree
