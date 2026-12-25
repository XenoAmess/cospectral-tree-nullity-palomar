module

public import Nullity.Mean
public import Nullity.Lipschitz
public import Nullity.Aggregate
public import Nullity.Spectrum
public import Mathlib.Algebra.BigOperators.Expect

@[expose] public section

namespace Nullity.Tree

open Polynomial

open scoped BigOperators

theorem expect_dim (K : Type) [Field K] [DecidableEq K] [Fintype K] (a : Tree) :
    (@Finset.expect (a.V → K) ℝ Real.instAddCommMonoid
    (@Algebra.toModule NNRat ℝ instCommSemiringNNRat Real.semiring
      (@DivisionSemiring.toNNRatAlgebra ℝ
        (@Semifield.toDivisionSemiring ℝ (@Field.toSemifield ℝ Real.instField))
        (@IsStrictOrderedRing.toCharZero ℝ Real.semiring Real.partialOrder
          Real.instIsStrictOrderedRing))) Finset.univ (fun d => dim K a d)) = mean (Fintype.card K) a := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fun, card_V, mean, law_eq_sums K,
    sumLaw_eq_kernel]
  simp [dim, derivative_X_pow, eval_finsetSum]

end Nullity.Tree
