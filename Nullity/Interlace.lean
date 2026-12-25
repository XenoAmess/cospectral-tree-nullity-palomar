module

public import Nullity.Induced
public import Nullity.Aggregate

@[expose] public section

noncomputable section

namespace Nullity.Tree

open Polynomial Induced

namespace Induced

private def P (q : ℤ) (s : Stat) : ℤ[X] :=
  C (q - 1) ^ s.lost * (C q - C (q - 1) * X) ^ s.pairs * X ^ s.nullity

private def A (q : ℤ) (s : Stat) : ℤ[X] :=
  if s.active then C (q - 1) ^ s.lost * (C q - C (q - 1) * X) ^ s.pairs * X ^ s.hidden else 0

private theorem P_join (q : ℤ) (s t : Stat) :
    P q (s.join t) = P q s * P q t + (1-X)*(C q+X)*A q s*A q t := by
  cases s with | mk i _ _ _ =>
    cases t with | mk j _ _ _ =>
      cases i <;> cases j <;>
        simp [P, A, Stat.join, Stat.nullity, pow_add, map_sub] <;> ring

private theorem A_join (q : ℤ) (s t : Stat) :
    A q (s.join t) = A q s * (P q t - X * A q t) := by
  cases s with | mk i _ _ _ =>
    cases t with | mk j _ _ _ =>
      cases i <;> cases j <;>
        simp [P, A, Stat.join, Stat.nullity, pow_add] <;> ring_nf
      simp

private theorem sum_link (a b : Tree) (f : Stat → ℤ[X]) :
    (∑ d : (a.link b).V → Bool, f (stat (a.link b) d)) =
    ∑ g : a.V → Bool, ∑ h : b.V → Bool, f ((stat a g).join (stat b h)) := by
  rw [← Fintype.sum_prod_type (fun d : (a.V → Bool) × (b.V → Bool) =>
    f ((stat a d.1).join (stat b d.2)))]
  let e : ((a.link b).V → Bool) ≃ (a.V → Bool) × (b.V → Bool) :=
    Equiv.sumArrowEquivProdArrow a.V b.V Bool
  apply Fintype.sum_equiv e
  intro d
  rw [stat]
  rfl

private theorem sum_tip (f : Stat → ℤ[X]) :
    (∑ d : tip.V → Bool, f (stat tip d)) =
      f ⟨true, 0, 0, 0⟩ + f ⟨false, 1, 0, 0⟩ := by
  erw [← (Equiv.funUnique Unit Bool).symm.sum_comp, Fintype.sum_bool]
  rfl

private theorem sum_pair (q : ℤ) (a : Tree) :
    law q a = (∑ d : a.V → Bool, P q (stat a d), ∑ d : a.V → Bool, A q (stat a d)) := by
  induction a with
  | tip =>
    rw [law, sum_tip, sum_tip]
    simp [P, A, Stat.nullity, add_comm]
  | link a b ha hb =>
    rw [law, ha, hb, sum_link, sum_link]
    refine Prod.ext ?_ ?_
    · simp only [P_join, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    · simp only [A_join, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul]

end Induced

theorem law_interlace (q : ℤ) (a : Tree) :
    (law q a).1 = ∑ d : a.V → Bool,
      C (q - 1) ^ (a.size - Fintype.card {i // d i = true}) *
      (C q - C (q - 1) * X) ^ ((induced a d).rank / 2) *
      X ^ Module.finrank (ZMod 2) (LinearMap.ker (Matrix.toLin' (induced a d))) := by
  rw [sum_pair]
  apply Finset.sum_congr rfl
  intro d _
  rw [stat_nullity, stat_rank, (stat_sizes a d).2]
  simp [P]

theorem kernel_interlace (K : Type) [Field K] [DecidableEq K] [Fintype K] (a : Tree) :
    (∑ d : a.V → K, (X : ℤ[X]) ^ Module.finrank K
      (LinearMap.ker (Matrix.toLin' (perturb a d)))) =
    ∑ d : a.V → Bool,
      C ((Fintype.card K : ℤ) - 1) ^ (a.size - Fintype.card {i // d i = true}) *
      (C (Fintype.card K : ℤ) - C ((Fintype.card K : ℤ) - 1) * X) ^ ((induced a d).rank / 2) *
      X ^ Module.finrank (ZMod 2) (LinearMap.ker (Matrix.toLin' (induced a d))) := by
  rw [← law_interlace, law_eq_sums, ← sumLaw_eq_kernel]

end Nullity.Tree
