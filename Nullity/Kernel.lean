module

public import Nullity.State
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

noncomputable section

namespace Nullity.Tree

open scoped Classical

variable {K : Type} [Field K] [DecidableEq K] [Fintype K]

theorem weight_combine (s t : Option K × ℕ) (x u : K) :
    weight (combine s t) x u = ∑ y : K, weight s x (u - y) * weight t y (-x) := by
  rcases s with ⟨_ | d, i⟩ <;> rcases t with ⟨_ | e, j⟩
  · simp [combine, weight, mul_ite, pow_add, ite_mul]
  · by_cases hx : x = 0
    · subst x
      by_cases he : e = 0
      · subst e
        simp [combine, weight, pow_add, mul_comm]
      · simp [combine, weight, he, mul_ite, pow_add]
    · simp [combine, weight, hx]
  · simp [combine, weight, mul_ite, pow_add, ite_mul]
  · have h : ∀ y : K, u - y = d * x ↔ y = u - d * x := by
      intro y
      rw [sub_eq_iff_eq_add, eq_sub_iff_add_eq', eq_comm]
    by_cases he : e = 0
    · subst e
      simp [combine, weight, h, ite_mul, pow_add]
    · have g : -x = e * (u - d * x) ↔ u = (d - e⁻¹) * x := by
        rw [← mul_right_inj' (inv_ne_zero he), inv_mul_cancel_left₀ he, mul_neg, eq_comm,
          sub_eq_iff_eq_add, sub_mul, sub_eq_add_neg, add_comm]
      simp only [combine, he, ↓reduceIte, weight, h, ite_mul, zero_mul, Fintype.sum_ite_eq']
      simp [pow_add, g, mul_ite]

theorem weight_sum (s : Option K × ℕ) :
    ∑ x : K, weight s x 0 = Fintype.card K ^ exponent s := by
  rcases s with ⟨_ | d, i⟩
  · simp [weight, exponent]
  · by_cases h : d = 0
    · simp [weight, exponent, h, pow_add, mul_comm]
    · simp [weight, exponent, h]

omit [DecidableEq K] [Fintype K] in

section

private def row (a : Tree) (d f : a.V → K) (i : a.V) : K :=
  (∑ j, if a.edge i j then f j else 0) + d i * f i

private theorem row_eq (a : Tree) (d f : a.V → K) (i : a.V) :
    Matrix.toLin' (perturb a d) f i = row a d f i := by
  rw [perturb, Matrix.toLin'_apply', Matrix.mulVecLin_apply, Matrix.add_mulVec,
    Pi.add_apply, Matrix.mulVec_diagonal]
  simp [row, Matrix.mulVec, dotProduct, ite_mul]

private theorem row_inl (a b : Tree) (d f : (a.link b).V → K) (i : a.V) :
    row (a.link b) d f (.inl i) =
      row a (fun z => d (.inl z)) (fun z => f (.inl z)) i +
        if i = a.root then f (.inr b.root) else 0 := by
  unfold row
  erw [Fintype.sum_sum_type (α₁ := a.V) (α₂ := b.V)]
  by_cases h : i = a.root <;> simp [edge, h, add_right_comm]
  rfl

private theorem row_inr (a b : Tree) (d f : (a.link b).V → K) (i : b.V) :
    row (a.link b) d f (.inr i) =
      row b (fun z => d (.inr z)) (fun z => f (.inr z)) i +
        if i = b.root then f (.inl a.root) else 0 := by
  unfold row
  erw [Fintype.sum_sum_type (α₁ := a.V) (α₂ := b.V)]
  by_cases h : i = b.root <;> simp [edge, h, add_comm, add_left_comm]
  rfl

private def solves (a : Tree) (d f : a.V → K) (x u : K) : Prop :=
  f a.root = x ∧ ∀ i, row a d f i = if i = a.root then u else 0

end

private def count (a : Tree) (d : a.V → K) (x u : K) : ℕ :=
  ∑ f : a.V → K, if solves a d f x u then 1 else 0

omit [DecidableEq K] [Fintype K] in

private theorem solves_link (a b : Tree) (d f : (a.link b).V → K) (x u : K) :
    solves (a.link b) d f x u ↔
      solves a (fun z => d (.inl z)) (fun z => f (.inl z)) x (u - f (.inr b.root)) ∧
      solves b (fun z => d (.inr z)) (fun z => f (.inr z)) (f (.inr b.root)) (-x) := by
  unfold solves
  change f (.inl a.root) = x ∧ (∀ i : a.V ⊕ b.V, row (a.link b) d f i =
    if i = .inl a.root then u else 0) ↔ _
  rw [Sum.forall]
  by_cases hx : f (.inl a.root) = x
  · simp only [hx, true_and, row_inl, row_inr, Sum.inl.injEq, reduceCtorEq, ↓reduceIte]
    apply and_congr
    · apply forall_congr'
      intro i
      by_cases h : i = a.root <;> simp [h, eq_sub_iff_add_eq]
    · apply forall_congr'
      intro i
      by_cases h : i = b.root <;> simp [h, eq_neg_iff_add_eq_zero]
  · simp [hx]

omit [DecidableEq K] in

private theorem count_link (a b : Tree) (d : (a.link b).V → K) (x u : K) :
    count (a.link b) d x u = ∑ y : K,
      count a (fun z => d (.inl z)) x (u - y) *
      count b (fun z => d (.inr z)) y (-x) := by
  unfold count
  erw [← (Equiv.sumArrowEquivProdArrow a.V b.V K).symm.sum_comp,
    Fintype.sum_prod_type]
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (γ := K)]
  apply Finset.sum_congr rfl
  intro g _
  rw [Finset.sum_comm (γ := K)]
  apply Finset.sum_congr rfl
  intro h _
  rw [Fintype.sum_eq_single (h b.root)]
  · have hsplit (p r s : Prop) [Decidable p] [Decidable r] [Decidable s]
        (hp : p ↔ r ∧ s) :
        (if p then 1 else 0 : ℕ) = (if r then 1 else 0) * (if s then 1 else 0) := by
      by_cases hr : r <;> by_cases hs : s <;> simp [hp, hr, hs]
    apply hsplit
    exact solves_link a b d ((Equiv.sumArrowEquivProdArrow a.V b.V K).symm (g, h)) x u
  · intro y hy
    simp [solves, Ne.symm hy]

private theorem count_tip (d : tip.V → K) (x u : K) :
    count tip d x u = weight (state tip d) x u := by
  unfold count
  erw [← (Equiv.funUnique Unit K).symm.sum_comp]
  rw [Fintype.sum_eq_single x]
  · have he : (∀ i : Unit, u = d i * x) ↔ u = d () * x := ⟨fun h => h (), fun h _ => h⟩
    simp [solves, row, root, V, edge, state, weight, eq_comm, he]
  · intro y hy
    simp [solves, root, V, hy]

private theorem count_weight (a : Tree) (d : a.V → K) (x u : K) :
    count a d x u = weight (state a d) x u := by
  induction a generalizing x u with
  | tip => exact count_tip d x u
  | link a b ha hb => simp only [count_link, state, weight_combine, ha, hb]

theorem exponent_eq_finrank (a : Tree) (d : a.V → K) :
    exponent (state a d) = Module.finrank K (LinearMap.ker (Matrix.toLin' (perturb a d))) := by
  apply (Nat.pow_right_inj (Fintype.one_lt_card (α := K))).mp
  rw [← weight_sum, ← Module.card_eq_pow_finrank]
  simp only [← count_weight, count]
  rw [Finset.sum_comm]
  change _ = Fintype.card {f : a.V → K // f ∈ LinearMap.ker (Matrix.toLin' (perturb a d))}
  rw [Fintype.card_subtype, Finset.card_eq_sum_ones, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro f _
  rw [Fintype.sum_eq_single (f a.root)]
  · simp only [solves, true_and, ite_self, LinearMap.mem_ker, funext_iff, row_eq,
      Pi.zero_apply]
  · intro x hx
    simp [solves, Ne.symm hx]

open Polynomial

theorem sumLaw_eq_kernel (K : Type) [Field K] [DecidableEq K] [Fintype K] (a : Tree) :
    sumLaw K a =
      ∑ d : a.V → K, (X : ℤ[X]) ^ Module.finrank K
        (LinearMap.ker (Matrix.toLin' (perturb a d))) := by
  simp only [sumLaw, exponent_eq_finrank]

end Nullity.Tree
