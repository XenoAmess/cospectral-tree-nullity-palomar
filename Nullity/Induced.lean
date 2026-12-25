module

public import Nullity.Kernel
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

noncomputable section

namespace Nullity.Tree

open scoped Classical

namespace Induced

theorem Stat.boundary_join (s t : Stat) :
    (s.join t).boundary = combine s.boundary t.boundary := by
  cases s with | mk i _ _ _ =>
    cases t with | mk j _ _ _ =>
      cases i <;> cases j <;> simp [Stat.join, Stat.boundary, combine]

theorem Stat.exponent_boundary (s : Stat) : exponent s.boundary = s.nullity := by
  cases s with | mk i _ _ _ =>
    cases i <;> simp [exponent, Stat.boundary, Stat.nullity]

theorem Stat.join_size (s t : Stat) :
    2 * (s.join t).pairs + (s.join t).nullity =
      (2 * s.pairs + s.nullity) + (2 * t.pairs + t.nullity) := by
  cases s with | mk i _ _ _ =>
    cases t with | mk j _ _ _ =>
      cases i <;> cases j <;> simp [Stat.join, Stat.nullity] <;> omega

theorem stat_sizes (a : Tree) (d : a.V → Bool) :
    Fintype.card {i // d i = true} = 2 * (stat a d).pairs + (stat a d).nullity ∧
    a.size = Fintype.card {i // d i = true} + (stat a d).lost := by
  induction a with
  | tip =>
    rw [Fintype.card_subtype, Finset.card_eq_sum_ones, Finset.sum_filter]
    erw [Fintype.sum_unique (ι := Unit)]
    change (if d () then (1 : ℕ) else 0) = _ ∧ _
    cases h : d () <;> simp [size, stat, Stat.nullity, h]
  | link a b ha hb =>
    specialize ha (fun i => d (.inl i))
    specialize hb (fun i => d (.inr i))
    rw [Fintype.card_subtype, Finset.card_eq_sum_ones, Finset.sum_filter] at ha hb ⊢
    erw [Fintype.sum_sum_type (α₁ := a.V) (α₂ := b.V)]
    rw [stat, Stat.join_size, size]
    exact ⟨congrArg₂ (· + ·) ha.1 hb.1, by
      rw [ha.2, hb.2]
      simp only [Stat.join]
      omega⟩

private def row (a : Tree) (f : a.V → ZMod 2) (i : a.V) : ZMod 2 :=
  ∑ j, if a.edge i j then f j else 0

private theorem row_inl (a b : Tree) (f : (a.link b).V → ZMod 2) (i : a.V) :
    row (a.link b) f (.inl i) = row a (fun z => f (.inl z)) i +
        if i = a.root then f (.inr b.root) else 0 := by
  unfold row
  erw [Fintype.sum_sum_type (α₁ := a.V) (α₂ := b.V)]
  by_cases h : i = a.root <;> simp [edge, h]
  rfl

private theorem row_inr (a b : Tree) (f : (a.link b).V → ZMod 2) (i : b.V) :
    row (a.link b) f (.inr i) = row b (fun z => f (.inr z)) i +
        if i = b.root then f (.inl a.root) else 0 := by
  unfold row
  erw [Fintype.sum_sum_type (α₁ := a.V) (α₂ := b.V)]
  by_cases h : i = b.root <;> simp [edge, h, add_comm]
  rfl

private def system (a : Tree) (d : a.V → Bool) (f : a.V → ZMod 2) (u : ZMod 2) : Prop :=
  ∀ i, if d i then row a f i = (if i = a.root then u else 0) else f i = 0

private def solves (a : Tree) (d : a.V → Bool) (f : a.V → ZMod 2) (x u : ZMod 2) : Prop :=
  f a.root = x ∧ system a d f u

private def count (a : Tree) (d : a.V → Bool) (x u : ZMod 2) : ℕ :=
  ∑ f : a.V → ZMod 2, if solves a d f x u then 1 else 0

private theorem solves_link (a b : Tree) (d : (a.link b).V → Bool)
    (f : (a.link b).V → ZMod 2) (x u : ZMod 2) :
    solves (a.link b) d f x u ↔
      solves a (fun z => d (.inl z)) (fun z => f (.inl z)) x (u - f (.inr b.root)) ∧
      solves b (fun z => d (.inr z)) (fun z => f (.inr z)) (f (.inr b.root)) (-x) := by
  unfold solves system
  change f (.inl a.root) = x ∧ (∀ i : a.V ⊕ b.V, if d i then row (a.link b) f i =
    (if i = .inl a.root then u else 0) else f i = 0) ↔ _
  rw [Sum.forall]
  by_cases hx : f (.inl a.root) = x
  · simp only [hx, true_and, row_inl, row_inr, Sum.inl.injEq, reduceCtorEq, ↓reduceIte]
    apply and_congr
    · apply forall_congr'
      intro i
      by_cases h : i = a.root <;> simp [h, eq_sub_iff_add_eq]
    · apply forall_congr'
      intro i
      by_cases h : i = b.root <;> simp [h, ← eq_neg_iff_add_eq_zero]
  · simp [hx]

private theorem count_link (a b : Tree) (d : (a.link b).V → Bool) (x u : ZMod 2) :
    count (a.link b) d x u = ∑ y : ZMod 2,
      count a (fun z => d (.inl z)) x (u - y) *
      count b (fun z => d (.inr z)) y (-x) := by
  unfold count
  erw [← (Equiv.sumArrowEquivProdArrow a.V b.V (ZMod 2)).symm.sum_comp,
    Fintype.sum_prod_type]
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (γ := ZMod 2)]
  apply Finset.sum_congr rfl
  intro g _
  rw [Finset.sum_comm (γ := ZMod 2)]
  apply Finset.sum_congr rfl
  intro h _
  rw [Fintype.sum_eq_single (h b.root)]
  · have hsplit (p r s : Prop) [Decidable p] [Decidable r] [Decidable s]
        (hp : p ↔ r ∧ s) :
        (if p then 1 else 0 : ℕ) = (if r then 1 else 0) * (if s then 1 else 0) := by
      by_cases hr : r <;> by_cases hs : s <;> simp [hp, hr, hs]
    apply hsplit
    exact solves_link a b d ((Equiv.sumArrowEquivProdArrow a.V b.V (ZMod 2)).symm (g, h)) x u
  · intro y hy
    simp [solves, Ne.symm hy]

private theorem count_tip (d : tip.V → Bool) (x u : ZMod 2) :
    count tip d x u = weight (stat tip d).boundary x u := by
  unfold count
  erw [← (Equiv.funUnique Unit (ZMod 2)).symm.sum_comp]
  rw [Fintype.sum_eq_single x]
  · cases h : d () <;>
      simp [solves, system, row, root, V, edge, stat, Stat.boundary, weight, h, eq_comm]
  · intro y hy
    simp [solves, root, hy]

private theorem count_weight (a : Tree) (d : a.V → Bool) (x u : ZMod 2) :
    count a d x u = weight (stat a d).boundary x u := by
  induction a generalizing x u with
  | tip => exact count_tip d x u
  | link a b ha hb =>
    simp only [count_link, stat, Stat.boundary_join, weight_combine, ha, hb]

private theorem row_restrict (a : Tree) (d : a.V → Bool) (f : a.V → ZMod 2)
    (h : ∀ i, d i ≠ true → f i = 0) (i : {i // d i = true}) :
    Matrix.toLin' (induced a d) (fun j => f j.val) i = row a f i.val := by
  rw [Matrix.toLin'_apply', Matrix.mulVecLin_apply, row,
    ← Fintype.sum_subtype_add_sum_subtype (fun j => d j = true)]
  have hzero : (∑ j : {j // ¬ d j = true}, if a.edge i.val j.val then f j.val else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    simp [h j.val j.property]
  rw [hzero, add_zero]
  simp [Matrix.mulVec, dotProduct, induced, ite_mul]

private theorem system_iff (a : Tree) (d : a.V → Bool) (f : a.V → ZMod 2) :
    system a d f 0 ↔ (∀ i, d i ≠ true → f i = 0) ∧
      (fun j => f j.val) ∈ LinearMap.ker (Matrix.toLin' (induced a d)) := by
  constructor
  · intro hs
    have h : ∀ i, d i ≠ true → f i = 0 := fun i hi => by simpa [hi] using hs i
    refine ⟨h, LinearMap.mem_ker.mpr ?_⟩
    funext i
    rw [row_restrict a d f h]
    simpa [i.property] using hs i.val
  · rintro ⟨h, hker⟩ i
    split
    · next hi =>
        have hr := congrFun (LinearMap.mem_ker.mp hker) ⟨i, hi⟩
        rw [row_restrict a d f h] at hr
        simpa using hr
    · exact h i ‹_›

private def restrictEquiv (a : Tree) (d : a.V → Bool) :
    {f // system a d f 0} ≃ LinearMap.ker (Matrix.toLin' (induced a d)) where
  toFun f := ⟨fun j => f.val j.val, ((system_iff a d f.val).mp f.property).2⟩
  invFun g := ⟨(fun i => if hi : d i = true then g.val ⟨i, hi⟩ else 0), by
    rw [system_iff]
    refine ⟨fun i hi => by simp [hi], ?_⟩
    have hm : (fun j : {i // d i = true} =>
        if hi : d j.val = true then g.val ⟨j.val, hi⟩ else 0) = g.val := by
      funext j
      simp [j.property]
    rw [hm]
    exact g.property⟩
  left_inv f := by
    apply Subtype.ext
    funext i
    by_cases hi : d i = true
    · simp [hi]
    · simp [hi, ((system_iff a d f.val).mp f.property).1 i hi]
  right_inv g := by
    apply Subtype.ext
    funext i
    simp [i.property]

theorem stat_nullity (a : Tree) (d : a.V → Bool) :
    Module.finrank (ZMod 2) (LinearMap.ker (Matrix.toLin' (induced a d))) = (stat a d).nullity := by
  apply (Nat.pow_right_inj (Fintype.one_lt_card (α := ZMod 2))).mp
  rw [← Stat.exponent_boundary, ← weight_sum, ← Module.card_eq_pow_finrank,
      ← Fintype.card_congr (restrictEquiv a d)]
  simp only [← count_weight, count]
  rw [Finset.sum_comm, Fintype.card_subtype, Finset.card_eq_sum_ones, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro f _
  rw [Fintype.sum_eq_single (f a.root)]
  · simp [solves]
  · intro x hx
    simp [solves, Ne.symm hx]

theorem stat_rank (a : Tree) (d : a.V → Bool) :
    (induced a d).rank = 2 * (stat a d).pairs := by
  have h := (Matrix.toLin' (induced a d)).finrank_range_add_finrank_ker
  rw [stat_nullity, Matrix.toLin'_apply', Matrix.finrank_range_mulVecLin, Module.finrank_pi,
    (stat_sizes a d).1] at h
  exact Nat.add_right_cancel h

end Induced

end Nullity.Tree
