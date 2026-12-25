module

public import Nullity.Readout
public import Nullity.TwoWeights
public import Nullity.DegreePath
public import Nullity.Exponential

@[expose] public section

noncomputable section

namespace Nullity.Tree

open Polynomial Nullity.Weights

open scoped Classical

theorem shrub_change (q : ℤ) :
    (law q (shrub true)).1 - (law q (shrub false)).1 =
      (X - 1) * C (factor q) * X * (C q + X) ∧
    (law q (shrub true)).2 - (law q (shrub false)).2 = C (factor q) * X^2 := by
  constructor
  · rw [shrub, shrub, attachment, flow, law]
    ring
  · obtain ⟨hp, hu⟩ := sch_law q
    rw [sub_eq_iff_eq_add] at hu
    simp only [shrub, law, hp, hu]
    ring

theorem front_separates (q : ℤ) (hq : 2 ≤ q) (H : Tree) (m : ℕ) :
    Function.Injective (fun b => (law q (front shrub (bits m b) H (4*m+1))).1.coeff 1) := by
  let s := (law q (shrub false)).1.coeff 0
  let c := (law q (shrub false)).2.coeff 0
  let δ := -q * factor q
  let x := (law q H).1.coeff 0
  let y := q*c*(law q H).2.coeff 0
  obtain ⟨hs, hc, hsc⟩ := law_zero_bounds q hq (shrub false)
  obtain ⟨hx, hu, _⟩ := law_zero_bounds q hq H
  have hq' : 0 < q := by omega
  have ht : 0 < q * c^2 := mul_pos hq' (pow_pos hc _)
  have hy : 0 < y := mul_pos (mul_pos hq' hc) hu
  have hδ : δ ≠ 0 := by
    have hq1 : 0 < q - 1 := by omega
    have hq2 : 0 < q^2-q+1 := by nlinarith [sq_nonneg (q-1)]
    have hf : 0 < factor q := by unfold factor; positivity
    exact mul_ne_zero (neg_ne_zero.mpr hq'.ne') hf.ne'
  obtain ⟨hp, ha⟩ := shrub_change q
  have hp0 : ∀ b, (law q (shrub b)).1.coeff 0 = s := by
    rintro (_|_)
    · rfl
    apply sub_eq_zero.mp
    unfold s
    rw [← coeff_sub, hp, mul_coeff_zero, coeff_mul_X_zero, zero_mul]
  have ha0 : ∀ b, (law q (shrub b)).2.coeff 0 = c := by
    rintro (_|_)
    · rfl
    apply sub_eq_zero.mp
    unfold c
    rw [← coeff_sub, ha]
    simp
  have hp1 : (law q (shrub true)).1.coeff 1 - (law q (shrub false)).1.coeff 1 = δ := by
    rw [← coeff_sub, hp, mul_coeff_one, coeff_mul_X_zero, coeff_mul_X]
    simp [δ, mul_comm]
  have ha1 : (law q (shrub true)).2.coeff 1 = (law q (shrub false)).2.coeff 1 := by
    apply sub_eq_zero.mp
    rw [← coeff_sub, ha, coeff_C_mul, coeff_X_pow]
    simp
  have enc (b : Fin m → Bool) :
      (law q (front shrub (bits m b) H (4*m+1))).1.coeff 1 -
      (law q (front shrub (fun _ => false) H (4*m+1))).1.coeff 1 =
          δ * encode2 s (q*c^2) x y m b :=
    front_coeff shrub q s c (q*c^2) δ hp0 ha0 hp1 ha1 rfl H m b
  intro b d h
  apply encode2_injective hs ht (deletion_bound q s c hq hc hsc) hx hy m
  apply mul_left_cancel₀ hδ
  rw [← enc b, ← enc d]
  exact congrArg (· - _) h

theorem split_size (m : ℕ) (b : Fin m → Bool) (d : Fin (4*m+1) → Bool) :
    (splitTree m b d).size = 22*(4*m+1) := by
  rw [splitTree, front_back_size _ _ _ (by omega)]
  omega

theorem split_degree (m : ℕ) (b : Fin m → Bool) (d : Fin (4*m+1) → Bool)
    (v : (splitTree m b d).V) : (splitTree m b d).graph.degree v ≤ 3 :=
  front_back_degree _ _ _ _ v

theorem spec_const (x d : ℕ → Bool) (L n : ℕ) :
    (front shrub x (back d L) n).spec =
      (front shrub (fun _ => false) (back (fun _ => false) L) n).spec := by
  have ha (b : Bool) : (shrub b).spec = (shrub false).spec := by
    cases b <;> simp [shrub, spec, sch_spec]
  induction n generalizing x with
  | zero => exact back_spec d L
  | succ n ih => rw [front, front, spec, spec, ha (x 0), ih]

theorem split_cospectral (m : ℕ) (b b' : Fin m → Bool) (d d' : Fin (4*m+1) → Bool) :
    (splitTree m b d).adjacency.charpoly = (splitTree m b' d').adjacency.charpoly := by
  rw [adjacency_charpoly, adjacency_charpoly, splitTree, splitTree, spec_const, spec_const (bits m b')]

theorem law_const (q : ℤ) (x d : ℕ → Bool) (L n : ℕ) :
    law q (front shrub x (back d L) n) =
      law q (front shrub x (back (fun _ => false) L) n) := by
  induction n generalizing x with
  | zero => exact back_law q d L
  | succ n ih => rw [front, front, law, law, ih]

theorem split_counts (K : Type) [Field K] [DecidableEq K] [Fintype K]
    (m : ℕ) (b b' : Fin m → Bool) (d d' : Fin (4*m+1) → Bool) :
    let p := distribution K (splitTree m b d)
    let r := distribution K (splitTree m b' d')
    (p.coeff 1 = r.coeff 1 ↔ b = b') ∧ (p = r ↔ b = b') := by
  dsimp only
  rw [distribution_eq, distribution_eq, splitTree, splitTree, law_const _ _ (pad d),
    law_const _ _ (pad d')]
  have h := front_separates _ (field_size K) (back (fun _ => false) (4*m+1)) m
  refine ⟨h.eq_iff, fun he => h (congrArg (fun p : ℤ[X] => p.coeff 1) he), ?_⟩
  rintro rfl
  rfl

theorem split_multiplicity (m : ℕ) (b : Fin m → Bool) :
    ∃ s : Finset (Fin (4*m+1) → Bool), 2^(4*m+1) ≤ 22*(4*m+1)*s.card ∧
      ∀ i ∈ s, ∀ j ∈ s, Iso (splitTree m b i) (splitTree m b j) → i = j := by
  have hr : ∀ i j, RootIso (splitTree m b i) (splitTree m b j) → i = j := by
    intro i j hij
    funext l
    simpa [pad, l.isLt] using front_back_rooted (bits m b) (pad i) (pad j)
      (4*m+1) (by omega) (4*m+1) hij l.val l.isLt
  simpa [Fintype.card_fun] using many_unrooted (splitTree m b) _ (split_size m b) hr

theorem split_exponential (m : ℕ) (hm : 3 ≤ m) (b : Fin m → Bool) :
    ∃ s : Finset (Fin (4*m+1) → Bool), 2^m ≤ s.card ∧
      ∀ i ∈ s, ∀ j ∈ s, Iso (splitTree m b i) (splitTree m b j) → i = j := by
  obtain ⟨s, hs, hi⟩ := split_multiplicity m b
  have h : 22 * (4 * m + 1) ≤ 2 ^ (3 * m + 1) := by
    clear hs hi s b
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ n _ ih =>
      rw [show 3 * (n + 1) + 1 = 3 * n + 1 + 3 by omega, pow_add, show 2 ^ 3 = 8 by rfl]
      omega
  have le : 22*(4*m+1)*2^m ≤ 2^(4*m+1) := by
    simpa only [← pow_add, show 3*m+1+m = 4*m+1 by omega] using Nat.mul_le_mul_right (2^m) h
  exact ⟨s, Nat.le_of_mul_le_mul_left (le.trans hs) (by omega), hi⟩

end Nullity.Tree
