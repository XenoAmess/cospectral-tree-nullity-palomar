module

public import Nullity.Chain
public import Nullity.Variation

@[expose] public section

noncomputable section

namespace Nullity.Tree

open Polynomial

private theorem order_pos (a : Tree) : 0 < a.size := by
  induction a <;> simp [size]; omega

theorem rise_shape {a b : Tree} (h : Rise a b) :
    a.size = b.size ∧ 10 < a.size ∧ a.spec = b.spec := by
  induction h with
  | here t =>
    have eq : (shrub true).spec = (shrub false).spec := by simp only [shrub, spec, sch_spec]
    simp only [size, shrub_size, spec, eq]
    have := order_pos t
    exact ⟨trivial, by omega, trivial⟩
  | left c _ ih | right c _ ih =>
    simp only [size, spec, ih.2.2]
    exact ⟨by omega, by omega, trivial⟩

private theorem counts_step {a b : Tree} (h : Rise a b) :
    copies false a = copies false b + 1 ∧ copies true b = copies true a + 1 := by
  induction h with
  | here a =>
    have hh (i j : Bool) : copies i (shrub j) = 0 := by cases i <;> cases j <;> decide
    have hn : shrub false ≠ shrub true := by decide
    simp [copies, hh, hn, Ne.symm hn]
  | left _ _ ih => simp only [copies]; omega
  | @right a c d hc ih =>
    obtain ⟨e, u, _⟩ := rise_shape hc
    have hc' (i : Bool) : c ≠ shrub i := fun h => by rw [h, shrub_size] at u; omega
    have hd' (i : Bool) : d ≠ shrub i := fun h => by rw [h, shrub_size] at e; omega
    simp only [copies, ite_eq_right (hc' _), ite_eq_right (hd' _)]
    omega

private theorem can_move (b : Bool) (s : Tree) (hn : 0 < copies b s) :
    ∃ t, oriented b s t := by
  induction s with
  | tip => simp [copies] at hn
  | link a c ha hc =>
    by_cases e : c = shrub b
    · subst c
      cases b
      · exact ⟨_, Rise.here a⟩
      · exact ⟨_, Rise.here a⟩
    simp only [copies, ite_eq_right e] at hn
    by_cases f : 0 < copies b a
    · obtain ⟨t, ht⟩ := ha f
      refine ⟨link t c, ?_⟩
      cases b <;> exact Rise.left c ht
    · obtain ⟨t, ht⟩ := hc (by omega)
      refine ⟨link a t, ?_⟩
      cases b <;> exact Rise.right a ht

theorem walks (b : Bool) (k : ℕ) (s : Tree) (hn : k ≤ copies b s) :
    ∃ f : ℕ → Tree, f 0 = s ∧ ∀ i < k, oriented b (f i) (f (i+1)) := by
  induction k generalizing s with
  | zero => exact ⟨fun _ => s, rfl, by simp⟩
  | succ k ih =>
    obtain ⟨t, ht⟩ := can_move b s (by omega)
    have e : copies b s = copies b t + 1 := by
      cases b
      · exact (counts_step ht).1
      · exact (counts_step ht).2
    obtain ⟨f, hf, hi⟩ := ih t (by omega)
    refine ⟨fun i => Nat.casesOn i s f, rfl, ?_⟩
    rintro (_|i) h
    · change oriented b s (f 0)
      rwa [hf]
    · exact hi i (by omega)

private def plus (a : Tree) (r : List Tree) := r.foldl link a

private theorem commute (q : ℤ) (c : Tree) (r : List Tree) (a : Tree) :
    (plus (link a c) r).size = (plus a r).size + c.size ∧
    law q (plus (link a c) r) = law q (link (plus a r) c) := by
  induction r generalizing a with
  | nil => exact ⟨rfl, rfl⟩
  | cons b r ih =>
    have hc : law q (link (link a c) b) = law q (link (link a b) c) := by
      simp only [law, Prod.mk.injEq]
      constructor <;> ring
    have congru (x y : Tree) (hx : x.size = y.size) (he : law q x = law q y) :
        (plus x r).size = (plus y r).size ∧ law q (plus x r) = law q (plus y r) := by
      clear ih
      induction r generalizing x y with
      | nil => exact ⟨hx, he⟩
      | cons u r hi => exact hi (link x u) (link y u) (by simp [size,hx]) (by simp only [law,he])
    obtain ⟨hs, hl⟩ := congru _ _ (by simp only [size]; omega) hc
    exact ⟨hs.trans (ih (link a b)).1, hl.trans (ih (link a b)).2⟩

private theorem turn (q : ℤ) (a b : Tree) :
    (law q (link a b)).1 = (law q (link b a)).1 := by simp only [law]; ring

private theorem pull {s t : Tree} (h : Rise s t) (q : ℤ) (r : List Tree) :
    ∃ a, (plus s r).size = a.size + 10 ∧
      (law q (plus s r)).1 = (law q (link a (shrub false))).1 ∧
      (law q (plus t r)).1 = (law q (link a (shrub true))).1 := by
  induction h generalizing r with
  | here a =>
    refine ⟨plus a r, ?_⟩
    rw [(commute q _ r a).1, shrub_size, (commute q _ r a).2, (commute q (shrub true) r a).2]
    exact ⟨rfl, rfl, rfl⟩
  | left c _ ih => exact ih (c :: r)
  | @right a c c' _ ih =>
    obtain ⟨u, hs, hl, hr⟩ := ih [plus a r]
    refine ⟨u, ?_⟩
    change c.size + (plus a r).size = _ at hs
    rw [(commute q c r a).1, add_comm, hs, (commute q c r a).2, (commute q c' r a).2]
    exact ⟨rfl, (turn q _ _).trans hl, (turn q _ _).trans hr⟩

private theorem across (a : Tree) (b : Bool) (q : ℤ) :
    (law q (link a (shrub b))).1 = (law q (link (link tip a) (sch b))).1 := by
  rw [turn, shrub]
  exact congrArg Prod.fst (commute q (sch b) [a] tip).2

theorem rise_mean_formula {s t : Tree} (h : Rise s t) (q : ℤ) (hq : 2 ≤ q) :
    ∃ a, mean q t - mean q s = gap q * (1 - activity q a) := by
  obtain ⟨a,hs,hl,hr⟩ := pull h q []
  change s.size = a.size + 10 at hs
  change (law q s).1 = _ at hl
  change (law q t).1 = _ at hr
  have hm : mean q t - mean q s =
      mean q (link (shrub true) a) - mean q (link (shrub false) a) := by
    unfold mean
    rw [hr, hl, turn q a, turn q a (shrub false), ← (rise_shape h).1, hs,
      size, size, shrub_size, shrub_size, add_comm a.size]
  have hcorr := shrub_corr q
  have scale (x : Tree) : correction q x = ((q : ℝ)+1) * activity q x := by
    simp only [correction, activity, mul_div_assoc]
  have ht (b : Bool) : correction q (link (shrub b) a) =
      correction q (shrub b) * (1 - activity q a) := by
    rw [scale, scale, activity_link q hq, mul_assoc]
  refine ⟨a, ?_⟩
  rw [hm]
  linarith only [corrected_mean_link q hq (shrub true) a, corrected_mean_link q hq (shrub false) a,
    ht true, ht false, hcorr, shrub_mean_sub q, congrArg (· * (1 - activity q a)) hcorr]

variable (K : Type) [Field K] [DecidableEq K] [Fintype K]

theorem rise_order {s t : Tree} (h : Rise s t) :
    (∀ j, cumulative (distribution K t) j ≤ cumulative (distribution K s) j) ∧
    (distribution K t).coeff 1 < (distribution K s).coeff 1 ∧
    gap (Fintype.card K) / 2 ≤ mean (Fintype.card K) t - mean (Fintype.card K) s := by
  have hu : gap (Fintype.card K) / 2 ≤ mean (Fintype.card K) t - mean (Fintype.card K) s := by
    obtain ⟨a,he⟩ := rise_mean_formula h _ (field_size K)
    rw [he]
    nlinarith only [mul_le_mul_of_nonneg_left (activity_bounds _ (field_size K) a).2
      (gap_pos _ (field_size K)).le]
  obtain ⟨a,_,hl,hr⟩ := pull h (Fintype.card K) []
  change (law _ s).1 = _ at hl
  change (law _ t).1 = _ at hr
  rw [distribution_eq, distribution_eq, hr, hl, across, across]
  obtain ⟨_,_,hn,h1⟩ := stochastic_switch K (link tip a)
  rw [distribution_eq, distribution_eq] at hn h1
  refine ⟨hn, ?_, hu⟩
  have h0 := congrArg (fun p : ℤ[X] => p.coeff 0) (attachment (Fintype.card K) (link tip a))
  simp only [coeff_sub, mul_coeff_zero, flow, coeff_X_zero, zero_mul, mul_zero] at h0
  simp only [cumulative, Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h1
  omega

end Nullity.Tree
