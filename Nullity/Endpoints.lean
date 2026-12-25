module

public import Nullity.Split
public import Nullity.Subcubic

@[expose] public section

noncomputable section

namespace Nullity.Tree

open Nullity.Weights

open scoped Classical

variable (q : ℤ)

private theorem prepend (hq : 2 ≤ q) (u : ℝ) (b : Bool) (H : Tree) :
    score q u (link (shrub b) H) = score q u (shrub b) +
      score q ((1-u)*activity q (shrub b)) H := by
  have h := corrected_mean_link q hq (shrub b) H
  unfold score
  simp only [scale_activity, activity_link q hq] at h ⊢
  linarith only [h]

private theorem change (hq : 2 ≤ q) (u : ℝ) (H : Tree) :
    score q u (link (shrub true) H) - score q u (link (shrub false) H) =
      gap q * (1-u) * (1-activity q H) := by
  have hc (b : Bool) : correction q (link (shrub b) H) =
      correction q (shrub b) * (1-activity q H) := by
    rw [scale_activity, scale_activity, activity_link q hq, mul_assoc]
  have he : correction q (link (shrub true) H) - correction q (link (shrub false) H) =
      gap q * (1-activity q H) := by rw [hc, hc, ← sub_mul, shrub_corr]
  unfold score
  linarith only [corrected_mean_link q hq (shrub true) H, corrected_mean_link q hq (shrub false) H,
    shrub_corr q, shrub_mean_sub q, he, congrArg (u * ·) he]

private theorem ones_step (x : ℕ → Bool) (n : ℕ) :
    ones x (n+1) = (x 0).toNat + ones (fun i => x (i+1)) n := by
  rw [ones, Finset.sum_range_succ', add_comm]
  rfl

theorem ordered_prefix (hq : 2 ≤ q) (H : Tree) (n : ℕ)
    (x y : ℕ → Bool) (hxy : ∀ i < n, x i ≤ y i) (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1/2) :
    ((ones y n : ℝ) - ones x n)*gap q/4 ≤
      score q u (front shrub y H n) - score q u (front shrub x H n) := by
  induction n generalizing x y u with
  | zero => simp [ones, front]
  | succ n ih =>
    let B := front shrub (fun i => y (i+1)) H n
    have he : ((↑(y 0).toNat : ℝ) - (x 0).toNat) * gap q / 4 ≤
        score q u (link (shrub (y 0)) B) - score q u (link (shrub (x 0)) B) := by
      have hh := hxy 0 (by omega)
      have hg := gap_pos q hq
      have hl := (activity_bounds q hq B).2
      have hp : (1/2:ℝ)*(1/2) ≤ (1-u) * (1-activity q B) :=
        mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
      cases hx : x 0 <;> cases hy : y 0 <;> simp [hx,hy] at hh ⊢
      rw [change q hq]
      linarith only [mul_le_mul_of_nonneg_left hp hg.le]
      exact False.elim ((by decide : ¬true ≤ false) hh)
    obtain ⟨ha,ha'⟩ := activity_bounds q hq (shrub (x 0))
    have hz : 0 ≤ 1-u := by linarith
    have hi := ih (fun i => x (i+1)) (fun i => y (i+1)) (fun i h => hxy _ (by omega))
      ((1-u)*activity q (shrub (x 0))) (mul_nonneg hz ha)
      ((mul_le_of_le_one_left ha (by linarith)).trans ha')
    rw [ones_step, ones_step x, Nat.cast_add, Nat.cast_add, front, front]
    unfold B at he
    linarith only [he,hi,prepend q hq u (x 0) (front shrub (fun i => x (i+1)) H n),
      prepend q hq u (x 0) (front shrub (fun i => y (i+1)) H n)]

theorem ones_bits (m : ℕ) (b : Fin m → Bool) : ones (bits m b) (4*m+1) = m := by
  let f : Fin m → ℕ := fun j => 2*j.val + (b j).toNat
  have hinj : Function.Injective f := by
    intro i j h
    dsimp [f] at h
    have hi := (b i).toNat_le
    have hj := (b j).toNat_le
    omega
  have he : (Finset.range (4*m+1)).filter (fun i => bits m b i = true) =
      Finset.univ.image f := by
    ext i
    rw [Finset.mem_filter, Finset.mem_range, bits, decide_eq_true_eq]
    refine and_iff_right_of_imp ?_
    rintro h
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
    have := (b j).toNat_le
    omega
  have eq (c : Bool) : c.toNat = if c = true then 1 else 0 := by cases c <;> rfl
  simp only [ones, eq, ← Finset.card_filter, he, Finset.card_image_of_injective _ hinj,
    Finset.card_univ, Fintype.card_fin]

theorem extreme_size (m : ℕ) (b : Bool) : (extreme m b).size = 22*(4*m+1) := by
  rw [extreme, front_back_size _ _ _ (by omega)]
  omega

theorem extreme_degree (m : ℕ) (b : Bool) (v : (extreme m b).V) :
    (extreme m b).graph.degree v ≤ 3 := front_back_degree _ _ _ _ v

theorem extreme_spectrum (m : ℕ) (b : Fin m → Bool) (d : Fin (4*m+1) → Bool) (c : Bool) :
    (splitTree m b d).adjacency.charpoly = (extreme m c).adjacency.charpoly := by
  rw [adjacency_charpoly, adjacency_charpoly, splitTree, extreme, spec_const,
    spec_const (fun _ => c)]

theorem extreme_means (hq : 2 ≤ q) (m : ℕ) (b : Fin m → Bool) (d : Fin (4*m+1) → Bool) :
    (m:ℝ)*gap q/4 ≤ mean q (splitTree m b d) - mean q (extreme m false) ∧
    (m:ℝ)*gap q/4 ≤ mean q (extreme m true) - mean q (splitTree m b d) := by
  let H := back (fun _ => false) (4*m+1)
  have hm : mean q (splitTree m b d) = mean q (front shrub (bits m b) H (4*m+1)) := by
    have hs : (front shrub (bits m b) H (4*m+1)).size = 22*(4*m+1) := by
      rw [front_back_size _ _ _ (by omega)]
      omega
    unfold mean
    rw [split_size, hs, splitTree, law_const _ _ (pad d)]
  rw [hm]
  have lo := ordered_prefix q hq H (4*m+1) (fun _ => false) (bits m b)
    (fun i _ => by cases bits m b i <;> decide) 0 le_rfl (by norm_num)
  have hi := ordered_prefix q hq H (4*m+1) (bits m b) (fun _ => true)
    (fun i _ => by cases bits m b i <;> decide) 0 le_rfl (by norm_num)
  rw [ones_bits] at lo hi
  simp [ones,score] at lo hi
  refine ⟨lo, ?_⟩
  apply le_trans _ hi
  gcongr
  · exact (gap_pos q hq).le
  · linarith [Nat.cast_nonneg (α := ℝ) m]

variable (K : Type) [Field K] [DecidableEq K] [Fintype K]

theorem extreme_tv (m : ℕ) (hm : 0 < m) (b : Fin m → Bool) (d : Fin (4*m+1) → Bool) :
    let g := (m:ℝ) * gap (Fintype.card K) / 4
    let v := 1 - 2 * Real.exp (-(g^2) / (8 * (22*(4*(m:ℝ)+1))))
    v ≤ tv K (splitTree m b d) (extreme m false) ∧
    v ≤ tv K (extreme m true) (splitTree m b d) := by
  intro g v
  have hp := gap_pos _ (field_size K)
  have hg : 0 < g := by unfold g; positivity
  have hs (c : Bool) : (Fintype.card (extreme m c).V : ℝ) = 22*(4*(m:ℝ)+1) := by
    rw [card_V, extreme_size]; push_cast; rfl
  have ht : (Fintype.card (splitTree m b d).V : ℝ) = 22*(4*(m:ℝ)+1) := by
    rw [card_V, split_size]; push_cast; rfl
  obtain ⟨lo,hi⟩ := extreme_means _ (field_size K) m b d
  exact ⟨(tail_separation K _ _ _ _ (hs false) ht hg lo).trans ((tv_bounds K _ _).2 _),
    (tail_separation K _ _ _ _ ht (hs true) hg hi).trans ((tv_bounds K _ _).2 _)⟩

end Nullity.Tree
