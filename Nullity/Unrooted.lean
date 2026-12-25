module

public import Nullity.Rates
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

noncomputable section

namespace Nullity.Tree

theorem two_neighbours (q : ℤ) (hq : 2 ≤ q) (A B : Tree) :
    mean q (link (link (shrub true) A) B) - mean q (link (link (shrub false) A) B) =
      gap q * (1 - activity q A) * (1 - activity q B) := by
  have he (b : Bool) : mean q (link (link (shrub b) A) B) =
      mean q (shrub b) - correction q (shrub b) + mean q A + mean q B +
      correction q (shrub b) * (1-activity q A) * (1-activity q B) := by
    have ht : correction q (link (link (shrub b) A) B) =
        correction q (shrub b) * (1-activity q A) * (1-activity q B) := by
      simp only [scale_activity, activity_link q hq]; ring
    linarith only [ht, corrected_mean_link q hq (shrub b) A,
      corrected_mean_link q hq (link (shrub b) A) B]
  rw [he, he]
  linarith only [shrub_mean_sub q, shrub_corr q,
    congrArg (fun z => z * (1-activity q A) * (1-activity q B)) (shrub_corr q)]

variable (K : Type) [Field K] [DecidableEq K] [Fintype K]

theorem iso_distribution {a b : Tree} (h : Iso a b) :
    distribution K a = distribution K b := by
  obtain ⟨e,he⟩ := h
  let E := Equiv.arrowCongr e (Equiv.refl K)
  unfold distribution
  apply Fintype.sum_equiv E
  intro d
  have hm : perturb b (E d) = Matrix.reindex e e (perturb a d) := by
    ext i j
    obtain ⟨u,rfl⟩ := e.surjective i
    obtain ⟨v,rfl⟩ := e.surjective j
    simp [perturb, Matrix.diagonal_apply, E, Matrix.reindex_apply]
    have h := he u v
    split <;> split <;> first | rfl | tauto
  have eq := (Matrix.toLin' (perturb a d)).finrank_range_add_finrank_ker
  have er := (Matrix.toLin' (perturb b (E d))).finrank_range_add_finrank_ker
  rw [Matrix.toLin'_apply', Matrix.finrank_range_mulVecLin, Module.finrank_pi,
    Fintype.card_congr e] at eq
  rw [Matrix.toLin'_apply', Matrix.finrank_range_mulVecLin, Module.finrank_pi,
    hm, Matrix.rank_reindex] at er
  rw [hm, Matrix.toLin'_apply', Matrix.toLin'_apply']
  congr 1
  exact Nat.add_left_cancel (eq.trans er.symm)

theorem rising_strict (f : ℕ → Tree) (m : ℕ) (hf : ∀ i < m, Rise (f i) (f (i+1)))
    (i j : ℕ) (h : i < j) (hend : j ≤ m) :
    cumulative (distribution K (f j)) 1 < cumulative (distribution K (f i)) 1 ∧
    ¬Iso (f i) (f j) := by
  obtain ⟨_,_,hc,hl,_⟩ := rising_pair K f m hf i j h hend
  constructor
  · have h0 := hc 0
    simp only [cumulative, Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h0 ⊢
    omega
  · intro he
    rw [iso_distribution K he] at hl
    exact lt_irrefl _ hl

end Nullity.Tree
