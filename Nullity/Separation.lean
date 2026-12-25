module

public import Nullity.Concentration
public import Nullity.Expectation
public import Nullity.Dominance

@[expose] public section

noncomputable section

namespace Nullity.Tree

open scoped BigOperators Classical

open Finset Nullity.Concentration

variable (K : Type) [Field K] [DecidableEq K] [Fintype K]

theorem tail_separation (l r : Tree) (N g : ℝ)
    (hl : (Fintype.card l.V : ℝ) = N) (hr : (Fintype.card r.V : ℝ) = N)
    (h : 0 < g) (hh : g ≤ mean (Fintype.card K) r - mean (Fintype.card K) l) :
    let x := mean (Fintype.card K) l + g / 2
    1 - 2 * Real.exp (-(g^2) / (8*N)) ≤ tailProb K r x - tailProb K l x := by
  intro x
  let : Nonempty l.V := ⟨l.root⟩
  let : Nonempty r.V := ⟨r.root⟩
  have hg : 0 < g / 2 := half_pos h
  have hu := upper (f := dim K l) (dim_lipschitz K l) hg
  have hd := lower (f := dim K r) (dim_lipschitz K r) hg
  rw [hl, expect_dim] at hu
  rw [hr, expect_dim] at hd
  have ee : -((g/2)^2) / (2*N) = -(g^2) / (8*N) := by ring
  rw [ee] at hu hd
  change tailProb K l x ≤ _ at hu
  have hx : x ≤ mean (Fintype.card K) r - g / 2 := by
    unfold x
    linarith
  let p := fun d => x ≤ dim K r d
  have hsub : (univ.filter (fun d => ¬ p d)).card ≤
      (univ.filter (fun d => dim K r d ≤ mean (Fintype.card K) r - g/2)).card := by
    apply card_le_card
    intro d hmem
    exact mem_filter.mpr ⟨mem_univ _, (not_le.mp (mem_filter.mp hmem).2).le.trans hx⟩
  have hprob : 1 - tailProb K r x ≤ Real.exp (-(g^2) / (8*N)) := by
    apply le_trans _ hd
    let c : ℝ := Fintype.card (r.V → K)
    have hc : 0 < c := by unfold c; exact Nat.cast_pos.mpr Fintype.card_pos
    have hc1 : (↑(univ.filter p).card : ℝ) + ↑(univ.filter (fun d => ¬ p d)).card = c := by
      rw [← Nat.cast_add, card_filter_add_card_filter_not, card_univ]
    change 1 - (↑(univ.filter p).card : ℝ) / c ≤ _ / c
    rw [← div_self hc.ne', ← sub_div]
    apply div_le_div_of_nonneg_right _ hc.le
    linarith [show (↑(univ.filter (fun d => ¬ p d)).card : ℝ) ≤ _ from
      Nat.cast_le (α := ℝ) |>.mpr hsub]
  linarith

theorem separation (k : ℕ) (h : 2 < (k : ℝ) * gap (Fintype.card K)) :
    let l := bouquet false k
    let r := bouquet true k
    let g := (k : ℝ) * gap (Fintype.card K) - 2
    let x := mean (Fintype.card K) l + g / 2
    l.adjacency.charpoly = r.adjacency.charpoly ∧
    1 - 2 * Real.exp (-(g^2) / (8*(10*(k:ℝ)+1))) ≤ tailProb K r x - tailProb K l x := by
  intro l r g x
  have hs (b : Bool) : (Fintype.card (bouquet b k).V : ℝ) = 10 * (k:ℝ) + 1 := by
    rw [card_V, bouquet_size]
    push_cast
    rfl
  exact ⟨by rw [adjacency_charpoly, adjacency_charpoly, bouquet_spec],
    tail_separation K l r _ g (hs false) (hs true) (sub_pos.mpr h)
    (bouquet_mean_gap _ (field_size K) k)⟩

end Nullity.Tree
