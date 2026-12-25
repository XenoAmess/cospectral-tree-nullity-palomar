module

public import Nullity.Conclusions
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

noncomputable section

namespace Nullity.Tree

open Finset

open scoped Classical

theorem subcubic_family (m : ℕ) (hm : 0 < m) :
    let T := splitTree m
    let A := extreme m false
    let B := extreme m true
    (∀ b d, (T b d).size = 88*m+22 ∧ (∀ v, (T b d).graph.degree v ≤ 3) ∧
      (T b d).adjacency.charpoly = A.adjacency.charpoly ∧
      (T b d).adjacency.charpoly = B.adjacency.charpoly) ∧
    (∀ i, (extreme m i).size = 88*m+22 ∧ ∀ v, (extreme m i).graph.degree v ≤ 3) ∧
    (∀ b, ∃ s : Finset (Fin (4*m+1) → Bool),
      2^(4*m+1) ≤ (88*m+22)*s.card ∧ (3 ≤ m → 2^m ≤ s.card) ∧
      ∀ i ∈ s, ∀ j ∈ s, Iso (T b i) (T b j) → i = j) ∧
    ∀ (K : Type) [Field K] [DecidableEq K] [Fintype K],
      (∀ d, (univ.image (fun b => (distribution K (T b d)).coeff 1)).card = 2^m) ∧
      (∀ b c d e, ((distribution K (T b d)).coeff 1 = (distribution K (T c e)).coeff 1 ↔ b = c)
        ∧ (distribution K (T b d) = distribution K (T c e) ↔ b = c)) ∧
      ∀ b d, let q : ℤ := Fintype.card K
             let g := (m : ℝ) * gap q / 4
             let v := 1 - 2 * Real.exp (-(g^2) / (8 * (88*(m:ℝ)+22)))
             g ≤ mean q (T b d) - mean q A ∧ g ≤ mean q B - mean q (T b d) ∧
               v ≤ tv K A (T b d) ∧ v ≤ tv K (T b d) B := by
  intro T A B
  have hN : 22*(4*m+1) = 88*m+22 := by omega
  refine ⟨fun b d => ⟨(split_size m b d).trans hN, split_degree m b d,
      extreme_spectrum m b d false, extreme_spectrum m b d true⟩,
    fun i => ⟨(extreme_size m i).trans hN, extreme_degree m i⟩, ?_, ?_⟩
  · intro b
    obtain ⟨s,hs,hi⟩ := split_multiplicity m b
    rw [hN] at hs
    refine ⟨s,hs,fun h => ?_,hi⟩
    have he : 88*m+22 ≤ 2^(3*m+1) := by
      clear hs hi s b hN T A B hm
      induction m, h using Nat.le_induction with
      | base => decide
      | succ n _ ih =>
        rw [show 3*(n+1)+1 = 3*n+1+3 by omega, pow_add, show 2^3 = 8 by rfl]
        omega
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 88*m+22 by omega)
    calc
      _ ≤ 2^(3*m+1) * 2^m := Nat.mul_le_mul_right _ he
      _ = 2^(4*m+1) := by rw [← pow_add, show 3*m+1+m = 4*m+1 by omega]
      _ ≤ _ := hs
  · intro K _ _ _
    refine ⟨fun d => ?_, split_counts K m, ?_⟩
    · rw [card_image_of_injective _ (fun {b c} => (split_counts K m b c d d).1.mp),
        card_univ, family_count]
    · intro b d q g v
      have hh := extreme_means _ (field_size K) m b d
      obtain ⟨hl,hr⟩ := extreme_tv K m hm b d
      rw [tv_symmetric, show 22*(4*(m:ℝ)+1) = 88*(m:ℝ)+22 by ring] at hl hr
      exact ⟨hh.1, hh.2, hl, hr⟩

theorem typical_chain (n k : ℕ) (hn : 1 ≤ n) (hk : 4194304*k ≤ n) :
    ∃ bad : Finset Tree, bad ⊆ plane (n-1) ∧
      (bad.card : ℝ) / (plane (n-1)).card ≤ 8 * (n:ℝ)^2 * ratio^n ∧
      ∀ s ∈ plane (n-1), s ∉ bad → ∃ f : ℕ → Tree, f k = s ∧
        (∀ i ≤ 2*k, (f i).size = n) ∧
        ∀ i j, i < j → j ≤ 2*k →
          (f i).adjacency.charpoly = (f j).adjacency.charpoly ∧ ¬Iso (f i) (f j) ∧
          ∀ (K : Type) [Field K] [DecidableEq K] [Fintype K],
            let q : ℤ := Fintype.card K
            let g := ((j-i : ℕ) : ℝ) * gap q / 2
            (∀ r : ℝ, tailProb K (f i) r ≤ tailProb K (f j) r) ∧
            tailProb K (f i) 2 < tailProb K (f j) 2 ∧
            (distribution K (f j)).coeff 1 < (distribution K (f i)).coeff 1 ∧
            g ≤ mean q (f j) - mean q (f i) ∧
            1 - 2 * Real.exp (-(g^2)/(8*n)) ≤ tv K (f i) (f j) := by
  cases n with
  | zero => omega
  | succ n =>
    refine ⟨missed n k, filter_subset _ _, by simpa using typical_bound n k hk, ?_⟩
    intro s hs h
    have hb : band s k := by
      by_contra h'
      exact h (mem_filter.mpr ⟨hs,h'⟩)
    obtain ⟨f,hf,hu⟩ := hb
    have e (i : ℕ) (hi : i ≤ 2*k) : (f i).size = (f 0).size := by
      induction i with
      | zero => rfl
      | succ i ih => exact (rise_shape (hu i hi)).1.symm.trans (ih (by omega))
    have sizeEq (i) (hi : i ≤ 2*k) : (f i).size = n+1 :=
      (e i hi).trans ((e k (by omega)).symm.trans (by rw [hf]; exact (mem_plane n s).mp hs))
    refine ⟨f,hf,sizeEq,?_⟩
    intro i j hij hj
    refine ⟨(rising_pair (ZMod 2) f _ hu i j hij hj).2.1,
      (rising_strict (ZMod 2) f _ hu i j hij hj).2, ?_⟩
    intro K _ _ _ q g
    obtain ⟨_,_,_,hc,hg⟩ := rising_pair K f _ hu i j hij hj
    have ht := rising_tv K f _ hu i j hij hj
    rw [sizeEq i (by omega), tv_symmetric] at ht
    exact ⟨rising_real_tails K f _ hu i j hij hj, (rising_tails K f _ hu i j hij hj).2,
      hc,hg,ht⟩

end Nullity.Tree
