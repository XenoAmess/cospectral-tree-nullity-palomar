module

public import Nullity.Mean
public import Nullity.Fringe
public import Mathlib.Combinatorics.Enumerative.Catalan.Tree

@[expose] public section

noncomputable section

namespace Nullity.Tree

open Finset

private theorem unpack_pack (a : Tree) : unpack (pack a) = a := by
  induction a <;> simp [pack, unpack, *]

private theorem order_pack (a : Tree) : (pack a).numNodes + 1 = a.size := by
  induction a with
  | tip => rfl
  | link a b ha hb => simp [pack,size]; omega

theorem mem_plane (n : ℕ) (s : Tree) : s ∈ plane n ↔ s.size = n+1 := by
  rw [plane, mem_map]
  constructor
  · rintro ⟨t,h,rfl⟩
    change (unpack t).size = n+1
    rw [← order_pack, pack_unpack, BinaryTree.mem_treesOfNumNodesEq.mp h]
  · intro h
    exact ⟨pack s, BinaryTree.mem_treesOfNumNodesEq.mpr (by have := order_pack s; omega),
      unpack_pack s⟩

theorem card_plane (n : ℕ) : (plane n).card = catalan n := by
  rw [plane, card_map, BinaryTree.treesOfNumNodesEq_card_eq_catalan]

private theorem sz_pos (t : Tree) : 0 < t.size := by
  induction t <;> simp [size]; omega

theorem in_pool (s : Tree) (n : ℕ) (h : s.size ≤ n) : s ∈ pool n := by
  induction s generalizing n with
  | tip => cases n <;> simp_all [pool, size]
  | link a b ha hb =>
    have := sz_pos a
    have := sz_pos b
    rw [size] at h
    cases n with
    | zero => omega
    | succ n =>
      rw [pool]
      exact mem_insert_of_mem (mem_map.mpr ⟨(a,b),
        mem_product.mpr ⟨ha n (by omega),hb n (by omega)⟩,rfl⟩)

theorem mass_pos (b : Bool) (s : Tree) : 0 < mass b s := by
  unfold mass radius
  positivity

private theorem mass_link (b : Bool) (s t : Tree) :
    mass b (link s t) =
      mass b s * (mass b t - if t = shrub b then radius^10/2 else 0) := by
  by_cases h : t = shrub b
  · subst t
    have h : copies b (shrub b) = 0 := by cases b <;> decide
    simp only [mass, size, shrub_size, copies, h, ite_true, pow_add, pow_one, pow_zero]
    ring
  · simp only [mass, size, copies, ite_eq_right h, add_zero, pow_add]
    ring

theorem total_step (b : Bool) (n : ℕ) :
    total b (n+1) = radius + total b n *
      (total b n - if shrub b ∈ pool n then radius^10/2 else 0) := by
  have ht : tip ∉ ((pool n ×ˢ pool n).map graft) := by simp [graft]
  have he : mass b tip = radius := by simp [mass, size, copies]
  unfold total
  rw [pool, sum_insert ht, he, sum_map, sum_product]
  have hmap (x y : Tree) : graft (x,y) = link x y := rfl
  simp only [hmap, mass_link, ← mul_sum,
    sum_sub_distrib, sum_ite_eq', ← sum_mul]

private theorem tot_nonneg (b : Bool) (n : ℕ) : 0 ≤ total b n :=
  sum_nonneg fun t _ => (mass_pos b t).le

private theorem early (b : Bool) (n : ℕ) (hn : n ≤ 10) :
    total b n ≤ 1/2 - (1/4:ℝ)^n/2 := by
  induction n with
  | zero => simp [total, pool]
  | succ n ih =>
    have hp := tot_nonneg b n
    have hlow : (1/4:ℝ)^9 ≤ (1/4:ℝ)^n :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h := ih (by omega)
    have hp' := mul_nonneg hp (sub_nonneg.mpr (show total b n ≤ 1/2 by
      linarith [show (0:ℝ) ≤ (1/4:ℝ)^n by positivity]))
    have hc : 0 ≤ if shrub b ∈ pool n then radius^10/2 else 0 := by
      unfold radius; split <;> positivity
    rw [total_step, pow_succ (1/4:ℝ) n]
    unfold radius at *
    linarith only [hp', hlow, h, mul_nonneg hp hc]

theorem total_bound (b : Bool) (n : ℕ) : total b n ≤ 1/2 := by
  induction n with
  | zero => simp [total,pool]
  | succ n ih =>
    by_cases h : n+1 ≤ 10
    · exact (early b _ h).trans (sub_le_self _ (by positivity))
    have ha : radius ≤ total b n := by
      have he : radius = mass b tip := by simp [mass, size, copies]
      rw [he]
      exact single_le_sum (f := mass b) (fun s _ => (mass_pos _ _).le)
        (in_pool tip n (by rw [size]; omega))
    rw [total_step, ite_eq_left (in_pool (shrub b) n (by rw [shrub_size]; omega))]
    have h2 := pow_le_pow_left₀ (tot_nonneg b n) ih 2
    unfold radius at *
    linarith only [ha,h2]

end Nullity.Tree
