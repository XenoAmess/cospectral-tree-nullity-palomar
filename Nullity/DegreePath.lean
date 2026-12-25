module

public import Nullity.Degree
public import Nullity.Tail
public import Nullity.Back

@[expose] public section

namespace Nullity.Tree

open scoped Classical

private theorem back_fits (d : ℕ → Bool) (L : ℕ) : fits (back d L) 1 = true := by
  unfold back
  induction L generalizing d with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero =>
      rw [spine]
      cases d 0 <;> rfl
    | succ k =>
      rw [spine, fits, Bool.and_eq_true]
      exact ⟨by cases d 0 <;> rfl, ih (fun i => d (i+1))⟩

private theorem front_fits (x : ℕ → Bool) (H : Tree) (h : fits H 1 = true) (n : ℕ) :
    fits (front shrub x H n) 1 = true := by
  induction n generalizing x with
  | zero => exact h
  | succ n ih =>
    rw [front, fits, Bool.and_eq_true]
    exact ⟨by cases x 0 <;> rfl, ih (fun i => x (i+1))⟩

theorem front_back_degree (x d : ℕ → Bool) (L n : ℕ) (v : (front shrub x (back d L) n).V) :
    (front shrub x (back d L) n).graph.degree v ≤ 3 :=
  degree_of_fits _ _ (front_fits x _ (back_fits d L) n) v

end Nullity.Tree
