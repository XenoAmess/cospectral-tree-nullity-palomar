module

public import Nullity.Kernel
public import Nullity.Aggregate
public import Nullity.Signal
public import Nullity.Spectrum

@[expose] public section

noncomputable section

namespace Nullity.Tree

open Polynomial

variable (K : Type) [Field K] [DecidableEq K] [Fintype K]

theorem distribution_eq (a : Tree) :
    distribution K a = (law (Fintype.card K) a).1 := by
  rw [law_eq_sums]
  exact (sumLaw_eq_kernel K a).symm

omit [DecidableEq K] in

theorem field_size : 2 ≤ (Fintype.card K : ℤ) := by
  have h := Fintype.one_lt_card (α := K)
  omega

theorem active_nonneg (a : Tree) (n : ℕ) :
    0 ≤ (law (Fintype.card K) a).2.coeff n := by
  rw [law_eq_sums]
  simp only [sumActive, finsetSum_coeff]
  apply Finset.sum_nonneg
  intro d _
  split
  · simp [coeff_X_pow]
    split <;> simp
  · simp

theorem attachment (q : ℤ) (a : Tree) :
    (law q (link a (sch true))).1 - (law q (link a (sch false))).1 =
      (X - 1) * flow q a := by
  obtain ⟨h, hd⟩ := sch_law q
  rw [sub_eq_iff_eq_add] at hd
  simp only [law, flow, h, hd]
  ring

theorem flow_sign (a : Tree) :
    (∀ n, 0 ≤ (flow (Fintype.card K) a).coeff n) ∧
    0 < (flow (Fintype.card K) a).coeff 1 := by
  let q : ℤ := Fintype.card K
  have hq : 2 ≤ q := field_size K
  have hq0 : 0 < q := by omega
  have hf : 0 < factor q := by
    have h1 : 0 < q-1 := by omega
    have h2 : 0 < q^2-q+1 := by nlinarith [sq_nonneg (q-1)]
    unfold factor
    positivity
  have hu : ∀ n, 0 ≤ (law q a).2.coeff n := active_nonneg K a
  change (∀ n, 0 ≤ (flow q a).coeff n) ∧ 0 < (flow q a).coeff 1
  constructor
  · rintro (_ | n)
    · simp [flow]
    rw [flow, coeff_X_mul, coeff_C_mul, coeff_add, coeff_C_mul]
    apply mul_nonneg hf.le
    apply add_nonneg (mul_nonneg hq0.le (hu n))
    cases n with
    | zero => simp
    | succ k => rw [coeff_X_mul]; exact hu _
  · rw [flow, coeff_X_mul, coeff_C_mul, coeff_add, coeff_C_mul, coeff_X_mul_zero, add_zero]
    exact mul_pos hf (mul_pos hq0 (law_zero_bounds q hq a).2.1)

theorem cumulative_count (a : Tree) (n : ℕ) :
    cumulative (distribution K a) n =
    ↑(Finset.univ.filter (fun d : a.V → K =>
      Module.finrank K (LinearMap.ker (Matrix.toLin' (perturb a d))) ≤ n)).card := by
  simp only [cumulative, distribution, finsetSum_coeff, coeff_X_pow]
  rw [Finset.sum_comm, Finset.card_filter]
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_range, Nat.lt_succ_iff]

private theorem telescope (p r f : ℤ[X]) (h : p - r = (X - 1) * f) (n : ℕ) :
    cumulative r n - cumulative p n = f.coeff n := by
  have he : ∀ k, r.coeff k - p.coeff k = f.coeff k - (X*f).coeff k := by
    intro k
    have hh := congrArg (fun g : ℤ[X] => g.coeff k) h
    simp only [sub_mul, one_mul, coeff_sub] at hh
    omega
  simp only [cumulative, ← Finset.sum_sub_distrib, he]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, coeff_X_mul]
    omega

theorem stochastic_switch (a : Tree) :
    let l := link a (sch false)
    let r := link a (sch true)
    l.adjacency.charpoly = r.adjacency.charpoly ∧
    l.size = r.size ∧
    (∀ n, cumulative (distribution K r) n ≤ cumulative (distribution K l) n) ∧
    cumulative (distribution K r) 1 < cumulative (distribution K l) 1 := by
  dsimp only
  simp only [adjacency_charpoly, spec, sch_spec, size, sch_size, distribution_eq,
    true_and]
  obtain ⟨hp, hs⟩ := flow_sign K a
  have h := telescope _ _ _ (attachment (Fintype.card K) a)
  constructor
  · intro n
    exact sub_nonneg.mp ((h n).symm ▸ hp n)
  · exact sub_pos.mp ((h 1).symm ▸ hs)

end Nullity.Tree
