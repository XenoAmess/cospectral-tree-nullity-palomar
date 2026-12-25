module

public import Nullity.State
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod

@[expose] public section

noncomputable section

namespace Nullity.Tree

open Polynomial

variable {K : Type} [Field K] [DecidableEq K] [Fintype K]

private def aggregateWeight (f : Option K → ℤ[X]) (s : Option K × ℕ) : ℤ[X] :=
  X ^ s.2 * f s.1

private def Counts (a : Tree) (A B : ℤ[X]) (K : Type)
    [Field K] [DecidableEq K] [Fintype K] : Prop :=
  ∀ f : Option K → ℤ[X], (∑ d : a.V → K, aggregateWeight f (state a d)) =
    A * (∑ c : K, f (some c)) + B * f none

private theorem sum_at_zero (A B : ℤ[X]) :
    (∑ e : K, if e = 0 then A else B) =
    A + (C ((Fintype.card K : ℤ) - 1)) * B := by
  calc
    _ = ∑ e : K, ((if e = 0 then A - B else 0) + B) := by
        apply Finset.sum_congr rfl
        intro e _
        by_cases h : e = 0 <;> simp [h]
    _ = _ := by
        rw [Finset.sum_add_distrib, Fintype.sum_ite_eq' (0 : K) (fun _ => A - B),
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul, map_sub, map_one, C_eq_natCast]
        ring

private def response (A B : ℤ[X]) (f : Option K → ℤ[X]) (s : Option K) : ℤ[X] :=
  if s = some 0 then (C (Fintype.card K : ℤ) * A + X * B) * f none
  else A * (∑ c : K, f (some c)) + B * f none

private theorem sum_left {a : Tree} {A B : ℤ[X]} (ha : Counts a A B K)
    (f : Option K → ℤ[X]) (s : Option K × ℕ) :
    (∑ d : a.V → K, aggregateWeight f (combine (state a d) s)) =
    aggregateWeight (response A B f) s := by
  obtain ⟨_ | e, j⟩ := s
  · calc
      _ = X ^ j * (∑ d : a.V → K, aggregateWeight f (state a d)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro d _
        obtain ⟨_ | c,i⟩ := state a d <;> simp [aggregateWeight, combine, pow_add] <;> ring
      _ = _ := by rw [ha f]; simp [aggregateWeight, response]
  · by_cases h : e = 0
    · subst e
      let g : Option K → ℤ[X] := fun u => if u = none then X * f none else f none
      calc
        _ = X ^ j * (∑ d : a.V → K, aggregateWeight g (state a d)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro d _
          obtain ⟨_ | c, i⟩ := state a d <;> simp [aggregateWeight, combine, g, pow_add] <;> ring
        _ = _ := by
          rw [ha g]
          simp [aggregateWeight, response, g, nsmul_eq_mul]
          ring
    · let g : Option K → ℤ[X] := fun u => f (u.map (· - e⁻¹))
      have hg : (∑ c : K, g (some c)) = ∑ c : K, f (some c) :=
        (Equiv.subRight e⁻¹).sum_comp (fun c => f (some c))
      calc
        _ = X ^ j * (∑ d : a.V → K, aggregateWeight g (state a d)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro d _
          obtain ⟨_ | c, i⟩ := state a d <;> simp [aggregateWeight, combine, g, h, pow_add] <;> ring
        _ = _ := by rw [ha g, hg]; simp [aggregateWeight, response, g, h]

private theorem counts_link {a b : Tree} {A B D E : ℤ[X]}
    (ha : Counts a A B K) (hb : Counts b D E K) :
    Counts (link a b)
      (A * (C ((Fintype.card K : ℤ) - 1) * D + E))
      (B * ((C ((Fintype.card K : ℤ) - 1) + X) * D + E) +
        C (Fintype.card K : ℤ) * A * D) K := by
  intro f
  let pair : ((link a b).V → K) ≃ (a.V → K) × (b.V → K) :=
    Equiv.sumArrowEquivProdArrow a.V b.V K
  calc
    _ = ∑ d : (a.V → K) × (b.V → K), aggregateWeight f (combine (state a d.1) (state b d.2)) := by
      apply Fintype.sum_equiv pair
      intro d
      rw [state]
      rfl
    _ = ∑ d : b.V → K, aggregateWeight (response A B f) (state b d) := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      exact Finset.sum_congr rfl (fun d _ => sum_left ha f (state b d))
    _ = _ := by
      rw [hb (response A B f)]
      simp only [response, Option.some.injEq, reduceCtorEq, ite_false, sum_at_zero]
      ring

private theorem counts_tip (K : Type) [Field K] [DecidableEq K] [Fintype K] :
    Counts tip 1 0 K := by
  intro f
  let ev : (tip.V → K) ≃ K := Equiv.funUnique Unit K
  simp only [one_mul, zero_mul, add_zero]
  apply Fintype.sum_equiv ev
  intro d
  rw [state]
  simp only [aggregateWeight, pow_zero, one_mul]
  rfl

private theorem counts_exist (K : Type) [Field K] [DecidableEq K] [Fintype K] (a : Tree) :
    ∃ A B : ℤ[X], Counts a A B K ∧
      law (Fintype.card K) a = ((C ((Fintype.card K : ℤ) - 1) + X) * A + B, A) := by
  induction a with
  | tip => exact ⟨1, 0, counts_tip K, by simp [law]⟩
  | link a b ha hb =>
      obtain ⟨A, B, hA, hla⟩ := ha
      obtain ⟨D, E, hD, hlb⟩ := hb
      refine ⟨_, _, counts_link hA hD, ?_⟩
      rw [law, hla, hlb]
      simp only [map_sub, map_one]
      apply Prod.ext <;> dsimp <;> ring

theorem law_eq_sums (K : Type) [Field K] [DecidableEq K] [Fintype K] (a : Tree) :
    law (Fintype.card K) a = (sumLaw K a, sumActive K a) := by
  obtain ⟨A, B, h, hl⟩ := counts_exist K a
  rw [hl]
  apply Prod.ext
  · let f : Option K → ℤ[X] := fun u => if u = some 0 then X else 1
    change (C ((Fintype.card K : ℤ) - 1) + X) * A + B = sumLaw K a
    symm
    calc
      _ = ∑ d : a.V → K, aggregateWeight f (state a d) := by
        apply Finset.sum_congr rfl
        intro d _
        by_cases hc : (state a d).1 = some 0 <;> simp [exponent, aggregateWeight, f, pow_add, hc]
      _ = _ := by
        rw [h f]
        simp only [f, Option.some.injEq, reduceCtorEq, ite_false, sum_at_zero]
        ring
  · let f : Option K → ℤ[X] := fun u => if u = some 0 then 1 else 0
    change A = sumActive K a
    symm
    calc
      _ = ∑ d : a.V → K, aggregateWeight f (state a d) := by
        apply Finset.sum_congr rfl
        intro d _
        by_cases hc : (state a d).1 = some 0 <;> simp [aggregateWeight, f, hc]
      _ = _ := by
        rw [h f]
        simp [f]

end Nullity.Tree
