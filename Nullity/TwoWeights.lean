module

public import Nullity.Weights

@[expose] public section

namespace Nullity.Weights

variable {s t X Y : ℤ}

private theorem first_lt (hs : 0 < s) (ht : 0 < t) (h : t ≤ 2*s^2)
    (L j n : ℕ) (hl : 4*(j+(n+1)) ≤ L)
    (b c : Fin (n+1) → Bool) (hb : b 0 = true) (hc : c 0 = false) :
    part s t L j (n+1) b < part s t L j (n+1) c := by
  rw [split_part, split_part s t L j n c, hb, hc, Bool.toNat_true, Bool.toNat_false,
      Nat.add_zero (2*j)]
  have hu := tail_lt hs ht h L j n (by omega) (fun i => b i.succ) (fun i => c i.succ)
  linarith only [hu, W_gap s t L j (by omega)]

private theorem weighted_injective (hs : 0 < s) (ht : 0 < t) (h : t ≤ 2*s^2)
    (hX : 0 < X) (hY : 0 < Y) (L R j n : ℕ)
    (hl : 4*(j+n) ≤ L) (hr : 4*(j+n) ≤ R) :
    Function.Injective (fun b => X * part s t L j n b + Y * part s t R j n b) := by
  induction n generalizing j with
  | zero =>
    intro b c _
    exact funext fun i => Fin.elim0 i
  | succ n ih =>
    intro b c he
    change X * part s t L j (n+1) b + Y * part s t R j (n+1) b =
           X * part s t L j (n+1) c + Y * part s t R j (n+1) c at he
    have h₀ : b 0 = c 0 := by
      have hlt (u v : Fin (n+1) → Bool) (hu : u 0 = true) (hv : v 0 = false) :
          X * part s t L j (n+1) u + Y * part s t R j (n+1) u <
          X * part s t L j (n+1) v + Y * part s t R j (n+1) v :=
        add_lt_add (mul_lt_mul_of_pos_left (first_lt hs ht h L j n hl u v hu hv) hX)
          (mul_lt_mul_of_pos_left (first_lt hs ht h R j n hr u v hu hv) hY)
      cases hb : b 0 <;> cases hc : c 0 <;> try rfl
      · exact False.elim ((hlt c b hc hb).ne he.symm)
      · exact False.elim ((hlt b c hb hc).ne he)
    simp only [split_part, h₀, mul_add] at he
    have ht' : (fun i : Fin n => b i.succ) = (fun i : Fin n => c i.succ) := by
      apply ih (j+1) (by omega) (by omega)
      dsimp
      linarith only [he]
    funext i
    cases i using Fin.cases with
    | zero => exact h₀
    | succ k => exact congrFun ht' k

theorem encode2_injective (hs : 0 < s) (ht : 0 < t) (h : t ≤ 2*s^2)
    (hX : 0 < X) (hY : 0 < Y) (m : ℕ) :
    Function.Injective (encode2 s t X Y m) := by
  intro b c he
  apply weighted_injective hs ht h hX hY (4*m+1) (4*m) 0 m (by omega) (by omega)
  simpa only [part, encode2, encode, Nat.zero_add] using he

end Nullity.Weights
