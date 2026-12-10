import Mathlib

namespace OMA.A333456Counting
open Finset

private theorem sum_succ (xs : List ℕ) :
    (xs.map Nat.succ).sum = xs.sum + xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]; omega

/-- An integer with at most K decimal digits and digit sum at most B
injects into the ordered compositions of K+B+1. -/
theorem low_digit_count (K B : ℕ) :
    ((Finset.range (10^K)).filter (fun v => (Nat.digits 10 v).sum ≤ B)).card ≤ 2^(K+B) := by
  let D := (Finset.range (10^K)).filter (fun v => (Nat.digits 10 v).sum ≤ B)
  let encode (v : {x // x ∈ D}) : Composition (K+B+1) := by
    let digits := Nat.digits 10 v.val
    have hm := mem_filter.mp v.property
    have len : digits.length ≤ K :=
      (Nat.digits_length_le_iff (b:=10) (by decide) v.val).mpr (mem_range.mp hm.1)
    have small : digits.sum ≤ B := hm.2
    let fill := K+B+1-(digits.map Nat.succ).sum
    have hp : 0 < fill := by dsimp [fill]; rw [sum_succ]; omega
    refine ⟨digits.map Nat.succ ++ [fill], ?_, ?_⟩
    · intro i hi
      simp only [List.mem_append, List.mem_map, List.mem_singleton] at hi
      rcases hi with ⟨j,hj,rfl⟩ | rfl
      · exact Nat.succ_pos _
      · exact hp
    · simp only [List.sum_append, List.sum_singleton,fill,sum_succ]
      omega
  have injective : Function.Injective encode := by
    intro a b eqC
    have eqD := congrArg (fun c : Composition (K+B+1) => c.blocks.dropLast.map Nat.pred) eqC
    have digits : Nat.digits 10 a.val = Nat.digits 10 b.val := by
      simpa [encode,List.map_map,Function.comp_def] using eqD
    apply Subtype.ext
    exact Nat.digits_inj_iff.mp digits
  have sized := Fintype.card_le_of_injective encode injective
  simpa [D,composition_card] using sized


/-- For m possible prime factors there is an exponential saving against the
whole range.  The exponent 72 clears the rational exponent in the paper. -/
theorem product_digit_saving (B L m : ℕ) (hm : 2 ≤ m) (hL : 2*B ≤ 9*L) :
    ((Finset.range ((10^L)^m)).filter (fun v => (Nat.digits 10 v).sum ≤ B)).card ^ 72 *
        2^(m*B) ≤ ((10^L)^m)^72 := by
  have hmB : 2*B ≤ m*B := Nat.mul_le_mul_right B hm
  have hmL : 2*(m*B) ≤ 9*(L*m) := by
    simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using Nat.mul_le_mul_right m hL
  have hnum : 16*(72*(L*m+B)+m*B) ≤ 53*(72*(L*m)) := by omega
  have hmain : 2^(72*(L*m+B)+m*B) ≤ 10^((L*m)*72) := by
    apply (Nat.pow_le_pow_iff_left (by decide : (16 : ℕ) ≠ 0)).mp
    calc
      (2^(72*(L*m+B)+m*B))^16 = 2^(16*(72*(L*m+B)+m*B)) := by
        rw [← pow_mul]; congr 1; ring
      _ ≤ 2^(53*(72*(L*m))) := Nat.pow_le_pow_right (by decide) hnum
      _ = ((2:ℕ)^53)^(72*(L*m)) := pow_mul _ _ _
      _ ≤ ((10:ℕ)^16)^(72*(L*m)) := Nat.pow_le_pow_left (by decide) _
      _ = (10^((L*m)*72))^16 := by
        rw [← pow_mul, ← pow_mul]; congr 1; ring
  have hc := low_digit_count (L*m) B
  rw [pow_mul] at hc
  calc
    _ ≤ (2^(L*m+B))^72 * 2^(m*B) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hc _)
    _ = 2^(72*(L*m+B)+m*B) := by
      rw [← pow_mul, ← pow_add]; congr 1; ring
    _ ≤ 10^((L*m)*72) := hmain
    _ = ((10^L)^m)^72 := by rw [pow_mul, pow_mul]

end OMA.A333456Counting
#print axioms OMA.A333456Counting.low_digit_count

#print axioms OMA.A333456Counting.product_digit_saving
