import Mathlib

/-!
An exact translation for the unused-rank process of A357961 and A357993.
The stream is indexed from 0. Its head is the first unused value.
No existence claim for a match in every dyadic block is made here.
-/

namespace DyadicCheckpoint

def weight (x : ℕ) := (Nat.digits 2 x).sum

theorem weigh (x : ℕ) : weight x = x%2 + weight (x/2) := by
  by_cases h : x = 0
  · subst x
    decide
  have hx : x%2 ≠ 0 ∨ x/2 ≠ 0 := by omega
  have eq := Nat.digits_add 2 (by decide) (x%2) (x/2) (by omega) hx
  rw [Nat.mod_add_div] at eq
  unfold weight
  rw [eq, List.sum_cons]

theorem highbit {e x : ℕ} (hx : x < 2^e) :
    weight (2^e+x) = weight x + 1 := by
  induction e generalizing x with
  | zero =>
    have hx0 : x=0 := by simpa using hx
    subst x
    decide
  | succ e ih =>
    rw [pow_succ] at hx ⊢
    rw [weigh (2^e*2+x), weigh x, show (2^e*2+x)%2 = x%2 by omega,
        show (2^e*2+x)/2 = 2^e+x/2 by omega, ih (x:=x/2) (by omega)]
    omega

theorem positive {x : ℕ} (hx : 0 < x) : 0 < weight x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    rw [weigh]
    by_cases h : x/2=0
    · omega
    have h' := ih (x/2) (by omega) (by omega)
    omega

structure State where
  last : ℕ
  rest : ℕ → ℕ

def step (s : State) : State :=
  let k := weight s.last - 1
  ⟨s.rest k, fun i => s.rest (if i < k then i else i+1)⟩

def shift (X r : ℕ) (s : State) : State :=
  ⟨X+s.last, fun i => if i=0 then r else X+s.rest (i-1)⟩

theorem shift_step {e r : ℕ} {s : State}
    (hp : 0 < s.last) (hx : s.last < 2^e) :
    step (shift (2^e) r s) = shift (2^e) r (step s) := by
  have hw := positive hp
  simp only [shift,step,highbit hx,Nat.add_sub_cancel, Nat.ne_of_gt hw, if_false]
  congr 1
  funext i
  cases i with
  | zero => simp [hw]
  | succ i =>
    by_cases hb : i+1 < weight s.last
    · have hc : i < weight s.last - 1 := by omega
      simp [hb, hc]
    · have hc : ¬ i < weight s.last - 1 := by omega
      simp [hb, hc]

theorem shift_interval {e r : ℕ} {s : State} (D : ℕ)
    (h : ∀ i < D, 0 < (step^[i] s).last ∧ (step^[i] s).last < 2^e) :
    step^[D] (shift (2^e) r s) = shift (2^e) r (step^[D] s) := by
  induction D with
  | zero => rfl
  | succ D ih =>
    have g := h D (by omega)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih (fun i hi => h i (by omega)), shift_step g.1 g.2]

end DyadicCheckpoint
#print axioms DyadicCheckpoint.highbit
#print axioms DyadicCheckpoint.shift_step
#print axioms DyadicCheckpoint.shift_interval

