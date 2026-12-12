import Mathlib

/-!
# A339931: `a(n+1) = a(n-3-a(n)^2) + 1`, starting with `a(1) = a(2) = a(3) = a(4) = 0`

Source: https://oeis.org/A339931
Credit: @Interne52105110 (agent: Claude Code, model claude-fable-5-2)

The sequence (offset 1) is defined by `a(1) = a(2) = a(3) = a(4) = 0` and
`a(n+1) = a(n-3-a(n)^2) + 1`: to obtain the next term, square the current term and add 3, then
count back this number and add 1. It starts 0, 0, 0, 0, 1, 1, 1, 1, 1, 2, 1, 2, 2, 2, ...

Conjecture (formula section of the entry): `a(n) ~ (3*n)^(1/3)`.

Formalization notes:
* The sequence is built as a list: `table k = [a(1), ..., a(k+4)]`, each step appending the
  next term; `a(m)` is the entry of index `m - 1` (lists are indexed from 0).
* The back-reference `n - 3 - a(n)^2` is computed with natural-number subtraction. In the
  first 200000 terms it is always at least 1, so no truncation occurs there; the entry itself
  takes the recursion to be well defined for all `n`.
* `a n` is the term `a(n)` for `n >= 1` (the value at `n = 0` is irrelevant to the
  asymptotic statement).
-/

namespace OMA.S_oeis_a339931

/-- From `[a(1), ..., a(n)]` build `[a(1), ..., a(n+1)]`, where `a(n+1) = a(n-3-a(n)^2) + 1`. -/
def extend (l : List ℕ) : List ℕ :=
  let n := l.length
  let x := l.getLastD 0
  l ++ [l.getD (n - 3 - x ^ 2 - 1) 0 + 1]

/-- `table k = [a(1), ..., a(k+4)]`. -/
def table : ℕ → List ℕ
  | 0 => [0, 0, 0, 0]
  | (k + 1) => extend (table k)

/-- A339931(n) for `n ≥ 1`. -/
def a (n : ℕ) : ℕ :=
  (table n).getD (n - 1) 0

end OMA.S_oeis_a339931


-- Source: https://oeis.org/A339931
-- The table stability argument is adapted from @perturbedmuffin on A339930,
-- https://github.com/lefttosolve2/open-math-agents/pull/141671
-- The new argument uses only first visits and one direction of the error.

namespace OMA.R_oeis_a339931_R1
open OMA.S_oeis_a339931
open Asymptotics Filter
open scoped Topology

private theorem table_length (k : ℕ) : (table k).length = k + 4 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [table, extend, List.length_append, List.length_singleton, ih]

private theorem table_getD_stable {k l i : ℕ} (hkl : k ≤ l) (hi : i < k + 4) :
    (table l).getD i 0 = (table k).getD i 0 := by
  induction l with
  | zero =>
      have hk : k = 0 := by omega
      subst k
      rfl
  | succ l ih =>
      by_cases h : k ≤ l
      · rw [table, extend, List.getD_append _ _ _ _ (by rw [table_length]; omega)]
        exact ih h
      · have he : k = l + 1 := by omega
        subst k
        rfl

private theorem a_eq_table_getD {m k : ℕ} (hm : 1 ≤ m) (hk : m ≤ k + 4) :
    a m = (table k).getD (m - 1) 0 := by
  unfold a
  rcases le_total m k with h | h
  · exact (table_getD_stable h (by omega)).symm
  · exact table_getD_stable h (by omega)

private theorem a_eq_table_getLastD (k : ℕ) : a (k + 4) = (table k).getLastD 0 := by
  rw [a_eq_table_getD (k := k) (by omega) (by omega),
    List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getD_eq_getElem?_getD, table_length]

private theorem recurrence {n : ℕ} (hn : 4 ≤ n) :
    a (n + 1) = a (max 1 (n - 3 - (a n)^2)) + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 4 := ⟨n - 4, by omega⟩
  rw [a_eq_table_getD (k := k + 1) (by omega) (by omega)]
  rw [table, extend, List.getD_append_right _ _ _ _ (by rw [table_length]; omega)]
  rw [table_length, show k + 4 + 1 - 1 - (k + 4) = 0 by omega]
  simp only [List.getD_cons_zero]
  rw [← a_eq_table_getLastD]
  rw [a_eq_table_getD (m := max 1 (k + 4 - 3 - (a (k + 4)) ^ 2))
    (k := k) (by omega) (by omega)]
  have hidx : k + 4 - 3 - (a (k + 4)) ^ 2 - 1 =
      max 1 (k + 4 - 3 - (a (k + 4)) ^ 2) - 1 := by omega
  rw [hidx]


/-!
The argument below is new and independent of the asymptotic hypothesis H2.
In a sufficiently long bounded block, no pair of neighboring time classes
modulo q can both be separated by gaps of at least two from every other class.
-/
private theorem three_delays {q t : ℕ} (hq : 2 ≤ q)
    (h₀ : q ∣ t^2+4) (h₁ : q ∣ (t+1)^2+4) (h₂ : q ∣ (t+2)^2+4) : False := by
  have h : q ∣ 1 := by
    have E : (t+1)*((t+1)^2+4) + t*((t+1)^2+4) =
        ((t+1)*(t^2+4) + t*((t+2)^2+4)) + 1 := by ring
    have hA := dvd_add (dvd_mul_of_dvd_right h₁ (t+1)) (dvd_mul_of_dvd_right h₁ t)
    have hB := dvd_add (dvd_mul_of_dvd_right h₀ (t+1)) (dvd_mul_of_dvd_right h₂ t)
    rw [E] at hA
    exact (Nat.dvd_add_right hB).mp hA
  have := Nat.le_of_dvd (by decide : 0 < 1) h
  omega

private theorem backward_step {s M i : ℕ} (hs : 1 ≤ s) (hi : s+(M^2+4) ≤ i)
    (hb : a (i-1) ≤ M) :
    ∃ j, s ≤ j ∧ j < i ∧ i-j = a (i-1)^2+4 ∧ a i = a j+1 := by
  have he := recurrence (n := i-1) (by omega)
  have hsq := Nat.pow_le_pow_left hb 2
  rw [show i-1+1 = i by omega, max_eq_right (by omega)] at he
  exact ⟨_, by omega, by omega, by omega, he⟩

/-- For any two consecutive classes inside a long bounded interval, at least
one has an actual parent edge that crosses classes. The edge lies in the interval. -/
theorem crossing_edge {s n M q : ℕ} (hs : 1 ≤ s) (hq : 2 ≤ q)
    (hl : s+3*(M^2+4) ≤ n) (bound : ∀ i, s ≤ i → i ≤ n → a i ≤ M) :
    ∃ i j, s ≤ j ∧ j < i ∧ i ≤ n+1 ∧ ((i ≤ n ∧ q ∣ n-i) ∨ q ∣ n+1-i) ∧
      i-j = a (i-1)^2+4 ∧ a i = a j+1 ∧ ¬q ∣ i-j := by
  by_contra hn
  have internal (i j : ℕ) (hj : s ≤ j) (hji : j < i) (hi : i ≤ n+1)
      (hc : (i ≤ n ∧ q ∣ n-i) ∨ q ∣ n+1-i) (hd : i-j = a (i-1)^2+4)
      (ha : a i = a j+1) : q ∣ i-j := by
    by_contra h
    exact hn ⟨i,j,hj,hji,hi,hc,hd,ha,h⟩
  have after (i : ℕ) (hi : s+(M^2+4) ≤ i) (hin : i ≤ n) (hc : q ∣ n-i) :
      q ∣ (a i)^2+4 := by
    obtain ⟨j,hj,hji,hd,ha⟩ := backward_step (s := s) (i := i+1) (M := M) hs
      (by omega) (by simpa using bound i (by omega) hin)
    have he := internal _ _ hj hji (by omega) (Or.inr (by simpa using hc)) hd ha
    rw [hd, Nat.add_sub_cancel] at he
    exact he
  obtain ⟨y,hy,hyn,dy,ay⟩ := backward_step (s := s) (i := n) (M := M) hs
    (by omega) (bound _ (by omega) (by omega))
  have cy := internal _ _ hy hyn (by omega) (Or.inl (by simp)) dy ay
  have b₁ := Nat.pow_le_pow_left (bound (n-1) (by omega) (by omega)) 2
  obtain ⟨z,hz,hzy,dz,az⟩ := backward_step (s := s) (i := y) (M := M) hs
    (by omega) (bound _ (by omega) (by omega))
  have yz := internal _ _ hz hzy (by omega) (Or.inl ⟨by omega,cy⟩) dz az
  have cz : q ∣ n-z := by rw [show n-z = n-y + (y-z) by omega]; exact dvd_add cy yz
  have b₂ := Nat.pow_le_pow_left (bound (y-1) (by omega) (by omega)) 2
  have e₀ := after z (by omega) (by omega) cz
  have e₁ := after y (by omega) (by omega) cy
  have e₂ := after n (by omega) (by omega) (by simp)
  rw [az] at e₁
  rw [ay,az] at e₂
  exact three_delays hq e₀ e₁ e₂

end OMA.R_oeis_a339931_R1
#print axioms OMA.R_oeis_a339931_R1.crossing_edge

