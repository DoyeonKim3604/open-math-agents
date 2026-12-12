import OMAReductions.R_oeis_a343419_R3
import Mathlib

-- Credit: @DoyeonKim3604
-- Source: https://lefttosolve.com/api/desk/board?problem=oeis-a343419&since=2396972
-- The boundary localization is based on #2397225. H1 gives simultaneous
-- witnesses by a maximum-index sink ordering, for arbitrary boundary width.
namespace OMA.R_oeis_a343419_R3_H2_R1
open OMA.S_oeis_a343419
open scoped Classical

def H1 : Prop :=
  ∀ (q : ℕ) (A B : ℕ → Prop),
    (∀ i k l h, A (i+k) → B (l+k) → A (l+h) → i ≤ l → h ≤ k → A (i+h)) →
    (∀ i k l h, B (i+k) → A (l+k) → B (l+h) → i ≤ l → h ≤ k → B (i+h)) →
    (∀ a b, A a → B b → a ≠ b) → (∀ b, B b → b ≤ q) → (A 0 ∨ B 0) →
    ∃ r : Bool × ℕ → ℕ,
      (∀ u v, u.2 ≤ q → v.2 ≤ q → r u = r v → u = v) ∧
      (∀ i j, i ≤ q → j ≤ q → A (i+j) → r (true,i) < r (false,j)) ∧
      (∀ i j, i ≤ q → j ≤ q → B (i+j) → r (false,j) < r (true,i)) ∧
      ∀ t ≤ q, ¬ A t → ¬ B t →
       (∃ i ≤ q, ∃ j ≤ q, i+j=t ∧ r (false,j) < r (true,i)) ∧
       (∃ i ≤ q, ∃ j ≤ q, i+j=t ∧ r (true,i) < r (false,j))

def H2 : Prop :=
  (∀ (q : ℕ) (A B : ℕ → Prop),
    (∀ i k l h, A (i+k) → B (l+k) → A (l+h) → i ≤ l → h ≤ k → A (i+h)) →
    (∀ i k l h, B (i+k) → A (l+k) → B (l+h) → i ≤ l → h ≤ k → B (i+h)) →
    (∀ a b, A a → B b → a ≠ b) → (∀ b, B b → b ≤ q) → (A 0 ∨ B 0) →
    ∃ r : Bool × ℕ → ℕ,
      (∀ u v, u.2 ≤ q → v.2 ≤ q → r u = r v → u = v) ∧
      (∀ i j, i ≤ q → j ≤ q → A (i+j) → r (true,i) < r (false,j)) ∧
      (∀ i j, i ≤ q → j ≤ q → B (i+j) → r (false,j) < r (true,i)) ∧
      ∀ t ≤ q, ¬ A t → ¬ B t →
       (∃ i ≤ q, ∃ j ≤ q, i+j=t ∧ r (false,j) < r (true,i)) ∧
       (∃ i ≤ q, ∃ j ≤ q, i+j=t ∧ r (true,i) < r (false,j))) →
  let T (j : ℕ) := (Finset.univ : Finset (Equiv.Perm (Fin j))).image (diffSet j)
  let F (j m b : ℕ) := ((T j).filter fun D =>
    m ≠ b ∧ (m : ℤ) ∉ D ∧ -(b : ℤ) ∉ D ∧
    (∀ d : ℕ, 0 < d → d < m → (d : ℤ) ∈ D) ∧
    (∀ d : ℕ, 0 < d → d < b → -(d : ℤ) ∈ D)).card
  let C (n m b : ℕ) :=
    let M := n-1-min m b
    let q := n-1-max m b
    let I := (Finset.range (M+1)).powerset ×ˢ (Finset.range (q+1)).powerset
    let T (A B : Finset ℕ) := ∀ i k l h : ℕ,
      i+k ∈ A → l+k ∈ B → l+h ∈ A → i ≤ l → h ≤ k → i+h ∈ A
    (I.filter fun z => M ∈ z.1 ∧ q ∈ z.2 ∧ (0 ∈ z.1 ∨ 0 ∈ z.2) ∧
      Disjoint z.1 z.2 ∧ T z.1 z.2 ∧ T z.2 z.1 ∧
      (∀ x ∈ z.1, ∀ y ∈ z.1, n-1 ≤ x+y → x+y-(n-1) ∈ z.1)).card
  ∀ n m b : ℕ, 1 ≤ m → m < n → 1 ≤ b → b < n → n < m+b → m ≠ b →
    F n m b = C n m b

def H3 : Prop :=
  let C (n m b : ℕ) :=
    let M := n-1-min m b
    let q := n-1-max m b
    let I := (Finset.range (M+1)).powerset ×ˢ (Finset.range (q+1)).powerset
    let T (A B : Finset ℕ) := ∀ i k l h : ℕ,
      i+k ∈ A → l+k ∈ B → l+h ∈ A → i ≤ l → h ≤ k → i+h ∈ A
    (I.filter fun z => M ∈ z.1 ∧ q ∈ z.2 ∧ (0 ∈ z.1 ∨ 0 ∈ z.2) ∧
      Disjoint z.1 z.2 ∧ T z.1 z.2 ∧ T z.2 z.1 ∧
      (∀ x ∈ z.1, ∀ y ∈ z.1, n-1 ≤ x+y → x+y-(n-1) ∈ z.1)).card
  ∀ n m b : ℕ, 1 ≤ m → m ≤ n-2 → 1 ≤ b → b ≤ n-2 → n+1 < m+b → m ≠ b →
    C n m b ≤ C (n-1) m b + C (n-1) (m-1) (b-1)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a343419_R3.H2 := by
  intro real enc count n m b hm em hb eb h
  by_cases e : m = b
  · subst m
    simp
  have first := enc real n m b hm (by omega) hb (by omega) (by omega) e
  have snd := enc real (n-1) m b hm (by omega) hb (by omega) (by omega) e
  have last := enc real (n-1) (m-1) (b-1) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)
  exact first.le.trans ((count n m b hm em hb eb h e).trans
    (Nat.add_le_add snd.ge last.ge))

end OMA.R_oeis_a343419_R3_H2_R1
