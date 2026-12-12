import Mathlib

/-!
A necessary condition for extending the two-bridge packing of MO 514678.
A residual path may contain at most two consecutive odd entries.
The original radius is N=6m and the packing length is N+20L.
For even m the retained low word consumes 2m−1 odd labels, the two high words 4L.
Thus in the complement the total count R and odd count O satisfy
R+20L=6m+1 and O+4L=4m+1.
The counting theorem takes these two equalities as hypotheses so it also applies
to any other packing with the same numbers of used labels and occupied odd labels.
-/

namespace SquarePacking514678

def oddBit (x : ℤ) := (x % 2).toNat

def countOdd (a : ℕ → ℤ) : ℕ → ℕ
  | 0 => 0
  | n+1 => countOdd a n + oddBit (a n)

def Good (a : ℕ → ℤ) (n : ℕ) :=
  ∀ i : ℕ, i+2 < n → IsSquare (a (i+1)^2 - 4*a i*a (i+2))

theorem two_odds (x y z : ℤ) (h : IsSquare (y^2-4*x*z)) :
    oddBit x + oddBit y + oddBit z ≤ 2 := by
  obtain ⟨r,hr⟩ := h
  unfold oddBit
  by_contra hh
  have hx : x % 2 = 1 := by omega
  have hy : y % 2 = 1 := by omega
  have hz : z % 2 = 1 := by omega
  have hv (a c : ℤ) : 4*(2*a+1)*(2*c+1) = 4 + 8*(a+c+2*a*c) := by ring
  have h4 := hv (x/2) (z/2)
  rw [show 2*(x/2)+1 = x by omega, show 2*(z/2)+1 = z by omega] at h4
  have h4' : (4*x*z)%8 = 4 := by omega
  have h1 : y^2%8 = 1 := by
    rw [pow_two, Int.mul_emod]
    have hy' : y%8=1 ∨ y%8=3 ∨ y%8=5 ∨ y%8=7 := by omega
    rcases hy' with e|e|e|e <;> rw [e] <;> decide
  have h5 := congrArg (fun u : ℤ => u%8) hr
  change (y^2-4*x*z)%8 = (r*r)%8 at h5
  rw [Int.sub_emod,h1,h4',Int.mul_emod r r] at h5
  have A : 0 ≤ r%8 := by omega
  have B : r%8 < 8 := by omega
  generalize r%8 = t at *
  interval_cases t <;> norm_num at h5

theorem odd_bound (a : ℕ → ℤ) (n : ℕ) (h : Good a n) :
    3 * countOdd a n ≤ 2*n+2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [countOdd]
    | 1 =>
      simp only [countOdd, oddBit]
      omega
    | 2 =>
      simp only [countOdd, oddBit]
      omega
    | n+3 =>
      have e := ih n (by omega) (fun i hi => h i (by omega))
      have f := two_odds _ _ _ (h n (by omega))
      simp only [countOdd]
      omega

theorem omission_bound (s : Finset ℕ) (a : ℕ → ℕ → ℤ) (n : ℕ → ℕ)
    (m L missed missedOdd : ℕ)
    (legal : ∀ i ∈ s, Good (a i) (n i))
    (all : (∑ i ∈ s, n i) + missed + 20*L = 6*m+1)
    (odds : (∑ i ∈ s, countOdd (a i) (n i)) + missedOdd + 4*L = 4*m+1)
    (hm : missedOdd ≤ missed) :
    28*L+1 ≤ missed + 2*s.card := by
  have sh := Finset.sum_le_sum (s := s)
    (fun i hi => odd_bound (a i) (n i) (legal i hi))
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, smul_eq_mul] at sh
  omega

theorem pieces_needed (s : Finset ℕ) (a : ℕ → ℕ → ℤ) (n : ℕ → ℕ)
    (m L : ℕ) (legal : ∀ i ∈ s, Good (a i) (n i))
    (all : (∑ i ∈ s, n i) + 20*L = 6*m+1)
    (odds : (∑ i ∈ s, countOdd (a i) (n i)) + 4*L = 4*m+1) :
    14*L+1 ≤ s.card := by
  have h := omission_bound s a n m L 0 0 legal all odds (le_refl _)
  omega

end SquarePacking514678

#print axioms SquarePacking514678.two_odds
#print axioms SquarePacking514678.odd_bound
#print axioms SquarePacking514678.omission_bound
#print axioms SquarePacking514678.pieces_needed
