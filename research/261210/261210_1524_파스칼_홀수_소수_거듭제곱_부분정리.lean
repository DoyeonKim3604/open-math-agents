import Mathlib

/-! Standalone certificate of the odd-prime-power two-final-row case of
Left to Solve mo-514243.R1.H2. The general H2 remains open.
The row-sum and modular helpers below are from @anywheredoor's public
work on the even step. Source: https://lefttosolve.com/api/desk/board?problem=mo-514243.R1.H1
Notes 827491, 827495, 827496, 827497, 827498. The final theorem treats R itself. -/
namespace PascalOddPrimePower

open Finset

def rowPrefix (r k : ℕ) : ℤ :=
  ∑ s ∈ range (k+1), (r.choose s : ℤ)

def profileTotal (κ : ℕ → ℕ) (r : ℕ) : ℤ :=
  ∑ j ∈ Icc 2 r, rowPrefix j (κ j)

def profileCap (κ : ℕ → ℕ) (R : ℕ) : Prop :=
  ∀ r, 2 ≤ r → r ≤ R → κ r ≤ r-1

def lowerPrefix (r b : ℕ) : ℤ :=
  rowPrefix (r+1) (min b (r-1)+1) - 3 - (min b (r-1) : ℕ)

def upperPrefix (r : ℕ) : ℤ :=
  (2:ℤ)^(r+1) - (r : ℤ) - 3

private theorem sum_rows_succ (f : ℕ → ℤ) {r : ℕ} (hr : 1 ≤ r) :
    (∑ j ∈ Icc 2 (r+1), f j) = (∑ j ∈ Icc 2 r, f j) + f (r+1) := by
  have hcc : Icc 2 (r+1) = insert (r+1) (Icc 2 r) := by
    ext j
    simp only [mem_Icc,mem_insert]
    omega
  rw [hcc, sum_insert (by simp)]
  ring

private theorem prefix_succ (r k : ℕ) :
    rowPrefix r (k+1) = rowPrefix r k + (r.choose (k+1) : ℤ) := by
  simp only [rowPrefix, sum_range_succ]

theorem prefix_pascal (r k : ℕ) :
    rowPrefix (r+1) (k+1) = rowPrefix r (k+1) + rowPrefix r k := by
  unfold rowPrefix
  rw [sum_range_succ' (f := fun s => ((r+1).choose s : ℤ)),
    sum_range_succ' (f := fun s => (r.choose s : ℤ)) (n := k+1)]
  simp only [Nat.choose_succ_succ, Nat.cast_add, Nat.choose_zero_right, Nat.cast_one,
    sum_add_distrib]
  ring

theorem prefix_full {r : ℕ} (hr : 1 ≤ r) :
    rowPrefix r (r-1) = (2:ℤ)^r-1 := by
  have hh : rowPrefix r r = (2:ℤ)^r := by
    unfold rowPrefix
    exact_mod_cast Nat.sum_range_choose r
  rw [show r=(r-1)+1 from by omega] at hh
  rw [prefix_succ] at hh
  have he : r-1+1=r := by omega
  rw [he,Nat.choose_self] at hh
  exact eq_sub_of_add_eq (by simpa using hh)

private theorem prefix_full_succ (r : ℕ) :
    rowPrefix (r+1) r = (2:ℤ)^(r+1)-1 := by
  simpa using prefix_full (r := r+1) (by omega)

theorem constant_cap_sum {r : ℕ} (hr : 1 ≤ r) (b : ℕ) :
    (∑ j ∈ Icc 2 r, rowPrefix j (min b (j-1))) = lowerPrefix r b := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases h0 : r=0
    · subst r
      norm_num [lowerPrefix,rowPrefix,Finset.Icc_eq_empty_of_lt (show 1<2 by decide),
        sum_range_succ]


    · have hr' : 1 ≤ r := by omega
      rw [sum_rows_succ _ hr', ih hr']
      unfold lowerPrefix
      by_cases hb : b≤r-1
      · rw [min_eq_left hb, min_eq_left (show b≤r+1-1 by omega)]
        rw [prefix_pascal (r+1) b]
        ring
      · have hb₁ : r-1 ≤ b := by omega
        have hb₂ : r+1-1 ≤ b := by omega
        rw [min_eq_right hb₁,min_eq_right hb₂]
        have h₁ : r-1+1=r := by omega
        have h₂ : r+1-1+1=r+1 := by omega
        rw [h₁,h₂,show r+1-1=r by omega,prefix_full_succ r,prefix_full_succ (r+1)]
        push_cast [Nat.cast_sub hr']
        rw [pow_succ (2:ℤ) (r+1)]
        ring

theorem full_sum {r : ℕ} (hr : 1 ≤ r) :
    (∑ j ∈ Icc 2 r, rowPrefix j (j-1)) = upperPrefix r := by
  have h (j : ℕ) (hj : j ∈ Icc 2 r) : j-1 ≤ r := by
    have := (mem_Icc.mp hj).2
    omega
  calc
    _ = ∑ j ∈ Icc 2 r, rowPrefix j (min r (j-1)) :=
      sum_congr rfl fun j hj => by rw [min_eq_right (h j hj)]
    _ = lowerPrefix r r := constant_cap_sum hr r
    _ = upperPrefix r := by
      unfold lowerPrefix upperPrefix
      rw [min_eq_right (show r-1≤r by omega),show r-1+1=r by omega,
        prefix_full_succ r]
      push_cast [Nat.cast_sub hr]
      ring

private theorem centre_total {R : ℕ} (hr : 1≤R) :
    (∑ r ∈ Icc 2 R, (2:ℤ)^(r-1)) = (2:ℤ)^R-2 := by
  induction R with
  | zero => omega
  | succ R ih =>
    by_cases h : R=0
    · subst R
      norm_num [Finset.Icc_eq_empty_of_lt (show 1<2 by decide)]
    · rw [sum_rows_succ _ (by omega),ih (by omega),show R+1-1=R by omega,
        pow_succ (2:ℤ) R]
      ring

theorem aggregate_balance_iff {R : ℕ} (hr : 1≤R) (κ : ℕ → ℕ) :
    (∑ r ∈ Icc 2 R, (rowPrefix r (κ r) - (2:ℤ)^(r-1)))=0 ↔
      profileTotal κ R=(2:ℤ)^R-2 := by
  rw [sum_sub_distrib,centre_total hr,sub_eq_zero]
  rfl

private theorem rowPrefix_cast {p r k : ℕ} :
    (rowPrefix r k : ZMod p) = ∑ i ∈ range (k+1), (r.choose i : ZMod p) := by
  unfold rowPrefix
  push_cast
  rfl

private theorem choose_alternates_mod {p m : ℕ} (hm : 1 ≤ m)
    (hzero : ∀ i, 0 < i → i < m → (m.choose i : ZMod p)=0) :
    ∀ i < m, ((m-1).choose i : ZMod p) = (-1:ZMod p)^i := by
  intro i hi
  induction i with
  | zero => simp
  | succ i ih =>
    have he : m.choose (i+1) = (m-1).choose i + (m-1).choose (i+1) := by
      nth_rw 1 [show m=(m-1)+1 by omega]
      rw [Nat.choose_succ_succ]
    have ha : (m.choose (i+1) : ZMod p) =
        ((m-1).choose i : ZMod p) + ((m-1).choose (i+1) : ZMod p) := by
      rw [← Nat.cast_add,he]
    rw [hzero (i+1) (by omega) hi,ih (by omega)] at ha
    rw [pow_succ]
    linear_combination -ha

private theorem geometric_sign {p : ℕ} [Fact p.Prime] (hp : 2 < p) (n : ℕ) :
    (∑ i ∈ range n, (-1:ZMod p)^i)=0 ∨ (∑ i ∈ range n, (-1:ZMod p)^i)=1 := by
  have ht : (2 : ZMod p) ≠ 0 := by
    intro he
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast he)
    exact (not_le_of_gt hp) (Nat.le_of_dvd (by decide) hd)
  have hne : ((-1 : ZMod p)-1) ≠ 0 := by
    rw [show (-1 : ZMod p)-1 = -(2:ZMod p) by ring,neg_ne_zero]
    exact ht
  have hh : ((-1:ZMod p)^n)^2=(1:ZMod p)^2 := by
    rw [← pow_mul,Nat.mul_comm,pow_mul]
    simp
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with ha | ha
  · apply Or.inl
    apply mul_right_cancel₀ hne
    rw [geom_sum_mul,ha]
    simp
  · apply Or.inr
    apply mul_right_cancel₀ hne
    rw [geom_sum_mul,ha,one_mul]

/-- In the odd-prime-power last row, two arbitrary final prefixes cannot
balance the earlier full rows. Every cutoff through R-2 is maximal. -/
theorem prime_power_last_two {p e R : ℕ} (hp : p.Prime) (hp₂ : 2 < p)
    (he : 0 < e) (hR : R = p ^ e) (h₃ : 3 ≤ R)
    (κ : ℕ → ℕ) (hc : profileCap κ R)
    (hF : ∀ r, 2 ≤ r → r ≤ R - 2 → κ r = r - 1) :
    (∑ r ∈ Icc 2 R, (rowPrefix r (κ r) - (2:ℤ) ^ (r-1))) ≠ 0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hz (i : ℕ) (hi : 0 < i) (hiR : i < R) : (R.choose i : ZMod p) = 0 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mpr
    rw [hR]
    exact hp.dvd_choose_pow (by omega) (by omega)
  have hr : (rowPrefix R (κ R) : ZMod p) = 1 := by
    have hk := hc R (by omega) le_rfl
    rw [rowPrefix_cast]
    calc
      _ = (R.choose 0 : ZMod p) := by
        apply sum_eq_single 0
        · intro i hi hn
          exact hz i (by omega) (by have := mem_range.mp hi; omega)
        · simp
      _ = _ := by simp
  have hs : (rowPrefix (R-1) (κ (R-1)) : ZMod p) = 0 ∨
      (rowPrefix (R-1) (κ (R-1)) : ZMod p) = 1 := by
    have hk := hc (R-1) (by omega) (by omega)
    rw [rowPrefix_cast]
    have ha : (∑ i ∈ range (κ (R-1)+1), ((R-1).choose i : ZMod p)) =
        ∑ i ∈ range (κ (R-1)+1), (-1:ZMod p)^i := by
      apply sum_congr rfl
      intro i hi
      exact choose_alternates_mod (by omega) hz i (by have := mem_range.mp hi; omega)
    rw [ha]
    exact geometric_sign hp₂ _
  have hp2 : (2:ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)
    exact (not_le_of_gt hp₂) (Nat.le_of_dvd (by decide) hd)
  have hpR : (R:ZMod p) = 0 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mpr
    rw [hR]
    exact dvd_pow_self _ (by omega)
  have hpw : (2:ZMod p)^R = 2 := by
    simpa only [hR] using (ZMod.pow_card_pow (n:=e) (2:ZMod p))
  have hpw' : (2:ZMod p)^(R-1) = 1 := by
    apply mul_right_cancel₀ hp2
    rw [← pow_succ, show R-1+1=R by omega, hpw, one_mul]
  have hbulk : (upperPrefix (R-2) : ZMod p) = 0 := by
    unfold upperPrefix
    push_cast
    rw [Nat.cast_sub (by omega : 2 ≤ R), hpR, show R-2+1=R-1 by omega, hpw']
    ring
  have htarget : (((2:ℤ)^R-2 : ℤ) : ZMod p) = 0 := by
    push_cast
    rw [hpw, sub_self]
  have hfull : profileTotal κ (R-2) = upperPrefix (R-2) := by
    unfold profileTotal
    rw [← full_sum (by omega)]
    apply sum_congr rfl
    intro r hr
    obtain ⟨ha,hb⟩ := mem_Icc.mp hr
    rw [hF r ha hb]
  have hsum : profileTotal κ R = upperPrefix (R-2) +
      rowPrefix (R-1) (κ (R-1)) + rowPrefix R (κ R) := by
    have hfirst := sum_rows_succ (fun j => rowPrefix j (κ j)) (r:=R-2) (by omega)
    have hsecond := sum_rows_succ (fun j => rowPrefix j (κ j)) (r:=R-1) (by omega)
    rw [show R-2+1=R-1 by omega] at hfirst
    rw [show R-1+1=R by omega] at hsecond
    unfold profileTotal at hfull ⊢
    linarith only [hfirst,hsecond,hfull]
  intro hbad
  have hbal := (aggregate_balance_iff (by omega) κ).mp hbad
  rw [hsum] at hbal
  have hmod := congrArg (fun z : ℤ => (z : ZMod p)) hbal
  simp only [Int.cast_add, hbulk, hr, zero_add, htarget] at hmod
  rcases hs with hs | hs
  · rw [hs, zero_add] at hmod
    exact one_ne_zero hmod
  · rw [hs] at hmod
    apply hp2
    linear_combination hmod

#print axioms prime_power_last_two

end PascalOddPrimePower
