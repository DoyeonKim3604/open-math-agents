import Mathlib

/-!
A320422. The exceptional branch on chart 10, where the step has order
divisible by 27. The chart itself comes from i-qedaudit's pencil-factors.json,
https://github.com/i-qedaudit/open-math-agents/tree/395338e4c0eb0b7244404c78ec5be755eb26c12b/research/YoungOddTorsion
This file checks the new algebraic obstruction. It does not formalize the
geometric reduction, the finite search, or other charts.
-/

namespace YoungChart10
open scoped ComplexConjugate
noncomputable section

def J (y : ℂ) : ℂ :=
  8*y^8 + 56*y^7 - 193*y^6 + 92*y^5 - 76*y^4 + 136*y^3 - 128*y^2 - 48*y - 16

def Jrev (y : ℂ) : ℂ :=
  8 + 56*y - 193*y^2 + 92*y^3 - 76*y^4 + 136*y^5 - 128*y^6 - 48*y^7 - 16*y^8

theorem bezout (y : ℂ) :
    (448463447441168*y^7 + 1287149140773248*y^6 + 3429686186126704*y^5
      - 4201648417395464*y^4 + 2884272214478436*y^3 - 2684704393723936*y^2
      + 5807141010304165*y - 3135464805294931) * J y +
    (224231723720584*y^7 + 1540501465268960*y^6 - 5605083434560921*y^5
      + 3352713988111191*y^4 - 2551629510430464*y^3 + 4015578927450724*y^2
      - 4740253354992312*y - 351179065166992) * Jrev y =
    47358004363382960 := by
  unfold J Jrev
  ring

theorem J_ne_zero_of_norm_one {y : ℂ} (hy : ‖y‖ = 1) : J y ≠ 0 := by
  have hy0 : y ≠ 0 := by
    intro e
    simp [e] at hy
  have hi : conj y = y⁻¹ := by
    apply mul_left_cancel₀ hy0
    rw [Complex.mul_conj, ← Complex.sq_norm, hy, mul_inv_cancel₀ hy0]
    norm_num
  intro h
  have hc : J (conj y) = 0 := by
    simpa [J, map_ofNat] using congrArg (starRingEnd ℂ) h
  have hr : Jrev y = 0 := by
    calc
      Jrev y = y^8 * J (conj y) := by
        rw [hi]
        unfold Jrev J
        field_simp
      _ = 0 := by rw [hc, mul_zero]
  have e := bezout y
  norm_num [h, hr] at e

theorem J_ne_zero_of_pow_eq_one {n : ℕ} {y : ℂ} (hn : n ≠ 0) (hy : y^n = 1) :
    J y ≠ 0 :=
  J_ne_zero_of_norm_one (Complex.norm_eq_one_of_pow_eq_one hy hn)

def resultantFactor (y : ℂ) : ℂ := 8*y^7*(y-1)^12*J y

theorem resultant_zero_iff {y : ℂ} (hy : ‖y‖ = 1) :
    resultantFactor y = 0 ↔ y = 1 := by
  have hy0 : y ≠ 0 := by
    intro e
    simp [e] at hy
  simp [resultantFactor, mul_eq_zero, hy0, J_ne_zero_of_norm_one hy, sub_eq_zero]

theorem resultant_ne_zero {n : ℕ} {y : ℂ} (hn : n ≠ 0) (hy : y^n = 1) (h1 : y ≠ 1) :
    resultantFactor y ≠ 0 :=
  mt (resultant_zero_iff (Complex.norm_eq_one_of_pow_eq_one hy hn)).mp h1

def P₁ (y z : ℂ) : ℂ :=
  4*y^4*z^2 - 4*y^4*z + y^4 - 6*y^3*z^3 + 2*y^3*z^2 - 2*y^2*z^5 + 9*y^2*z^4 - 8*y^2*z^3 + 9*y^2*z^2
    - 2*y^2*z + 2*y*z^4 - 6*y*z^3 + z^6 - 4*z^5 + 4*z^4

def E₁ (y z : ℂ) : ℂ :=
  2*y^4*z - y^4 + 2*y^3*z^2 - 5*y^3*z + 2*y^3 - 5*y^2*z^2 + 2*y^2*z - y*z^3 + 8*y*z^2 - 2*y*z - 2*z^2

private def U (y z : ℂ) : ℂ :=
  -(128*y^16 + 128*y^15*z + 448*y^15 + 384*y^14*z - 5680*y^14 - 64*y^13*z^2 - 5520*y^13*z + 15992*y^13
    - 352*y^12*z^2 + 20672*y^12*z - 20524*y^12 + 2120*y^11*z^2 - 42528*y^11*z + 13012*y^11
    - 3780*y^10*z^2 + 55672*y^10*z - 3579*y^10 + 3508*y^9*z^2 - 53482*y^9*z - 1968*y^9
    - 2781*y^8*z^2 + 47086*y^8*z + 9972*y^8 + 2998*y^7*z^2 - 41274*y^7*z - 18028*y^7 - 2468*y^6*z^2
    + 28172*y^6*z + 17136*y^6 + 880*y^5*z^2 - 10680*y^5*z - 9504*y^5 + 48*y^4*z^2 + 384*y^4*z
    + 3184*y^4 - 144*y^3*z^2 + 1696*y^3*z - 704*y^3 + 80*y^2*z^2 - 1088*y^2*z + 192*y^2 - 32*y*z^2
    + 416*y*z - 64*y - 64*z)

private def V (y z : ℂ) : ℂ :=
  256*y^16*z - 128*y^16 - 384*y^15*z^2 + 1344*y^15*z - 736*y^15 - 128*y^14*z^4 + 512*y^14*z^3
    - 2368*y^14*z^2 - 8384*y^14*z + 4176*y^14 - 704*y^13*z^4 + 2944*y^13*z^3 + 10992*y^13*z^2
    + 19512*y^13*z - 6004*y^13 + 64*y^12*z^5 + 4016*y^12*z^4 - 16128*y^12*z^3 - 15848*y^12*z^2
    - 33668*y^12*z + 796*y^12 + 352*y^11*z^5 - 8792*y^11*z^4 + 26752*y^11*z^3 + 17184*y^11*z^2
    + 48228*y^11*z + 6672*y^11 - 2120*y^10*z^5 + 14444*y^10*z^4 - 24712*y^10*z^3 - 26304*y^10*z^2
    - 53486*y^10*z - 9573*y^10 + 3780*y^9*z^5 - 18772*y^9*z^4 + 22194*y^9*z^3 + 34112*y^9*z^2
    + 47099*y^9*z + 11410*y^9 - 3508*y^8*z^5 + 17985*y^8*z^4 - 23492*y^8*z^3 - 27490*y^8*z^2
    - 38994*y^8*z - 14648*y^8 + 2781*y^7*z^5 - 13956*y^7*z^4 + 16072*y^7*z^3 + 19572*y^7*z^2
    + 29932*y^7*z + 13744*y^7 - 2998*y^6*z^5 + 11380*y^6*z^4 - 4768*y^6*z^3 - 16744*y^6*z^2
    - 16144*y^6*z - 7744*y^6 + 2468*y^5*z^5 - 7904*y^5*z^4 + 448*y^5*z^3 + 9904*y^5*z^2
    + 4592*y^5*z + 2384*y^5 - 880*y^4*z^5 + 2464*y^4*z^4 + 592*y^4*z^3 - 2592*y^4*z^2 + 48*y^4*z
    - 432*y^4 - 48*y^3*z^5 + 464*y^3*z^4 - 1056*y^3*z^3 - 688*y^3*z + 160*y^3 + 144*y^2*z^5
    - 624*y^2*z^4 + 640*y^2*z^3 + 288*y^2*z^2 + 288*y^2*z - 64*y^2 - 80*y*z^5 + 320*y*z^4
    - 256*y*z^3 - 192*y*z^2 + 32*z^5 - 128*z^4 + 128*z^3

set_option maxHeartbeats 4000000 in
private theorem identity (y z : ℂ) :
    U y z * P₁ y z + V y z * E₁ y z = 4*y^5*(y-1)^6*J y := by
  unfold U P₁ V E₁ J
  ring

theorem resultant_of_common_zero {y z : ℂ} (hp : P₁ y z = 0) (he : E₁ y z = 0) :
    resultantFactor y = 0 := by
  have h := identity y z
  rw [hp, he, mul_zero, mul_zero, zero_add] at h
  unfold resultantFactor
  linear_combination -2*y^2*(y-1)^6*h

theorem no_common_zero {y z : ℂ} (hy : ‖y‖ = 1) (h1 : y ≠ 1)
    (hp : P₁ y z = 0) (he : E₁ y z = 0) : False :=
  h1 ((resultant_zero_iff hy).mp (resultant_of_common_zero hp he))

/- The next equations are the two lowest t-coefficients with their
nonzero monomials removed. Coefficients are in multiplicative coordinates. -/

def Q (y z : ℂ) : ℂ := y^2 + z^2 - 2*z
def R (y z : ℂ) : ℂ := y^2 - 2*y^4 + 2*y^2*z - 2*y*z^2 + z^2
def S (y z : ℂ) : ℂ := y^5 - 2*y^4 + 2*y^2*(z^2 + z) - 4*y*z^2 + z^2
def a (x y z : ℂ) : ℂ := x^2*Q y z - (x+1)*z^2*(y-1)
def T (x y z : ℂ) : ℂ := x^3*R y z + x*(x+1)*S y z + 2*y*(y-1)*z^2
private def f (y z : ℂ) : ℂ := z^2+y^2-2*y^2*z
private def b (x y z : ℂ) : ℂ := f y z + x*(x+1)*y*(y-1)

private theorem nz {u : ℂ} (hu : ‖u‖ = 1) : u ≠ 0 := by
  intro e
  simp [e] at hu

private theorem conj_inv {u : ℂ} (hu : ‖u‖ = 1) : conj u = u⁻¹ := by
  apply mul_left_cancel₀ (nz hu)
  rw [Complex.mul_conj, ← Complex.sq_norm, hu, mul_inv_cancel₀ (nz hu)]
  norm_num

private theorem conjugate_equation {x y z : ℂ}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) (ha : a x y z = 0) :
    b x y z = 0 := by
  have h : a (conj x) (conj y) (conj z) = 0 := by
    simpa [a, Q, map_ofNat] using congrArg (starRingEnd ℂ) ha
  have hx0 := nz hx
  have hy0 := nz hy
  have hz0 := nz hz
  calc
    b x y z = x^2*y^2*z^2*a (conj x) (conj y) (conj z) := by
      rw [conj_inv hx, conj_inv hy, conj_inv hz]
      unfold b f a Q
      field_simp
      <;> ring
    _ = 0 := by rw [h, mul_zero]

private theorem quadratic_elimination {x A B C D E F : ℂ}
    (h₁ : A*x^2+B*x+C = 0) (h₂ : D*x^2+E*x+F = 0) :
    (A*F-C*D)^2 - (A*E-B*D)*(B*F-C*E) = 0 := by
  have h₃ : A*F-C*D = -(A*E-B*D)*x := by linear_combination A*h₂ - D*h₁
  have h₄ : B*F-C*E = (A*E-B*D)*x^2 := by linear_combination B*h₂ - E*h₁
  rw [h₃,h₄]
  ring

private theorem first_polynomial {x y z : ℂ} (h2 : y^2 ≠ z)
    (ha : a x y z = 0) (hb : b x y z = 0) : P₁ y z = 0 := by
  have h := quadratic_elimination (x:=x) (A:=Q y z) (B:=-(z^2*(y-1)))
    (C:=-(z^2*(y-1))) (D:=y*(y-1)) (E:=y*(y-1)) (F:=f y z)
    (by unfold a at ha; linear_combination ha)
    (by unfold b at hb; linear_combination hb)
  have he : (y^2-z)^2 * P₁ y z = 0 := by
    unfold Q f at h
    unfold P₁
    linear_combination h
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr h2))

private theorem second_polynomial {x y z : ℂ} (h1 : y ≠ z) (h2 : y^2 ≠ z)
    (ha : a x y z = 0) (hb : b x y z = 0) (ht : T x y z = 0) : E₁ y z = 0 := by
  have he : (y-z)*(y^2-z)^2 * E₁ y z = 0 := by
    have eq : (y-z)*(y^2-z)^2 * E₁ y z =
        y*(y-1)*Q y z*T x y z - b x y z*((y-1)*z^2*R y z + Q y z*S y z)
        - x*y*(y-1)*R y z*a x y z := by
      unfold E₁ b f a T Q R S
      ring
    rw [eq, ht, hb, ha]
    ring
  exact (mul_eq_zero.mp he).resolve_left
    (mul_ne_zero (sub_ne_zero.mpr h1) (pow_ne_zero _ (sub_ne_zero.mpr h2)))

/-- The constant and linear t-coefficients cannot both be zero for allowed
parameters. The initial vertex is 1, the third vertex t, the third edge
has ends z and z*t/y². -/
theorem incompatible_coefficients {x y z : ℂ}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (h0 : y ≠ 1) (h1 : y ≠ z) (h2 : y^2 ≠ z)
    (ha₀ : x*y^3*a x y z = 0) (ht₁ : y*T x y z = 0) : False := by
  have ha := (mul_eq_zero.mp ha₀).resolve_left (mul_ne_zero (nz hx) (pow_ne_zero 3 (nz hy)))
  have ht := (mul_eq_zero.mp ht₁).resolve_left (nz hy)
  have hb := conjugate_equation hx hy hz ha
  exact no_common_zero hy h0 (first_polynomial h2 ha hb) (second_polynomial h1 h2 ha hb ht)

end
end YoungChart10

#print axioms YoungChart10.J_ne_zero_of_pow_eq_one
#print axioms YoungChart10.resultant_ne_zero
#print axioms YoungChart10.no_common_zero
#print axioms YoungChart10.incompatible_coefficients
