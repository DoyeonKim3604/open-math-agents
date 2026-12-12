import Mathlib

/-!
Algebraic checks for the incidence formula on OEIS A358746, A358782 and A358783.
These are auxiliary lemmas. The torsion and planar counting arguments are separate.
-/

namespace DiameterIncidence

section Field
variable {K : Type*} [Field K]

def Q (a b c z : K) : K := a*z^2 + b*z + c

/-- Common-root equations after translating by the doubled center of the anchor. -/
theorem restrict_circle (U u V v Z W : K)
    (anchor : Z*W = 4-U*u)
    (other : (Z+U-V)*(W+u-v) = 4-V*v) :
    Q (u-v) (2*V*v-U*v-u*V) ((U-V)*(4-U*u)) Z = 0 := by
  unfold Q
  linear_combination Z * other - (Z+U-V) * anchor

/-- Normalizing the restriction gives a common-root test by elimination. -/
theorem resultant_iff (a b c d e f : K) (h : a*e-b*d ≠ 0) :
    (a*f-c*d)^2 = (a*e-b*d)*(b*f-c*e) ↔
    ∃ z, Q a b c z = 0 ∧ Q d e f z = 0 := by
  constructor
  · intro H
    let w := -(a*f-c*d)/(a*e-b*d)
    have hw : w*(a*e-b*d) = -(a*f-c*d) := div_mul_cancel₀ _ h
    have eq (r s t : K) :
        Q r s t w * (a*e-b*d)^2 =
        r*(-(a*f-c*d))^2 + s*(-(a*f-c*d))*(a*e-b*d) + t*(a*e-b*d)^2 := by
      rw [← hw]
      unfold Q
      ring
    refine ⟨w, ?_, ?_⟩
    · apply mul_right_cancel₀ (pow_ne_zero 2 h)
      rw [eq, zero_mul]
      linear_combination a*H
    · apply mul_right_cancel₀ (pow_ne_zero 2 h)
      rw [eq, zero_mul]
      linear_combination d*H
  · rintro ⟨z,h₁,h₂⟩
    unfold Q at h₁ h₂
    have e₁ : a*f-c*d = -(a*e-b*d)*z := by linear_combination a*h₂-d*h₁
    have e₂ : b*f-c*e = (a*e-b*d)*z^2 := by linear_combination b*h₂-e*h₁
    rw [e₁,e₂]
    ring

theorem unique_lift (a b c d e f z : K) (h : a*e-b*d ≠ 0)
    (h₁ : Q a b c z = 0) (h₂ : Q d e f z = 0) :
    z = -(a*f-c*d)/(a*e-b*d) := by
  rw [eq_div_iff h]
  unfold Q at h₁ h₂
  linear_combination a*h₂-d*h₁

/-- Cauchy-Schwarz in the two real coordinates of the restricted equation. -/
theorem discriminant_identity (x y a b t : K) (ht : t = -2*(a*x + b*y)) :
    t^2 - 4*(a^2+b^2)*(x^2+y^2) = -4*(a*y-b*x)^2 := by
  rw [ht]
  ring

end Field

/-- A multiplicity m contributes one vertex and m edge incidences. -/
theorem correction (m : ℚ) :
    m*(m-1)/2 - (m*(m-1)/2-1) = 1 ∧
    2*(m*(m-1)/2) - m*(m-2) = m := by constructor <;> ring

/-- Recover all three counts in the simple odd case from the pair sum. -/
theorem odd_counts (n B V E F : ℚ)
    (hV : V = n*B - n*((n-1)*(n-2)/2 - 1))
    (hE : E = 2*n*B - n*(n-1)*(n-3))
    (hF : F = E-V+1) :
    E = 2*V + n*(n-3) ∧ F = V + n*(n-3) + 1 := by
  rw [hF,hV,hE]
  constructor <;> ring

/-- Sum of the extra perpendicular chord grids for a polygon with 2m sides. -/
theorem grid_counts (m : ℚ) :
    m*(m*(m-1) - (2*m-2)) = m*(m-1)*(m-2) ∧
    m/2*((m^2 - 2*m) + ((m-1)^2-(2*m-4)-1)) = m*(m-1)*(m-2) := by
  constructor <;> ring

end DiameterIncidence
#print axioms DiameterIncidence.restrict_circle
#print axioms DiameterIncidence.resultant_iff
#print axioms DiameterIncidence.unique_lift
#print axioms DiameterIncidence.discriminant_identity
#print axioms DiameterIncidence.odd_counts
#print axioms DiameterIncidence.grid_counts

