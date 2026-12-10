import Mathlib
namespace MO485143
set_option maxRecDepth 12000 in
private theorem finite_divisor_candidates : ∀ k : Fin 32, ∀ l : Fin 91,
    let r := ((k.val*91+l.val : ℕ) : ℤ) - 1432
    1444 % (r-12) = 0 → 4900 % (r+12) = 0 →
      r = -26 ∨ r = -7 ∨ r = 8 ∨ r = 13 ∨ r = 16 ∨ r = 88 := by
  decide +kernel

/-- Every integral root must meet two constant divisor conditions. -/
theorem integral_cubic_candidates (A r : ℤ)
    (root : r^3 + A*r^2 - 4*(36*A+793) = 0) :
    r = -26 ∨ r = -7 ∨ r = 8 ∨ r = 13 ∨ r = 16 ∨ r = 88 := by
  have d1 : r-12 ∣ 1444 :=
    ⟨(r+12)*(A+r)+144, by nlinarith [root]⟩
  have d2 : r+12 ∣ 4900 :=
    ⟨(r-12)*(A+r)+144, by nlinarith [root]⟩
  have upper := Int.le_of_dvd (by decide : (0:ℤ)<1444) d1
  have dn : -(r-12) ∣ 1444 := by
    obtain ⟨q,hq⟩ := d1
    exact ⟨-q, by rw [hq]; ring⟩
  have lower := Int.le_of_dvd (by decide : (0:ℤ)<1444) dn
  let k : Fin 32 := ⟨(r+1432).toNat/91, by omega⟩
  let l : Fin 91 := ⟨(r+1432).toNat%91, Nat.mod_lt _ (by decide)⟩
  have same : ((k.val*91+l.val : ℕ) : ℤ) - 1432 = r := by dsimp [k,l]; omega
  have candidates := finite_divisor_candidates k l
  dsimp only at candidates
  rw [same] at candidates
  exact candidates (Int.emod_eq_zero_of_dvd d1) (Int.emod_eq_zero_of_dvd d2)

/-- A monic cubic ruling out rational two-torsion on the cyclic curve. -/
theorem no_integral_cubic_root (n r : ℤ) :
    r^3 + (35*n+18)*r^2 - 4*(1260*n+1441) ≠ 0 := by
  intro bad
  have can := integral_cubic_candidates (35*n+18) r (by nlinarith only [bad])
  rcases can with e | e | e | e | e | e <;> subst r <;> norm_num at bad <;> omega

/-- The original Weierstrass equation, with its linear term in n in a₆,
specializes under the displayed change to the Tate form. -/
theorem tate_change (n x y : ℚ) :
  let X := 420*n+144+4*x
  let Y := -8*y-48*x
  Y^2+(-70*n-12)*Y*X+(29400*n^2+5040*n-9800)*Y -
    (X^3+(-144-420*n)*X^2+(117600-176400*n^2)*X
      -16934400+25401600*n^2-49392000*n+74088000*n^3) =
    64*(y^2+(35*n+18)*x*y+(1260*n+1441)*y-x^3) := by
  dsimp; ring

open Polynomial in
theorem no_rational_cubic_root (n : ℤ) (r : ℚ) :
    r^3 + (35*(n:ℚ)+18)*r^2 - 4*(1260*n+1441) ≠ 0 := by
  intro bad
  let F : ℤ[X] := X^3 + C (35*n+18) * X^2 - C (4*(1260*n+1441))
  have hmon : F.Monic := by
    dsimp [F]
    have deglt : (C (35*n+18)*X^2).degree < ((X:ℤ[X])^3).degree := by
      rw [Polynomial.degree_X_pow]; compute_degree; decide
    apply Polynomial.Monic.sub_of_left (p:=X^3 + C (35*n+18)*X^2)
    · exact Polynomial.Monic.add_of_left (Polynomial.monic_X_pow _) deglt
    · rw [Polynomial.degree_add_eq_left_of_degree_lt deglt, Polynomial.degree_X_pow]
      compute_degree; decide
  have hroot : aeval r F = 0 := by
    dsimp only [F]
    rw [map_sub, map_add, map_pow, aeval_X, map_mul, map_pow, aeval_X, aeval_C, aeval_C]
    push_cast
    exact bad
  obtain ⟨k,eqr,_⟩ := exists_integer_of_is_root_of_monic hmon hroot
  have eqr' : r = (k:ℚ) := eqr
  rw [eqr'] at bad
  exact no_integral_cubic_root n k (by exact_mod_cast bad)

/-- Excludes every rational affine point fixed by elliptic negation on
the Tate model.  The point at infinity is the identity. -/
theorem tate_no_rational_two_torsion (n : ℤ) (x y : ℚ)
    (curve : y^2+(35*(n:ℚ)+18)*x*y+(1260*n+1441)*y=x^3) :
    2*y+(35*(n:ℚ)+18)*x+(1260*n+1441) ≠ 0 := by
  intro neg_fixed
  let A : ℚ := 35*n+18
  let C : ℚ := 1260*n+1441
  change y^2+A*x*y+C*y=x^3 at curve
  change 2*y+A*x+C=0 at neg_fixed
  have sq : (A*x+C)^2 = -4*x^3 := by
    have e : A*x+C = -2*y := by linarith
    rw [e]; nlinarith [curve,congrArg (fun z : ℚ => z*y) e]
  have xne : x ≠ 0 := by
    rintro rfl
    have cc : C=0 := by simpa using sq
    change (1260:ℚ)*(n:ℚ)+1441=0 at cc
    have : 1260*n+1441=0 := by exact_mod_cast cc
    omega
  let r : ℚ := -(A*x+C)/x
  have h2 : r^2 = -4*x := by
    dsimp [r]; field_simp; nlinarith only [sq]
  have h3 : r^3=4*(A*x+C) := by
    rw [pow_succ,h2]
    dsimp [r]; field_simp
  apply no_rational_cubic_root n r
  change r^3 + A*r^2-4*C=0
  rw [h2,h3]; ring


/-- There is no rational affine point equal to its inverse on the exact
Weierstrass model printed in the original MathOverflow question. -/
theorem original_no_rational_two_torsion (n : ℤ) (X Y : ℚ)
    (curve : Y^2+(-70*(n:ℚ)-12)*Y*X+(29400*n^2+5040*n-9800)*Y =
       X^3+(-144-420*n)*X^2+(117600-176400*n^2)*X
         -16934400+25401600*n^2-49392000*n+74088000*n^3) :
    2*Y+(-70*(n:ℚ)-12)*X+(29400*n^2+5040*n-9800) ≠ 0 := by
  let x := (X-420*(n:ℚ)-144)/4
  let y := -(Y+48*x)/8
  have hx : 420*(n:ℚ)+144+4*x = X := by dsimp [x]; ring
  have hy : -8*y-48*x = Y := by dsimp [y]; ring
  have ht := tate_change (n:ℚ) x y
  dsimp only at ht
  rw [hx,hy,curve] at ht
  have tc : y^2+(35*(n:ℚ)+18)*x*y+(1260*n+1441)*y=x^3 := by linarith only [ht]
  intro fixed
  apply tate_no_rational_two_torsion n x y tc
  dsimp [x,y]
  linear_combination -1/8*fixed

theorem no_rational_tate_cubic (n : ℤ) (r : ℚ) :
    let A : ℚ := 35*(n:ℚ)+18
    r^3+A*r^2-4*(36*A+793) ≠ 0 := by
  dsimp
  rw [show 36*(35*(n:ℚ)+18)+793 = 1260*n+1441 by ring]
  exact no_rational_cubic_root n r

end MO485143
#print axioms MO485143.no_integral_cubic_root
#print axioms MO485143.tate_change

#print axioms MO485143.tate_no_rational_two_torsion

#print axioms MO485143.original_no_rational_two_torsion

#print axioms MO485143.integral_cubic_candidates
#print axioms MO485143.no_rational_tate_cubic

