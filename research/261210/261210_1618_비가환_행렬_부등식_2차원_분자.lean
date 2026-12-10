import Mathlib

set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

namespace TraceResolventTwo

def coefficients (a b c h u : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  let g := 1 + h
  let m := (a+b+c)*(1+u)
  let p := a*(1+u)+b
  let r := a*(1+u)+b*u
  let i := c*(1+u)+b*u
  let j := c*(1+u)+b
  let x := g^2*p
  let z := r
  let y := g^2*i
  let q := j
  let l := x+z
  let k := y+q
  let v := g^2*b^2*u
  let d := g^2*a*(a+b)*(1+u)^2
  let e := g^2*c*(c+b)*(1+u)^2
  let o := x*y+z*q-2*v
  let f := x*i+z*j-2*g*b^2*u
  let w := (x^2+v)*i+(z^2+v)*j-2*(x+z)*g*b^2*u
  (m*o-w, m*(l*o+e*l)-k*w-d*f, m*(d*o+e*l^2)-e*w-d*k*f, d*e*(m*l-f))

theorem leading_nonneg (a b c h u : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hh : 0 ≤ h) (hu : 0 ≤ u) :
    0 ≤ (coefficients a b c h u).1 := by
  unfold coefficients
  dsimp only
  ring_nf
  positivity

theorem quadratic_nonneg (a b c h u : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hh : 0 ≤ h) (hu : 0 ≤ u) :
    0 ≤ (coefficients a b c h u).2.1 := by
  unfold coefficients
  dsimp only
  ring_nf
  positivity

theorem linear_nonneg (a b c h u : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hh : 0 ≤ h) (hu : 0 ≤ u) :
    0 ≤ (coefficients a b c h u).2.2.1 := by
  unfold coefficients
  dsimp only
  ring_nf
  positivity

theorem constant_nonneg (a b c h u : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hh : 0 ≤ h) (hu : 0 ≤ u) :
    0 ≤ (coefficients a b c h u).2.2.2 := by
  unfold coefficients
  dsimp only
  ring_nf
  positivity

theorem numerator_nonneg (a b c h u t : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hh : 0 ≤ h) (hu : 0 ≤ u)
    (ht : 0 ≤ t) :
    let p := coefficients a b c h u
    0 ≤ p.1*t^3 + p.2.1*t^2 + p.2.2.1*t + p.2.2.2 := by
  have h₃ := leading_nonneg a b c h u ha hb hc hh hu
  have h₂ := quadratic_nonneg a b c h u ha hb hc hh hu
  have h₁ := linear_nonneg a b c h u ha hb hc hh hu
  have h₀ := constant_nonneg a b c h u ha hb hc hh hu
  exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg h₃ (pow_nonneg ht 3))
    (mul_nonneg h₂ (pow_nonneg ht 2))) (mul_nonneg h₁ ht)) h₀

/-- Entries are in row-major order. -/
structure TwoByTwo where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

namespace TwoByTwo

def times (x y : TwoByTwo) : TwoByTwo :=
  ⟨x.a*y.a+x.b*y.c, x.a*y.b+x.b*y.d, x.c*y.a+x.d*y.c, x.c*y.b+x.d*y.d⟩

def det (x : TwoByTwo) : ℝ := x.a*x.d-x.b*x.c
def trace (x : TwoByTwo) : ℝ := x.a+x.d
def adj (x : TwoByTwo) : TwoByTwo := ⟨x.d, -x.b, -x.c, x.a⟩
def shift (x : TwoByTwo) (t : ℝ) : TwoByTwo := ⟨x.a+t, x.b, x.c, x.d+t⟩

end TwoByTwo

/-- The direct adjugate numerator for the parametrized matrices in the note. -/
def matrixNumerator (a b c h v t : ℝ) : ℝ :=
  let q := 1+v^2
  let m := (a+b+c)*q
  let A : TwoByTwo := ⟨a*q+b, b*v, b*v, a*q+b*v^2⟩
  let B : TwoByTwo := ⟨c*q+b*v^2, -(b*v), -(b*v), c*q+b⟩
  let C : TwoByTwo := ⟨1+h,0,0,1⟩
  let X := (C.times A).times C
  let Y := (C.times B).times C
  let Xt := X.shift t
  let Yt := Y.shift t
  m*Xt.det*((X.times Y).times Yt.adj).trace -
    Yt.det*((((X.times X).times Xt.adj).times B).trace)

theorem matrix_numerator_nonnegative (a b c h v t : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hh : 0 ≤ h) (ht : 0 ≤ t) :
    0 ≤ matrixNumerator a b c h v t := by
  have hn := numerator_nonneg a b c h (v^2) t ha hb hc hh (sq_nonneg v) ht
  convert hn using 1
  unfold matrixNumerator coefficients
  dsimp [TwoByTwo.times, TwoByTwo.det, TwoByTwo.trace, TwoByTwo.shift, TwoByTwo.adj]
  ring

#print axioms matrix_numerator_nonnegative

end TraceResolventTwo

