import Mathlib

/-!
OEIS A067151, https://oeis.org/A067151.
A conditional obstruction for the quadrilateral statistic. The local law
for regular polygons and the analytic certificate inputs are not assumed
to be proved by this file.
-/
open MeasureTheory Filter
open scoped Topology

namespace ChordFaces

/-- Rotation averaging for a cell supported on k lines. The functions w i
are the angular densities at the k normals. The intensity cost c is the
measure of lines meeting the interior. -/
theorem rotation_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {k : ℕ}
    (w : Fin k → Ω → ℝ) (c : Ω → ℝ) (L M : ℝ)
    (pos : ∀ i x, 0 < w i x)
    (hlog : ∀ i, Integrable (fun x => Real.log (w i x)) μ)
    (avg : ∀ i, ∫ x, Real.log (w i x) ∂μ = L)
    (hc : Integrable c μ) (ac : ∫ x, c x ∂μ = M)
    (hw : Integrable (fun x => (∏ i, w i x) * Real.exp (-c x)) μ) :
    (Real.exp L)^k * Real.exp (-M) ≤ ∫ x, (∏ i, w i x) * Real.exp (-c x) ∂μ := by
  let f (x : Ω) := (∑ i, Real.log (w i x)) - c x
  have hs : Integrable (fun x => ∑ i, Real.log (w i x)) μ :=
    integrable_finsetSum Finset.univ (f := fun i x => Real.log (w i x)) (fun i _ => hlog i)
  have ha : (∫ x, f x ∂μ) = (k:ℝ)*L - M := by
    unfold f
    rw [integral_sub hs hc, integral_finsetSum _ (f := fun i x => Real.log (w i x))
      (fun i _ => hlog i), ac]
    simp [avg]
  have hid (x : Ω) : Real.exp (f x) = (∏ i, w i x) * Real.exp (-c x) := by
    unfold f
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_sum]
    simp only [Real.exp_log (pos _ _)]
  have hi : Integrable (Real.exp ∘ f) μ := by
    simpa only [Function.comp_def, hid] using hw
  have bound := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn
    isClosed_univ (f := f) (Filter.Eventually.of_forall (fun x => Set.mem_univ _))
      (hs.sub hc) hi
  rw [ha, sub_eq_add_neg, Real.exp_add, Real.exp_nat_mul] at bound
  simpa only [hid] using bound

/-- It is enough to have a lower bound on a subsequence. This lemma
allows an additive error 7/10^6 at the level of the count over n^4.
The hypotheses on p and I come from the separate rational certificate. -/
theorem separated {p I : ℝ} (hp : 381466 / 1000000 ≤ p)
    (hi : 808916 / 1000000 ≤ I) :
    (1:ℝ) / 64 + 7/1000000 < p*I/(2*Real.pi^2) := by
  apply (lt_div_iff₀ (by positivity : 0 < 2*Real.pi^2)).mpr
  have hm := mul_le_mul hp hi (by norm_num) (by linarith)
  have hpi := pow_lt_pow_left₀ Real.pi_lt_d6 Real.pi_pos.le (by decide : (2:ℕ) ≠ 0)
  linarith only [hm,hpi]

theorem obstruction {p I : ℝ} (C : ℕ → ℝ)
    (hp : 381466 / 1000000 ≤ p) (hi : 808916 / 1000000 ≤ I)
    (localLower : ∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop,
      p*I/(2*Real.pi^2) - 7/1000000 - ε ≤ C n) :
    ¬ Tendsto C atTop (𝓝 (1/64 : ℝ)) := by
  intro ht
  let δ := (p*I/(2*Real.pi^2) - 7/1000000 - 1/64)/2
  have hd : 0 < δ := by unfold δ; linarith only [separated hp hi]
  have hlim := (tendsto_order.mp ht).2 (1/64 + δ) (by linarith)
  obtain ⟨n, hn, hlt⟩ := ((localLower δ hd).and_eventually hlim).exists
  unfold δ at hn hlt
  linarith

end ChordFaces
#print axioms ChordFaces.rotation_bound
#print axioms ChordFaces.obstruction
