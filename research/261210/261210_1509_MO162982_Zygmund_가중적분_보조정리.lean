import Mathlib

open MeasureTheory Set

namespace Zygmund162982

theorem slope_increments {u v w h e : ℝ} (hh : 0 < h)
    (hs : |w + u - 2 * v| ≤ e * h) :
    |(v - u) / h - (w - u) / (2 * h)| ≤ e / 2 ∧
    |(w - v) / h - (w - u) / (2 * h)| ≤ e / 2 := by
  have hl : (v - u) / h - (w - u) / (2 * h) = -(w + u - 2 * v) / (2 * h) := by
    field_simp
    ring
  have hr : (w - v) / h - (w - u) / (2 * h) = (w + u - 2 * v) / (2 * h) := by
    field_simp
    ring
  rw [hl, hr, abs_div, abs_div, abs_neg, abs_of_pos (by positivity : 0 < 2 * h)]
  constructor <;> apply (div_le_iff₀ (by positivity : 0 < 2 * h)).2 <;> linarith

theorem energy_majorant {α : ℝ} (ha : 1 / 2 < α) :
    Summable (fun j : ℕ => 1 / |(j : ℝ) + 1| ^ (2 * α)) :=
  (Real.summable_one_div_nat_add_rpow 1 (2 * α)).2 (by linarith)

theorem left_weight {a x : ℝ} {f : ℝ → ℝ} (hf : AbsolutelyContinuousOnInterval f a x) :
    (∫ y in a..x, deriv f y * (y-a)) = f x * (x-a) - ∫ y in a..x, f y := by
  have hw : AbsolutelyContinuousOnInterval (fun y : ℝ => y-a) a x :=
    (show ContDiff ℝ 1 (fun y : ℝ => y-a) by fun_prop).contDiffOn.absolutelyContinuousOnInterval
  have hd (y : ℝ) : deriv (fun z : ℝ => z-a) y = 1 := by simp
  simpa [hd, mul_comm] using hw.integral_mul_deriv_eq_deriv_mul hf

theorem right_weight {x c : ℝ} {f : ℝ → ℝ} (hf : AbsolutelyContinuousOnInterval f x c) :
    (∫ y in x..c, deriv f y * (c-y)) = -(f x * (c-x)) + ∫ y in x..c, f y := by
  have hw : AbsolutelyContinuousOnInterval (fun y : ℝ => c-y) x c :=
    (show ContDiff ℝ 1 (fun y : ℝ => c-y) by fun_prop).contDiffOn.absolutelyContinuousOnInterval
  have hd (y : ℝ) : deriv (fun z : ℝ => c-z) y = -1 := by simp
  simpa [hd, mul_comm] using hw.integral_mul_deriv_eq_deriv_mul hf

theorem weighted_numerator_le {F I N h : ℝ} (hh : 0 < h)
    (hF : |F| ≤ N) (hI : |I| ≤ N * h) :
    |F * h - I| / h ^ 2 ≤ 2 * N / h := by
  apply (div_le_iff₀ (sq_pos_of_pos hh)).2
  calc
    |F * h - I| ≤ |F * h| + |I| := abs_sub _ _
    _ ≤ N * h + N * h := by
      rw [abs_mul, abs_of_pos hh]
      exact add_le_add (mul_le_mul_of_nonneg_right hF hh.le) hI
    _ = 2 * N / h * h ^ 2 := by field_simp; ring

theorem left_average_bound {f : ℝ → ℝ} {a x N : ℝ} (hax : a < x)
    (hf : AbsolutelyContinuousOnInterval f a x)
    (hb : ∀ y ∈ Icc a x, |f y| ≤ N) :
    |(∫ y in a..x, deriv f y * (y-a)) / (x-a)^2| ≤ 2*N/(x-a) := by
  have hint : |∫ y in a..x, f y| ≤ N * (x-a) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := a) (b := x) (f := f) (C := N) (fun y hy => by
        rw [uIoc_of_le hax.le] at hy
        simpa only [Real.norm_eq_abs] using hb y ⟨hy.1.le, hy.2⟩)
    simpa only [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hax)] using h
  rw [left_weight hf, abs_div, abs_of_nonneg (sq_nonneg (x-a))]
  exact weighted_numerator_le (sub_pos.mpr hax) (hb x ⟨hax.le, le_rfl⟩) hint

theorem right_average_bound {f : ℝ → ℝ} {x c N : ℝ} (hxc : x < c)
    (hf : AbsolutelyContinuousOnInterval f x c)
    (hb : ∀ y ∈ Icc x c, |f y| ≤ N) :
    |(∫ y in x..c, deriv f y * (c-y)) / (c-x)^2| ≤ 2*N/(c-x) := by
  have hint : |∫ y in x..c, f y| ≤ N * (c-x) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := x) (b := c) (f := f) (C := N) (fun y hy => by
        rw [uIoc_of_le hxc.le] at hy
        simpa only [Real.norm_eq_abs] using hb y ⟨hy.1.le, hy.2⟩)
    simpa only [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hxc)] using h
  rw [right_weight hf, abs_div, abs_of_nonneg (sq_nonneg (c-x)),
    neg_add_eq_sub, abs_sub_comm]
  exact weighted_numerator_le (sub_pos.mpr hxc) (hb x ⟨le_rfl, hxc.le⟩) hint

theorem geometric_tent_sum {d : ℕ → ℝ} {v U q : ℝ}
    (hq : 0 ≤ q) (hq' : q < 1) (hv : HasSum d v)
    (hd : ∀ j, |d j| ≤ U * q ^ j) :
    |v| ≤ U * (1-q)⁻¹ := by
  have major := (hasSum_geometric_of_lt_one hq hq').mul_left U
  apply abs_le.mpr
  constructor
  · have lo := hasSum_le (fun i => (neg_le_abs (d i)).trans (hd i)) hv.neg major
    linarith
  · exact hasSum_le (fun i => (le_abs_self (d i)).trans (hd i)) hv major

theorem min_le_sqrt_product {h t : ℝ} (hh : 0 ≤ h) (ht : 0 ≤ t) :
    min t h ≤ Real.sqrt (t*h) := by
  apply (Real.le_sqrt (by positivity) (mul_nonneg ht hh)).2
  rcases le_total t h with p | p
  · rw [min_eq_left p, sq]
    gcongr
  · rw [min_eq_right p, sq]
    gcongr

theorem tent_weight_integral {h L : ℝ} (hh : 0 < h) (hhL : h ≤ L) :
    (∫ t in 0..L, min t h / t) = h * (1 + Real.log (L/h)) := by
  have e₁ : EqOn (fun t => min t h / t) (fun _ => 1) (uIoo 0 h) := by
    rw [uIoo_of_le hh.le]
    intro t ht
    simp [min_eq_left ht.2.le, ht.1.ne']
  have e₂ : EqOn (fun t => min t h / t) (fun t => h * t⁻¹) (uIoo h L) := by
    rw [uIoo_of_le hhL]
    intro t ht
    simp [min_eq_right ht.1.le, div_eq_mul_inv]
  have hs : IntervalIntegrable (fun t => min t h / t) volume 0 h :=
    (intervalIntegrable_congr_uIoo e₁).2 intervalIntegrable_const
  have hc : ContinuousOn (fun t : ℝ => h * t⁻¹) (uIcc h L) := by
    rw [uIcc_of_le hhL]
    exact continuousOn_const.mul (continuousOn_id.inv₀ (fun t ht => (hh.trans_le ht.1).ne'))
  have hl : IntervalIntegrable (fun t => min t h / t) volume h L :=
    (intervalIntegrable_congr_uIoo e₂).2 hc.intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals hs hl,
    intervalIntegral.integral_congr_uIoo e₁, intervalIntegral.integral_congr_uIoo e₂,
    intervalIntegral.integral_const_mul, integral_inv_of_pos hh (hh.trans_le hhL)]
  simp
  ring

def edgeDist (a c x : ℝ) : ℝ := min (x-a) (c-x)

theorem endpoint_reflection {f : ℝ → ℝ} {a c M : ℝ}
    (ha : f a = 0) (hc : f c = 0)
    (hz : ∀ x ∈ Icc a c, ∀ h : ℝ, 0 < h → h ≤ edgeDist a c x →
      |f (x+h) + f (x-h) - 2*f x| ≤ M*h) :
    ∀ x ∈ Icc a c, ∃ y ∈ Icc a c,
      edgeDist a c y ≤ 2 * edgeDist a c x ∧
      2*|f x| ≤ |f y| + M * edgeDist a c x := by
  intro x hx
  obtain ⟨hax, hxc⟩ := hx
  by_cases hk : x-a ≤ c-x
  · have he : edgeDist a c x = x-a := min_eq_left hk
    refine ⟨x+(x-a), ⟨by linarith, by linarith⟩, ?_, ?_⟩
    · rw [he]
      exact (min_le_left _ _).trans (le_of_eq (by ring))
    · rw [he]
      rcases eq_or_lt_of_le hax with heq | hlt
      · subst x
        simp [ha]
      · have h := hz x ⟨hax,hxc⟩ (x-a) (by linarith) (by rw [he])
        rw [show x-(x-a) = a by ring, ha, add_zero] at h
        have htri := abs_sub_le (2*f x) (f (x+(x-a))) 0
        rw [sub_zero, sub_zero, abs_sub_comm (2*f x), abs_mul,
          abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at htri
        linarith
  · have he : edgeDist a c x = c-x := min_eq_right (le_of_not_ge hk)
    refine ⟨x-(c-x), ⟨by linarith, by linarith⟩, ?_, ?_⟩
    · rw [he]
      exact (min_le_right _ _).trans (le_of_eq (by ring))
    · rw [he]
      rcases eq_or_lt_of_le hxc with heq | hlt
      · subst c
        simp [hc]
      · have h := hz x ⟨hax,hxc⟩ (c-x) (by linarith) (by rw [he])
        rw [show x+(c-x) = c by ring, hc, zero_add] at h
        have htri := abs_sub_le (2*f x) (f (x-(c-x))) 0
        rw [sub_zero, sub_zero, abs_sub_comm (2*f x), abs_mul,
          abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at htri
        linarith

theorem chord_sqrt_bound {f : ℝ → ℝ} {a c M : ℝ}
    (hac : a ≤ c) (hM : 0 ≤ M) (hf : ContinuousOn f (Icc a c))
    (ha : f a = 0) (hc : f c = 0)
    (hz : ∀ x ∈ Icc a c, ∀ h : ℝ, 0 < h → h ≤ edgeDist a c x →
      |f (x+h) + f (x-h) - 2*f x| ≤ M*h) :
    ∀ t ∈ Icc a c, |f t| ≤ 2*M*Real.sqrt ((c-a)*edgeDist a c t) := by
  let w (x : ℝ) := Real.sqrt ((c-a)*edgeDist a c x)
  let F (x : ℝ) := |f x| - 2*M*w x
  have hw : Continuous w := by
    dsimp [w, edgeDist]
    fun_prop
  have hF : ContinuousOn F (Icc a c) := hf.abs.sub (continuousOn_const.mul hw.continuousOn)
  obtain ⟨x,hx,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hac) hF
  obtain ⟨y,hy,hdy,hval⟩ := endpoint_reflection ha hc hz x hx
  have hD : 0 ≤ edgeDist a c x := le_min (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)
  have hDupper : edgeDist a c x ≤ c-a :=
    (min_le_left _ _).trans (sub_le_sub_right hx.2 a)
  have hDcomp : edgeDist a c x ≤ w x := by
    apply (Real.le_sqrt hD (mul_nonneg (sub_nonneg.mpr hac) hD)).2
    rw [sq]
    exact mul_le_mul_of_nonneg_right hDupper hD
  have hWcomp : w y ≤ 3/2 * w x := by
    have hDy : 0 ≤ edgeDist a c y := le_min (sub_nonneg.mpr hy.1) (sub_nonneg.mpr hy.2)
    have hxw : (w x)^2 = (c-a)*edgeDist a c x := Real.sq_sqrt (mul_nonneg (sub_nonneg.mpr hac) hD)
    have hyw : (w y)^2 = (c-a)*edgeDist a c y := Real.sq_sqrt (mul_nonneg (sub_nonneg.mpr hac) hDy)
    have hs := mul_le_mul_of_nonneg_left hdy (sub_nonneg.mpr hac)
    have hxn : 0 ≤ w x := Real.sqrt_nonneg _
    have hyn : 0 ≤ w y := Real.sqrt_nonneg _
    nlinarith [sq_nonneg (w x), sq_nonneg (w y - 3/2*w x)]
  have hmaxy : F y ≤ F x := hmax hy
  have hmax0 : F x ≤ 0 := by
    dsimp [F] at hmaxy ⊢
    nlinarith [mul_le_mul_of_nonneg_left hDcomp hM,
      mul_le_mul_of_nonneg_left hWcomp hM]
  intro t ht
  have h := (hmax ht).trans hmax0
  exact sub_nonpos.mp h

theorem sqrt_average_scale {M L h : ℝ} (hL : 0 ≤ L) (hh : 0 < h) :
    2 * (2*M*Real.sqrt (L*h)) / h =
      (4*M*Real.sqrt L) * h ^ (-(1/2 : ℝ)) := by
  rw [Real.sqrt_mul hL, Real.rpow_neg hh.le, ← Real.sqrt_eq_rpow]
  have hpos := Real.sqrt_pos.2 hh
  calc
    _ = 2*(2*M*(Real.sqrt L * Real.sqrt h)) / (Real.sqrt h)^2 := by
      rw [Real.sq_sqrt hh.le]
    _ = _ := by field_simp; ring

theorem inv_sqrt_mass {L : ℝ} :
    (∫ x in 0..L, x ^ (-(1/2 : ℝ))) = 2 * Real.sqrt L := by
  rw [integral_rpow (Or.inl (by norm_num : -1 < -(1/2:ℝ)))]
  rw [show -(1/2:ℝ)+1 = 1/2 by norm_num, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  simp
  ring

noncomputable def zygKernel (g : ℝ → ℝ) (a c x : ℝ) :=
  |(∫ y in a..x, deriv g y * (y-a)) / (x-a)^2 -
    (∫ y in x..c, deriv g y * (c-y)) / (c-x)^2|

theorem kernel_majorant {g : ℝ → ℝ} {a c M x : ℝ}
    (hM : 0 ≤ M) (hx : x ∈ Ioo a c) (hg : AbsolutelyContinuousOnInterval g a c)
    (hg0 : ∀ y ∈ Icc a c, |g y| ≤ 2*M*Real.sqrt ((c-a)*edgeDist a c y)) :
    zygKernel g a c x ≤ (4*M*Real.sqrt (c-a)) *
      ((x-a)^(-(1/2 : ℝ)) + (c-x)^(-(1/2 : ℝ))) := by
  obtain ⟨hax,hxc⟩ := hx
  have hac := hax.trans hxc
  have hleft : AbsolutelyContinuousOnInterval g a x :=
    hg.mono (by rw [uIcc_of_le hax.le, uIcc_of_le hac.le]; exact Icc_subset_Icc_right hxc.le)
  have hright : AbsolutelyContinuousOnInterval g x c :=
    hg.mono (by rw [uIcc_of_le hxc.le, uIcc_of_le hac.le]; exact Icc_subset_Icc_left hax.le)
  have lb : ∀ y ∈ Icc a x, |g y| ≤ 2*M*Real.sqrt ((c-a)*(x-a)) := by
    intro y hy
    apply (hg0 y ⟨hy.1, hy.2.trans hxc.le⟩).trans
    gcongr
    exact (min_le_left _ _).trans (sub_le_sub_right hy.2 a)
  have rb : ∀ y ∈ Icc x c, |g y| ≤ 2*M*Real.sqrt ((c-a)*(c-x)) := by
    intro y hy
    apply (hg0 y ⟨hax.le.trans hy.1, hy.2⟩).trans
    gcongr
    exact (min_le_right _ _).trans (sub_le_sub_left hy.1 c)
  have l := left_average_bound hax hleft lb
  have r := right_average_bound hxc hright rb
  rw [sqrt_average_scale (sub_nonneg.mpr hac.le) (sub_pos.mpr hax)] at l
  rw [sqrt_average_scale (sub_nonneg.mpr hac.le) (sub_pos.mpr hxc)] at r
  rw [mul_add]
  exact (abs_sub _ _).trans (add_le_add l r)

theorem endpoint_majorant_integral {a c U : ℝ} (_hac : a < c) :
    (∫ t in a..c, U * ((t-a)^(-(1/2 : ℝ)) + (c-t)^(-(1/2:ℝ)))) =
    4*U*Real.sqrt (c-a) := by
  have hpos : -1 < -(1/2:ℝ) := by norm_num
  have hleft : IntervalIntegrable (fun t : ℝ => (t-a)^(-(1/2 : ℝ))) volume a c := by
    have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := c-a) hpos).comp_sub_right a
    simpa using h
  have hright : IntervalIntegrable (fun t : ℝ => (c-t)^(-(1/2 : ℝ))) volume a c := by
    have h := (intervalIntegral.intervalIntegrable_rpow' (a := c-a) (b := 0) hpos).comp_sub_left c
    simpa using h
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hleft hright]
  rw [intervalIntegral.integral_comp_sub_right (fun t : ℝ => t^(-(1/2:ℝ))),
    intervalIntegral.integral_comp_sub_left (fun t : ℝ => t^(-(1/2:ℝ)))]
  simp only [sub_self, inv_sqrt_mass]
  ring

theorem integral_kernel_bound {g : ℝ → ℝ} {a c M : ℝ}
    (hac : a < c) (hM : 0 ≤ M) (hg : AbsolutelyContinuousOnInterval g a c)
    (hg0 : ∀ y ∈ Icc a c, |g y| ≤ 2*M*Real.sqrt ((c-a)*edgeDist a c y)) :
    (∫ x in a..c, zygKernel g a c x) ≤ 16*M*(c-a) := by
  let U := 4*M*Real.sqrt (c-a)
  let major (t : ℝ) := U * ((t-a)^(-(1/2 : ℝ)) + (c-t)^(-(1/2:ℝ)))
  have hpos : -1 < -(1/2:ℝ) := by norm_num
  have hleft : IntervalIntegrable (fun t : ℝ => (t-a)^(-(1/2 : ℝ))) volume a c := by
    simpa using (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := c-a) hpos).comp_sub_right a
  have hright : IntervalIntegrable (fun t : ℝ => (c-t)^(-(1/2 : ℝ))) volume a c := by
    simpa using (intervalIntegral.intervalIntegrable_rpow' (a := c-a) (b := 0) hpos).comp_sub_left c
  have hmajor : IntervalIntegrable major volume a c := (hleft.add hright).const_mul U
  have hbound (t) (ht : t ∈ Ioo a c) : zygKernel g a c t ≤ major t :=
    kernel_majorant hM ht hg hg0
  have hder := hg.intervalIntegrable_deriv
  have wl := hder.mul_continuousOn (show ContinuousOn (fun t : ℝ => t-a) (uIcc a c) by fun_prop)
  have wr := hder.mul_continuousOn (show ContinuousOn (fun t : ℝ => c-t) (uIcc a c) by fun_prop)
  have lcont := (wl.absolutelyContinuousOnInterval_intervalIntegral (left_mem_uIcc ..)).continuousOn
  have rcont := (wr.absolutelyContinuousOnInterval_intervalIntegral (right_mem_uIcc ..)).continuousOn
  have hsub : Ioo a c ⊆ uIcc a c := by rw [uIcc_of_le hac.le]; exact Ioo_subset_Icc_self
  have rc : ContinuousOn (fun x => ∫ y in x..c, deriv g y * (c-y)) (Ioo a c) := by
    convert (rcont.mono hsub).neg using 1
    funext x
    exact intervalIntegral.integral_symm _ _
  have kcont : ContinuousOn (zygKernel g a c) (Ioo a c) := by
    apply ContinuousOn.abs
    apply ContinuousOn.sub
    · exact (lcont.mono hsub).div (by fun_prop) (fun x hx => pow_ne_zero _ (sub_ne_zero.mpr hx.1.ne'))
    · exact rc.div (by fun_prop) (fun x hx => pow_ne_zero _ (sub_ne_zero.mpr hx.2.ne'))
  have hK : IntervalIntegrable (zygKernel g a c) volume a c := by
    apply hmajor.mono_fun'
    · rw [uIoc_of_le hac.le, ← restrict_Ioo_eq_restrict_Ioc]
      exact kcont.aestronglyMeasurable measurableSet_Ioo
    · rw [uIoc_of_le hac.le, ← restrict_Ioo_eq_restrict_Ioc]
      change ∀ᵐ x ∂volume.restrict (Ioo a c), ‖zygKernel g a c x‖ ≤ major x
      rw [ae_restrict_iff' measurableSet_Ioo]
      exact Filter.Eventually.of_forall (fun x hx => by
        simpa only [Real.norm_eq_abs, zygKernel, abs_abs] using hbound x hx)
  calc
    _ ≤ ∫ x in a..c, major x := intervalIntegral.integral_mono_on_of_le_Ioo hac.le hK hmajor hbound
    _ = 4*U*Real.sqrt (c-a) := endpoint_majorant_integral hac
    _ = _ := by
      dsimp [U]
      rw [show 4*(4*M*Real.sqrt (c-a))*Real.sqrt (c-a) = 16*M*(Real.sqrt (c-a))^2 by ring,
        Real.sq_sqrt (sub_nonneg.mpr hac.le)]

theorem affine_integral (s b u v : ℝ) :
    (∫ t in u..v, s*t+b) = s*((v^2-u^2)/2) + b*(v-u) := by
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) ..)
    intervalIntegrable_const, intervalIntegral.integral_const_mul, integral_id,
    intervalIntegral.integral_const]
  simp [mul_comm]

theorem kernel_sub_affine {f : ℝ → ℝ} {a c x : ℝ}
    (hx : x ∈ Ioo a c) (hf : AbsolutelyContinuousOnInterval f a c) (s b : ℝ) :
    zygKernel (fun t => f t-(s*t+b)) a c x = zygKernel f a c x := by
  obtain ⟨hax,hxc⟩ := hx
  have hac := hax.trans hxc
  have hleft : AbsolutelyContinuousOnInterval f a x :=
    hf.mono (by rw [uIcc_of_le hax.le, uIcc_of_le hac.le]; exact Icc_subset_Icc_right hxc.le)
  have hright : AbsolutelyContinuousOnInterval f x c :=
    hf.mono (by rw [uIcc_of_le hxc.le, uIcc_of_le hac.le]; exact Icc_subset_Icc_left hax.le)
  have haff : ∀ u v : ℝ, AbsolutelyContinuousOnInterval (fun t : ℝ => s*t+b) u v :=
    fun u v => (show ContDiff ℝ 1 (fun t : ℝ => s*t+b) by fun_prop).contDiffOn.absolutelyContinuousOnInterval
  have gl : AbsolutelyContinuousOnInterval (fun t : ℝ => f t-(s*t+b)) a x := hleft.sub (haff a x)
  have gr : AbsolutelyContinuousOnInterval (fun t : ℝ => f t-(s*t+b)) x c := hright.sub (haff x c)
  unfold zygKernel
  rw [left_weight gl, right_weight gr, left_weight hleft, right_weight hright,
    intervalIntegral.integral_sub hleft.continuousOn.intervalIntegrable (haff a x).continuousOn.intervalIntegrable,
    intervalIntegral.integral_sub hright.continuousOn.intervalIntegrable (haff x c).continuousOn.intervalIntegrable,
    affine_integral, affine_integral]
  congr 1
  field_simp [sub_ne_zero.mpr hax.ne', sub_ne_zero.mpr hxc.ne']
  ring

theorem local_zyg_kernel_bound {f : ℝ → ℝ} {a c M : ℝ}
    (hac : a < c) (hM : 0 ≤ M) (hf : AbsolutelyContinuousOnInterval f a c)
    (hz : ∀ x ∈ Icc a c, ∀ h : ℝ, 0 < h → h ≤ edgeDist a c x →
      |f (x+h) + f (x-h) - 2*f x| ≤ M*h) :
    (∫ x in a..c, zygKernel f a c x) ≤ 16*M*(c-a) := by
  let s := (f c-f a)/(c-a)
  let b := f a-s*a
  let g (t : ℝ) := f t - (s*t+b)
  have hg : AbsolutelyContinuousOnInterval g a c :=
    hf.sub ((show ContDiff ℝ 1 (fun t : ℝ => s*t+b) by fun_prop).contDiffOn.absolutelyContinuousOnInterval)
  have ga : g a = 0 := by dsimp [g,b]; ring
  have gc : g c = 0 := by
    dsimp [g,b,s]
    field_simp [sub_ne_zero.mpr hac.ne']
    ring
  have hz' : ∀ x ∈ Icc a c, ∀ h : ℝ, 0 < h → h ≤ edgeDist a c x →
      |g (x+h) + g (x-h) - 2*g x| ≤ M*h := by
    intro x hx h hh hd
    have e : g (x+h) + g (x-h) - 2*g x = f (x+h) + f (x-h) - 2*f x := by dsimp [g]; ring
    rw [e]
    exact hz x hx h hh hd
  have hb := chord_sqrt_bound hac.le hM (by simpa [uIcc_of_le hac.le] using hg.continuousOn) ga gc hz'
  have heq : EqOn (zygKernel g a c) (zygKernel f a c) (uIoo a c) := by
    rw [uIoo_of_le hac.le]
    exact fun x hx => kernel_sub_affine hx hf s b
  rw [← intervalIntegral.integral_congr_uIoo heq]
  exact integral_kernel_bound hac hM hg hb

theorem log_local_bound {f : ℝ → ℝ} {α K a c : ℝ} (ha : 0 ≤ α) (hac : a < c)
    (hL : c-a < 1) (hK : 0 ≤ K)
    (hz : ∀ x δ : ℝ, 0 < |δ| → |δ| < 1 →
      |f (x+δ) + f (x-δ) - 2*f x| ≤ K*|δ| / Real.log (1/|δ|)^α) :
    ∀ x ∈ Icc a c, ∀ h : ℝ, 0 < h → h ≤ edgeDist a c x →
      |f (x+h) + f (x-h) - 2*f x| ≤ (K / Real.log (1/(c-a))^α)*h := by
  intro x hx h hh hedge
  have hle : h ≤ c-a := hedge.trans ((min_le_left _ _).trans (sub_le_sub_right hx.2 a))
  have ht := hz x h (by rwa [abs_of_pos hh]) (by rw [abs_of_pos hh]; exact hle.trans_lt hL)
  rw [abs_of_pos hh] at ht
  have hbase : 0 < Real.log (1/(c-a)) := Real.log_pos ((one_lt_div (sub_pos.mpr hac)).2 hL)
  have hmono : Real.log (1/(c-a)) ≤ Real.log (1/h) :=
    Real.log_le_log (one_div_pos.mpr (sub_pos.mpr hac)) (one_div_le_one_div_of_le hh hle)
  calc
    _ ≤ _ := ht
    _ ≤ K*h / Real.log (1/(c-a))^α := div_le_div_of_nonneg_left (mul_nonneg hK hh.le)
      (Real.rpow_pos_of_pos hbase _) (Real.rpow_le_rpow hbase.le hmono ha)
    _ = _ := by ring

theorem original_from_ac {α : ℝ} (ha : 1/2 < α) {f : ℝ → ℝ}
    (hAC : ∀ a c : ℝ, a < c → c-a < 1 → AbsolutelyContinuousOnInterval f a c)
    (hz : ∃ K : ℝ, ∀ x δ : ℝ, 0 < |δ| → |δ| < 1 →
      |f (x+δ) + f (x-δ) - 2*f x| ≤ K*|δ| / Real.log (1/|δ|)^α) :
    ∃ C : ℝ, ∀ a c : ℝ, a < c → c-a < 1 →
      (∫ x in a..c, zygKernel f a c x) ≤ C*(c-a) / Real.log (1/(c-a))^α := by
  obtain ⟨K,hK⟩ := hz
  have hk : 0 ≤ K := by
    have h := hK 0 (1/2) (by norm_num) (by norm_num)
    by_contra! hn
    have neg : K*|(1/2:ℝ)| / Real.log (1/|(1/2:ℝ)|)^α < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hn (by norm_num))
        (Real.rpow_pos_of_pos (Real.log_pos (by norm_num)) _)
    exact (not_lt_of_ge ((abs_nonneg _).trans h)) neg
  refine ⟨16*K, fun a c hac hL => ?_⟩
  have hd := Real.rpow_pos_of_pos (Real.log_pos ((one_lt_div (sub_pos.mpr hac)).2 hL)) α
  have bound := local_zyg_kernel_bound hac (div_nonneg hk hd.le) (hAC a c hac hL)
    (log_local_bound (by linarith) hac hL hk hK)
  calc
    _ ≤ _ := bound
    _ = _ := by ring

end Zygmund162982
