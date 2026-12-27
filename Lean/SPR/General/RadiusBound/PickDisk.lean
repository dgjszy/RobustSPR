import SPR.General.RadiusBound.CircleTests

/-!
# Regularizing a normalized Pick function on the closed disk

The Cayley chart sends the punctured boundary strictly into the upper
half-plane after regularization. Two removable divided slopes give
the nonnegative density needed for the test on the real line.
-/
namespace SPR.General.RadiusBound

open Complex Metric Set Filter Real
open scoped Topology

noncomputable section

/-- The real-line Cayley chart, analytically continued to the upper half-plane. -/
def cayleyAt (x : ℝ) (z : ℂ) : ℂ :=
  (z-(x : ℂ)-I)/(z-(x : ℂ)+I)

/-- Inverse lower-half-plane chart for the test kernel. -/
def lowerChart (x : ℝ) (w : ℂ) : ℂ :=
  (x : ℂ)-I*(1+w)/(1-w)

private theorem lowerChart_im (x : ℝ) (w : ℂ) :
    (lowerChart x w).im = -(1-normSq w)/normSq (1-w) := by
  simp only [lowerChart, Complex.sub_im, Complex.ofReal_im, zero_sub, Complex.div_im]
  rw [Complex.normSq_apply]
  congr 1
  simp [Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
  ring

private theorem chart_closedDisk_nonpos (x : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    (lowerChart x w).im ≤ 0 := by
  rw [lowerChart_im, normSq_eq_norm_sq]
  apply div_nonpos_of_nonpos_of_nonneg _ (normSq_nonneg _)
  nlinarith only [norm_nonneg w, mul_nonneg (sub_nonneg.mpr hw) (show 0 ≤ 1+‖w‖ by positivity)]

def liftDenominator (x ε : ℝ) (w : ℂ) : ℂ :=
  ((x : ℂ)-I*(ε : ℂ))*(1-w)-I*(1+w)

/-- The regularized upper-half-plane point, including its value zero at (w=1). -/
def liftPoint (x ε : ℝ) (w : ℂ) : ℂ := (1-w)/liftDenominator x ε w

theorem liftPoint_one (x ε : ℝ) : liftPoint x ε 1 = 0 := by simp [liftPoint]

private theorem liftDenominator_factor (x ε : ℝ) {w : ℂ} (hw : w ≠ 1) :
    liftDenominator x ε w = (1-w)*(lowerChart x w-I*(ε : ℂ)) := by
  unfold liftDenominator lowerChart
  field_simp [sub_ne_zero.mpr hw.symm]
  ring

theorem liftDenominator_ne_zero (x : ℝ) {ε : ℝ} (hε : 0 < ε)
    {w : ℂ} (hw : ‖w‖ ≤ 1) : liftDenominator x ε w ≠ 0 := by
  by_cases h : w=1
  · subst w
    simp [liftDenominator, show (1:ℂ)+1=2 by norm_num, I_ne_zero]
  · rw [liftDenominator_factor x ε h]
    apply mul_ne_zero (sub_ne_zero.mpr (Ne.symm h))
    intro he
    have h' := congrArg Complex.im he
    simp [Complex.mul_im] at h'
    linarith only [chart_closedDisk_nonpos x hw, hε, h']

/-- Away from the normalization point, regularization enters the open upper half-plane. -/
theorem liftPoint_im_pos (x : ℝ) {ε : ℝ} (hε : 0 < ε)
    {w : ℂ} (hw : ‖w‖ ≤ 1) (hw' : w ≠ 1) : 0 < (liftPoint x ε w).im := by
  have hL : (lowerChart x w-I*(ε : ℂ)).im < 0 := by
    simp only [Complex.sub_im, Complex.mul_im, I_re, I_im, ofReal_im, ofReal_re,
      zero_mul, one_mul, zero_add]
    linarith only [chart_closedDisk_nonpos x hw, hε]
  have hLne : lowerChart x w-I*(ε : ℂ) ≠ 0 := by
    intro h
    simpa [h] using hL
  rw [liftPoint, liftDenominator_factor x ε hw',
    show (1-w)/((1-w)*(lowerChart x w-I*(ε : ℂ))) =
      (lowerChart x w-I*(ε : ℂ))⁻¹ by field_simp [sub_ne_zero.mpr hw'.symm,hLne],
    Complex.inv_im]
  exact div_pos (neg_pos.mpr hL) (normSq_pos.mpr hLne)

/-- A normalized Pick function and its real boundary derivative at zero. -/
structure NormalizedPick (H : ℂ → ℂ) (m : ℝ) : Prop where
  analyticUpper : ∀ z, 0 < z.im → AnalyticAt ℂ H z
  im_nonneg : ∀ z, 0 < z.im → 0 ≤ (H z).im
  analyticZero : AnalyticAt ℂ H 0
  zero : H 0 = 0
  derivative : HasDerivAt H (m : ℂ) 0

/-- Pull a Pick function back to the regularized unit disk. -/
def pullbackPick (x ε : ℝ) (H : ℂ → ℂ) (w : ℂ) : ℂ := H (liftPoint x ε w)

private theorem analytic_pullback {H : ℂ → ℂ} {m : ℝ} (hp : NormalizedPick H m)
    (x : ℝ) {ε : ℝ} (hε : 0 < ε) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    AnalyticAt ℂ (pullbackPick x ε H) w := by
  have hden : AnalyticAt ℂ (liftDenominator x ε) w := by unfold liftDenominator; fun_prop
  have hnum : AnalyticAt ℂ (fun z : ℂ ↦ 1-z) w := by fun_prop
  have hpoint := hnum.div hden (liftDenominator_ne_zero x hε hw)
  apply AnalyticAt.comp _ hpoint
  by_cases h : w=1
  · subst w
    change AnalyticAt ℂ H (liftPoint x ε 1)
    rw [liftPoint_one]
    exact hp.analyticZero
  · exact hp.analyticUpper _ (liftPoint_im_pos x hε hw h)

private theorem liftPoint_deriv_one (x ε : ℝ) :
    HasDerivAt (liftPoint x ε) (-I/2) 1 := by
  have hn : HasDerivAt (fun w : ℂ ↦ 1-w) (-1) 1 := by
    simpa using! (hasDerivAt_const (1 : ℂ) (1 : ℂ)).sub (hasDerivAt_id (1 : ℂ))
  have hd : DifferentiableAt ℂ (liftDenominator x ε) 1 := by unfold liftDenominator; fun_prop
  have he : liftDenominator x ε 1 = -2*I := by simp [liftDenominator]; ring
  have hh := hn.div hd.hasDerivAt (by rw [he]; exact mul_ne_zero (by norm_num) I_ne_zero)
  convert! hh using 1
  simp only [he, id_eq, sub_self, zero_mul, sub_zero]
  field_simp [I_ne_zero]
  ring_nf
  rw [Complex.I_sq]
  norm_num

private theorem pick_derivative_one {H : ℂ → ℂ} {m : ℝ} (hp : NormalizedPick H m)
    (x ε : ℝ) : HasDerivAt (pullbackPick x ε H) (-I*(m : ℂ)/2) 1 := by
  have h := (show HasDerivAt H (m : ℂ) (liftPoint x ε 1) by
    rw [liftPoint_one]; exact hp.derivative).comp 1 (liftPoint_deriv_one x ε)
  convert! h using 1
  ring

def linearReference (m : ℝ) (w : ℂ) : ℂ := I*(m : ℂ)*(1-w)/2

/-- The second order boundary correction through the removable point (w=1). -/
def correction (x ε : ℝ) (H : ℂ → ℂ) (m : ℝ) (w : ℂ) : ℂ :=
  -4*w*dslope (dslope (fun z ↦ pullbackPick x ε H z-linearReference m z) 1) 1 w

theorem correction_zero (x ε : ℝ) (H : ℂ → ℂ) (m : ℝ) :
    correction x ε H m 0 = 0 := by simp [correction]

theorem correction_closedDisk {H : ℂ → ℂ} {m : ℝ} (hp : NormalizedPick H m)
    (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    DiffContOnCl ℂ (correction x ε H m) (ball (0 : ℂ) |(1 : ℝ)|) := by
  let F := pullbackPick x ε H
  let V := {w : ℂ | AnalyticAt ℂ F w}
  have hV : IsOpen V := isOpen_analyticAt _ _
  have hcl : closure (ball (0 : ℂ) |(1 : ℝ)|) ⊆ V := by
    rw [closure_ball _ (by norm_num : |(1 : ℝ)| ≠ 0)]
    intro w hw
    exact analytic_pullback hp x hε (by simpa [mem_closedBall, dist_zero_right] using hw)
  have hv : V ∈ 𝓝 (1 : ℂ) := by
    apply hV.mem_nhds
    exact analytic_pullback hp x hε (by simp)
  have hF : DifferentiableOn ℂ F V := fun _ hw ↦ hw.differentiableAt.differentiableWithinAt
  have hRef : Differentiable ℂ (linearReference m) := by unfold linearReference; fun_prop
  have hDS := (Complex.differentiableOn_dslope hv).2 ((Complex.differentiableOn_dslope hv).2
    (hF.sub hRef.differentiableOn))
  have hlin : Differentiable ℂ (fun w : ℂ ↦ -4*w) := by fun_prop
  have hD : DifferentiableOn ℂ (correction x ε H m) V :=
    hlin.differentiableOn.mul hDS
  exact ⟨hD.mono (subset_closure.trans hcl), hD.continuousOn.mono hcl⟩

/-- On the punctured boundary the two divided slopes give a literal quotient. -/
theorem correction_formula {H : ℂ → ℂ} {m : ℝ} (hp : NormalizedPick H m)
    (x ε : ℝ) {w : ℂ} (hw : w ≠ 1) :
    correction x ε H m w =
      -4*w*(pullbackPick x ε H w-linearReference m w)/(1-w)^2 := by
  let g (z : ℂ) := pullbackPick x ε H z-linearReference m z
  have hg : g 1 = 0 := by simp [g, pullbackPick, hp.zero, liftPoint_one, linearReference]
  have hderiv : deriv g 1 = 0 := by
    have h : HasDerivAt (linearReference m) (-I*(m : ℂ)/2) 1 := by
      have hh := ((hasDerivAt_const (1 : ℂ) (1 : ℂ)).sub (hasDerivAt_id (1 : ℂ)))
        |>.const_mul (I*(m : ℂ)) |>.div_const 2
      convert! hh using 1
      ring
    have hh := (pick_derivative_one hp x ε).sub h
    rw [← sub_self (-I*(m : ℂ)/2)]
    exact hh.deriv
  change -4*w*dslope (dslope g 1) 1 w = _
  rw [dslope_of_ne _ hw, slope_def_field, dslope_same, hderiv, sub_zero,
    dslope_of_ne _ hw, slope_def_field, hg, sub_zero]
  change -4*w*((g w/(w-1))/(w-1)) = -4*w*g w/(1-w)^2
  field_simp [sub_ne_zero.mpr hw, sub_ne_zero.mpr hw.symm]
  ring

/-- The corrected weight is nonnegative at each nonexceptional boundary point. -/
theorem correction_density_nonneg {H : ℂ → ℂ} {m : ℝ} (hp : NormalizedPick H m)
    (x : ℝ) {ε : ℝ} (hε : 0 < ε) {w : ℂ}
    (hw : w ∈ sphere (0 : ℂ) |(1 : ℝ)|) (h₁ : w ≠ 1) :
    0 ≤ circleDensity m (correction x ε H m) w := by
  have hW := mem_unitSphere_iff.mp hw
  have hSq : normSq w = 1 := by rw [normSq_eq_norm_sq, hW, one_pow]
  have hmul : w * star w = 1 := by rw [show w * star w = (normSq w : ℂ) from mul_conj w, hSq, ofReal_one]
  have hnorm : normSq (1-w) = 2*(1-w.re) := by
    have h := hSq
    rw [normSq_apply] at h
    simp only [normSq_apply, sub_re, sub_im, one_re, one_im]
    nlinarith only [h]
  have hne : 1-w ≠ 0 := sub_ne_zero.mpr h₁.symm
  have hp' : 0 < normSq (1-w) := normSq_pos.mpr hne
  have hnormC : ((normSq (1-w) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp'.ne'
  have he : (1-w)^2 = -w * (normSq (1-w) : ℂ) := by
    rw [← mul_conj (1-w)]
    change (1-w)^2 = -w * ((1-w)*star (1-w))
    rw [star_sub, star_one]
    linear_combination (w-1)*hmul
  have hF : 0 ≤ (pullbackPick x ε H w).im :=
    hp.im_nonneg _ (liftPoint_im_pos x hε hW.le h₁)
  have hC : correction x ε H m w =
      ((4/normSq (1-w) : ℝ) : ℂ)*(pullbackPick x ε H w-linearReference m w) := by
    rw [correction_formula hp x ε h₁, he]
    push_cast
    field_simp [hnormC, unitSphere_ne_zero hw]
    <;> ring
  have href : (linearReference m w).im = m*(1-w.re)/2 := by
    simp [linearReference, Complex.mul_re, Complex.mul_im]
  rw [circleDensity, hC, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    add_zero, Complex.sub_im, href]
  have he' : m + 4/normSq (1-w)*((pullbackPick x ε H w).im-m*(1-w.re)/2) =
      (4/normSq (1-w))*(pullbackPick x ε H w).im := by
    field_simp [hp'.ne']
    rw [hnorm]
    ring
  rw [he']
  exact mul_nonneg (div_nonneg (by norm_num) hp'.le) hF

/-- The reflected boundary chart is real. -/
theorem lowerChart_im_zero (x : ℝ) {w : ℂ} (hw : w ∈ sphere (0 : ℂ) |(1 : ℝ)|) :
    (lowerChart x w).im = 0 := by
  rw [lowerChart_im, normSq_eq_norm_sq, mem_unitSphere_iff.mp hw]
  simp

/-- The real boundary point corresponds to the reciprocal circle coordinate. -/
theorem cayley_lowerChart (x : ℝ) {w : ℂ}
    (hw : w ∈ sphere (0 : ℂ) |(1 : ℝ)|) (h₁ : w ≠ 1) :
    cayleyAt x ((lowerChart x w).re : ℂ) = w⁻¹ := by
  have hr : ((lowerChart x w).re : ℂ) = lowerChart x w := by
    apply Complex.ext
    · simp
    · simp [lowerChart_im_zero x hw]
  rw [hr]
  have hw0 := unitSphere_ne_zero hw
  have hh : 1-w ≠ 0 := sub_ne_zero.mpr h₁.symm
  have hden : lowerChart x w-(x : ℂ)+I = -2*I*w/(1-w) := by
    unfold lowerChart
    field_simp [hh]
    ring
  have hnum : lowerChart x w-(x : ℂ)-I = -2*I/(1-w) := by
    unfold lowerChart
    field_simp [hh]
    ring
  rw [cayleyAt, hden, hnum]
  field_simp [hh, hw0, I_ne_zero]

/-- The upper half-plane Cayley image lies strictly inside the disk. -/
theorem norm_cayleyAt_lt_one (x : ℝ) {a : ℂ} (ha : 0 < a.im) :
    ‖cayleyAt x a‖ < 1 := by
  have hden : a-(x : ℂ)+I ≠ 0 := by
    intro h
    have he := congrArg Complex.im h
    simp at he
    linarith only [he, ha]
  rw [cayleyAt, norm_div, div_lt_one (norm_pos_iff.mpr hden)]
  apply lt_of_pow_lt_pow_left₀ (norm_nonneg _) (n := 2)
  rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
  simp only [normSq_apply, sub_re, sub_im, add_re, add_im, ofReal_re, ofReal_im,
    I_re, I_im, add_zero, sub_zero]
  nlinarith only [ha]

end
end SPR.General.RadiusBound
