import Mathlib

/-!
# Weighted tests on the unit circle

A holomorphic function vanishing at zero contributes its imaginary
part to the density. Under the inverse circle coordinate the
conjugated term has vanishing analytic mean. The remaining Cauchy
kernel evaluates the test at its interior node.
-/
namespace SPR.General.RadiusBound

open Complex Metric Set Real

noncomputable section

/-- Normalized circle average on the unit circle. -/
abbrev unitMean {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℂ → E) : E :=
  Real.circleAverage f 0 1

theorem unitMean_mul_const (a : ℂ) (f : ℂ → ℂ) :
    Real.circleAverage (fun w ↦ a*f w) 0 1 = a*Real.circleAverage f 0 1 := by
  simpa only [smul_eq_mul] using
    (Real.circleAverage_fun_smul (a := a) (f := f) (c := 0) (R := 1))

/-- The corrected boundary density, with a prescribed constant mass. -/
def circleDensity (m : ℝ) (B : ℂ → ℂ) (w : ℂ) : ℝ := m + (B w).im

/-- The linear part of testing the density against the reciprocal circle coordinate. -/
def circleLinearPart (Q B : ℂ → ℂ) : ℂ :=
  unitMean (fun w ↦ Q w⁻¹ * B w)

theorem mem_unitSphere_iff {w : ℂ} : w ∈ sphere (0 : ℂ) |(1 : ℝ)| ↔ ‖w‖ = 1 := by
  rw [mem_sphere, dist_zero_right, abs_one]

theorem unitSphere_ne_zero {w : ℂ} (hw : w ∈ sphere (0 : ℂ) |(1 : ℝ)|) : w ≠ 0 := by
  intro e
  simp [e, mem_unitSphere_iff] at hw

theorem inv_eq_conj_on_unitSphere {w : ℂ} (hw : w ∈ sphere (0 : ℂ) |(1 : ℝ)|) :
    w⁻¹ = star w := by
  rw [Complex.inv_def, Complex.normSq_eq_norm_sq, mem_unitSphere_iff.mp hw]
  simp

private theorem sphere_subset_unitClosure :
    sphere (0 : ℂ) |(1 : ℝ)| ⊆ closure (ball (0 : ℂ) |(1 : ℝ)|) := by
  rw [closure_ball _ (by norm_num : |(1 : ℝ)| ≠ 0)]
  exact sphere_subset_closedBall

private theorem continuous_inv_on_unitSphere :
    ContinuousOn (fun w : ℂ ↦ w⁻¹) (sphere (0 : ℂ) |(1 : ℝ)|) :=
  fun _ hw ↦ (continuousAt_inv₀ (unitSphere_ne_zero hw)).continuousWithinAt

theorem circleLinearPart_integrable {Q B : ℂ → ℂ} (hQ : Continuous Q)
    (hB : ContinuousOn B (sphere (0 : ℂ) |(1 : ℝ)|)) :
    CircleIntegrable (fun w ↦ Q w⁻¹ * B w) 0 1 :=
  ((hQ.comp_continuousOn continuous_inv_on_unitSphere).mul hB).circleIntegrable'

/-- The density has exactly its prescribed real mass. -/
theorem circleDensity_mass {B : ℂ → ℂ} (hB : DiffContOnCl ℂ B (ball (0 : ℂ) |(1 : ℝ)|))
    (hzero : B 0 = 0) (m : ℝ) :
    unitMean (circleDensity m B) = m := by
  have hBc := hB.2.mono sphere_subset_unitClosure
  have hmean := hB.circleAverage
  have him := Complex.imCLM.circleAverage_comp_comm (hBc.circleIntegrable')
  change unitMean (fun w ↦ (B w).im) = (unitMean B).im at him
  unfold circleDensity unitMean at *
  rw [circleAverage_fun_add (circleIntegrable_const _ _ _)
    (show CircleIntegrable (fun w ↦ (B w).im) 0 1 from
      (Complex.continuous_im.comp_continuousOn hBc).circleIntegrable'),
    circleAverage_const, him, hmean, hzero, Complex.zero_im, add_zero]

private theorem mean_conjugate_mixed {Q B : ℂ → ℂ}
    (hQ : Differentiable ℂ Q) (hB : DiffContOnCl ℂ B (ball (0 : ℂ) |(1 : ℝ)|))
    (hzero : B 0 = 0) : unitMean (fun w ↦ Q w⁻¹ * star (B w)) = 0 := by
  unfold unitMean
  let C (w : ℂ) := star (B (star w))
  have hClosure : closure (ball (0 : ℂ) |(1 : ℝ)|) = closedBall (0 : ℂ) 1 := by
    rw [closure_ball _ (by norm_num : |(1 : ℝ)| ≠ 0), abs_one]
  have hC : DiffContOnCl ℂ C (ball (0 : ℂ) |(1 : ℝ)|) := by
    constructor
    · intro w hw
      have hw' : star w ∈ ball (0 : ℂ) |(1 : ℝ)| := by
        simpa [mem_ball, dist_zero_right, norm_star] using hw
      have hder := (hB.1 (star w) hw').differentiableAt (isOpen_ball.mem_nhds hw')
      simpa [C, Function.comp_def] using hder.conj_conj.differentiableWithinAt
    · rw [hClosure]
      have hb := hB.2
      rw [hClosure] at hb
      apply continuous_star.comp_continuousOn
      exact hb.comp continuous_star.continuousOn (fun w hw ↦ by
        simpa [mem_closedBall, dist_zero_right, norm_star] using hw)
  have hP : DiffContOnCl ℂ (fun w ↦ Q w * C w) (ball (0 : ℂ) |(1 : ℝ)|) :=
    ⟨hQ.differentiableOn.mul hC.1, hQ.continuous.continuousOn.mul hC.2⟩
  calc
    _ = Real.circleAverage (fun w ↦ Q w * C w) 0 1 := by
      rw [← Real.circleAverage_zero_one_congr_inv (f := fun w ↦ Q w*C w)]
      apply Real.circleAverage_congr_sphere
      intro w hw
      change Q w⁻¹ * star (B w) = Q w⁻¹ * C w⁻¹
      rw [inv_eq_conj_on_unitSphere hw]
      simp [C]
    _ = _ := by rw [hP.circleAverage]; simp [C, hzero]

/-- Exact functional obtained by pairing a test with the corrected density. -/
theorem circleDensity_test {Q B : ℂ → ℂ} (hQ : Differentiable ℂ Q)
    (hB : DiffContOnCl ℂ B (ball (0 : ℂ) |(1 : ℝ)|)) (hzero : B 0 = 0) (m : ℝ) :
    unitMean (fun w ↦ Q w⁻¹ * (circleDensity m B w : ℂ)) =
      (m : ℂ)*Q 0 + (2*I)⁻¹*circleLinearPart Q B := by
  have hBc := hB.2.mono sphere_subset_unitClosure
  have hQi : ContinuousOn (fun w ↦ Q w⁻¹) (sphere (0 : ℂ) |(1 : ℝ)|) :=
    hQ.continuous.comp_continuousOn continuous_inv_on_unitSphere
  have hI : (2*I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) I_ne_zero
  have he (w : ℂ) :
      Q w⁻¹ * (circleDensity m B w : ℂ) =
        (m : ℂ)*Q w⁻¹ +
          (2*I)⁻¹*(Q w⁻¹*B w-Q w⁻¹*star (B w)) := by
    have him : ((B w).im : ℂ) = (B w - star (B w))/(2*I) := by
      apply (eq_div_iff hI).2
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring
    rw [circleDensity, Complex.ofReal_add, him]
    field_simp [hI] <;> ring
  simp_rw [he]
  have h₁ : CircleIntegrable (fun w ↦ (m : ℂ)*Q w⁻¹) 0 1 :=
    ((continuous_const (y := (m : ℂ))).continuousOn.mul hQi).circleIntegrable'
  have hc : ContinuousOn (fun w ↦ Q w⁻¹*star (B w)) (sphere (0 : ℂ) |(1 : ℝ)|) :=
    hQi.mul (continuous_star.comp_continuousOn hBc)
  have hb : ContinuousOn (fun w ↦ Q w⁻¹*B w) (sphere (0 : ℂ) |(1 : ℝ)|) := hQi.mul hBc
  have h₂ : CircleIntegrable (fun w ↦ (2*I)⁻¹*(Q w⁻¹*B w-Q w⁻¹*star (B w))) 0 1 :=
    ((continuous_const (y := (2*I)⁻¹)).continuousOn.mul (hb.sub hc)).circleIntegrable'
  unfold unitMean
  rw [Real.circleAverage_fun_add h₁ h₂]
  rw [unitMean_mul_const, unitMean_mul_const]
  rw [Real.circleAverage_fun_sub hb.circleIntegrable' hc.circleIntegrable',
    show Real.circleAverage (fun w ↦ Q w⁻¹ * star (B w)) 0 1 = 0 from
      mean_conjugate_mixed hQ hB hzero, sub_zero,
    Real.circleAverage_zero_one_congr_inv]
  have hproper : DiffContOnCl ℂ Q (ball (0 : ℂ) |(1 : ℝ)|) :=
    ⟨hQ.differentiableOn, hQ.continuous.continuousOn⟩
  rw [hproper.circleAverage]
  rfl

/-- The part of the correction produced by a single regularized pole. -/
def diskKernelCorrection (p w : ℂ) : ℂ :=
  2*I*w*p/(1-w*p)

/-- Cauchy's formula on the unit circle pays a regularized interior pole. -/
theorem diskKernel_test {Q : ℂ → ℂ} (hQ : Differentiable ℂ Q) {p : ℂ} (hp : ‖p‖ < 1) :
    Q 0 + (2*I)⁻¹*circleLinearPart Q (diskKernelCorrection p) = Q p := by
  have hproper : DiffContOnCl ℂ Q (ball (0 : ℂ) |(1 : ℝ)|) :=
    ⟨hQ.differentiableOn, hQ.continuous.continuousOn⟩
  have hp' : p ∈ ball (0 : ℂ) |(1 : ℝ)| := by simpa [mem_ball, dist_zero_right] using hp
  have hmean := hproper.circleAverage_smul_div hp'
  simp only [sub_zero, smul_eq_mul] at hmean
  have hQm := hproper.circleAverage
  have hd (w : ℂ) (hw : w ∈ sphere (0 : ℂ) |(1 : ℝ)|) : 1-w*p ≠ 0 := by
    intro h
    have hh := congrArg norm (sub_eq_zero.mp h)
    rw [norm_one, norm_mul, mem_unitSphere_iff.mp hw, one_mul] at hh
    linarith
  have hc₁ : ContinuousOn (fun w ↦ Q w⁻¹*(diskKernelCorrection p w)) (sphere (0 : ℂ) |(1 : ℝ)|) := by
    apply (hQ.continuous.comp_continuousOn continuous_inv_on_unitSphere).mul
    unfold diskKernelCorrection
    apply ContinuousOn.div₀
    · fun_prop
    · fun_prop
    · exact hd
  have htest :
      (2*I)⁻¹*circleLinearPart Q (diskKernelCorrection p) =
        unitMean (fun w ↦ (w/(w-p))*Q w-Q w) := by
    unfold circleLinearPart unitMean
    rw [← smul_eq_mul (α := ℂ), ← Real.circleAverage_fun_smul]
    rw [← Real.circleAverage_zero_one_congr_inv (f := fun w ↦ (w/(w-p))*Q w-Q w)]
    apply Real.circleAverage_congr_sphere
    intro w hw
    have h₀ := unitSphere_ne_zero hw
    have hh := hd w hw
    simp only [smul_eq_mul, diskKernelCorrection, inv_inv]
    have hz : w⁻¹-p ≠ 0 := by
      intro h
      have h' := (sub_eq_zero.mp h)
      rw [← h', mul_inv_cancel₀ h₀, sub_self] at hh
      exact hh rfl
    field_simp [h₀, hh, hz, I_ne_zero]
    ring
  rw [htest]
  unfold unitMean
  have hcont : ContinuousOn (fun w ↦ (w/(w-p))*Q w) (sphere (0 : ℂ) |(1 : ℝ)|) := by
    apply (continuous_id.continuousOn.div₀ (continuous_id.sub continuous_const).continuousOn ?_).mul
      hQ.continuous.continuousOn
    intro w hw
    apply sub_ne_zero.mpr
    intro he
    change w = p at he
    subst w
    exact (ne_of_lt hp) (mem_unitSphere_iff.mp hw)
  rw [Real.circleAverage_fun_sub hcont.circleIntegrable'
    hQ.continuous.continuousOn.circleIntegrable', hmean, hQm]
  ring

end
end SPR.General.RadiusBound
