import SPR.General.RadiusBound.PickDisk
import SPR.General.RadiusBound.OrientedTrace

/-!
# Transfer of a disk test to a finite oriented trace

The positive Pick functions supply three densities in the application.
The lemma works for a finite family, and requires the constant moment
as well as the equality on all normalized Cauchy kernels.
-/
namespace SPR.General.RadiusBound

open Complex Metric Set Real MeasureTheory Filter
open scoped Topology

noncomputable section

/-- Normalized simple pole written in the original upper-half-plane variable. -/
def traceKernel (z : ℂ) (v : ℝ) : ℂ := z/(1-(v : ℂ)*z)

private theorem kernel_den_ne_zero {z : ℂ} (hz : 0 < z.im) (v : ℝ) :
    1-(v : ℂ)*z ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp [Complex.mul_im] at him
  have hv := him.resolve_right hz.ne'
  simp [hv] at h

/-- Continuity of the trace kernel, even at the zero node (v=0). -/
theorem continuous_traceKernel {z : ℂ} (hz : 0 < z.im) : Continuous (traceKernel z) := by
  unfold traceKernel
  apply Continuous.div₀
  · exact continuous_const
  · fun_prop
  · exact kernel_den_ne_zero hz

private theorem corrected_kernel_identity (x : ℝ) {ε : ℝ} (hε : 0 < ε)
    {w : ℂ} (hw : w ∈ sphere (0 : ℂ) |(1 : ℝ)|) (hw₁ : w ≠ 1) (v : ℝ) :
    -4*w*(traceKernel (liftPoint x ε w) v-linearReference 1 w)/(1-w)^2 =
      diskKernelCorrection (cayleyAt x ((v : ℂ)+I*(ε : ℂ))) w := by
  have hW := mem_unitSphere_iff.mp hw
  have hd := liftDenominator_ne_zero x hε hW.le
  have hz := liftPoint_im_pos x hε hW.le hw₁
  have hp' : 0 < ((v : ℂ)+I*(ε : ℂ)).im := by simpa [Complex.mul_im] using hε
  let p := cayleyAt x ((v : ℂ)+I*(ε : ℂ))
  have hp : ‖p‖ < 1 := norm_cayleyAt_lt_one x hp'
  have hPD : 1-w*p ≠ 0 := by
    intro h
    have he := congrArg norm (sub_eq_zero.mp h)
    rw [norm_one, norm_mul, hW, one_mul] at he
    linarith only [he, hp]
  let D := liftDenominator x ε w
  have hD : D ≠ 0 := hd
  have hg : D-(v : ℂ)*(1-w) ≠ 0 := by
    have hh : D-(v : ℂ)*(1-w) = liftDenominator (x-v) ε w := by
      simp [D, liftDenominator]
      ring
    rw [hh]
    exact liftDenominator_ne_zero (x-v) hε hW.le
  have hpD : (v : ℂ)+I*(ε : ℂ)-(x : ℂ)+I ≠ 0 := by
    intro h
    have he := congrArg Complex.im h
    simp [Complex.mul_im] at he
    linarith only [he,hε]
  have he : traceKernel (liftPoint x ε w) v = (1-w)/(D-(v : ℂ)*(1-w)) := by
    change ((1-w)/D)/(1-(v : ℂ)*((1-w)/D)) = _
    have hh : 1-(v : ℂ)*((1-w)/D) = (D-(v : ℂ)*(1-w))/D := by
      apply (eq_div_iff hD).2
      rw [sub_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hD]
    rw [hh, div_div_div_cancel_right₀ hD]
  have hK : (1-w)/(D-(v : ℂ)*(1-w)) =
      I*(1-w)*(1-p)/(2*(1-w*p)) := by
    have hpd : (1-w*p)*((v : ℂ)+I*(ε : ℂ)-(x : ℂ)+I) =
        -(D-(v : ℂ)*(1-w)) := by
      dsimp [p, cayleyAt, D, liftDenominator]
      field_simp [hpD]
      ring
    have hpnum : (1-p)*((v : ℂ)+I*(ε : ℂ)-(x : ℂ)+I) = 2*I := by
      dsimp [p, cayleyAt]
      field_simp [hpD]
      ring
    apply (div_eq_div_iff hg (mul_ne_zero (by norm_num) hPD)).2
    apply mul_right_cancel₀ hpD
    calc
      _ = (1-w)*2*(-(D-(v : ℂ)*(1-w))) := by
        linear_combination ((1-w)*2)*hpd
      _ = I*(1-w)*(2*I)*(D-(v : ℂ)*(1-w)) := by
        linear_combination (-2*(1-w)*(D-(v : ℂ)*(1-w)))*Complex.I_sq
      _ = _ := by
        linear_combination -I*(1-w)*(D-(v : ℂ)*(1-w))*hpnum
  rw [he, hK]
  change _ = diskKernelCorrection p w
  unfold linearReference diskKernelCorrection
  push_cast
  field_simp [hPD, sub_ne_zero.mpr hw₁.symm]
  ring

private theorem disk_weighted_bound {H Q : ℂ → ℂ} {m M : ℝ} {d : ℂ}
    (hQ : Differentiable ℂ Q) (hH : NormalizedPick H m)
    (x : ℝ) {ε : ℝ} (hε : 0 < ε)
    (hbound : ∀ v : ℝ, (d*Q (cayleyAt x v)).re ≤ M) :
    (d*((m : ℂ)*Q 0+(2*I)⁻¹*circleLinearPart Q (correction x ε H m))).re ≤ m*M := by
  let B := correction x ε H m
  let ρ := circleDensity m B
  have hb := correction_closedDisk hH x hε
  have hB : ContinuousOn B (sphere (0 : ℂ) |(1 : ℝ)|) := by
    apply hb.2.mono
    rw [closure_ball _ (by norm_num : |(1 : ℝ)| ≠ 0)]
    exact sphere_subset_closedBall
  have hρ : ContinuousOn ρ (sphere (0 : ℂ) |(1 : ℝ)|) :=
    continuous_const.continuousOn.add (Complex.continuous_im.comp_continuousOn hB)
  have hQi : ContinuousOn (fun w ↦ Q w⁻¹) (sphere (0 : ℂ) |(1 : ℝ)|) :=
    hQ.continuous.comp_continuousOn
      (fun _ hw ↦ (continuousAt_inv₀ (unitSphere_ne_zero hw)).continuousWithinAt)
  have he := circleDensity_test hQ hb (correction_zero x ε H m) m
  change (d*((m : ℂ)*Q 0+(2*I)⁻¹*circleLinearPart Q B)).re ≤ _
  rw [← he, ← unitMean_mul_const]
  let f (w : ℂ) := d*(Q w⁻¹*(ρ w : ℂ))
  have hf : ContinuousOn f (sphere (0 : ℂ) |(1 : ℝ)|) := by
    exact continuous_const.continuousOn.mul
      (hQi.mul (Complex.continuous_ofReal.comp_continuousOn hρ))
  have hre := Complex.reCLM.circleAverage_comp_comm hf.circleIntegrable'
  change unitMean (fun w ↦ (f w).re) = (unitMean f).re at hre
  change (unitMean f).re ≤ _
  rw [← hre]
  have hM : Real.circleAverage (fun w ↦ M*ρ w) 0 1 = M*m := by
    have hm := circleDensity_mass hb (correction_zero x ε H m) m
    change Real.circleAverage ρ 0 1 = m at hm
    simpa only [smul_eq_mul, hm] using
      (Real.circleAverage_fun_smul (a := M) (f := ρ) (c := 0) (R := 1))
  rw [mul_comm m M, ← hM]
  apply unitMean_le_off_one ((Complex.continuous_re.comp_continuousOn hf).circleIntegrable')
    (continuous_const.continuousOn.mul hρ).circleIntegrable'
  intro w hw hne
  have hreal := hbound (lowerChart x w).re
  rw [cayley_lowerChart x hw hne] at hreal
  have hnon := correction_density_nonneg hH x hε hw hne
  have hrel : (f w).re = (d*(Q w⁻¹)).re*ρ w := by
    dsimp [f]
    rw [← mul_assoc, Complex.mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
  change (f w).re ≤ M*ρ w
  rw [hrel]
  exact mul_le_mul_of_nonneg_right hreal hnon

/-- Exact evaluation of the regularized test against a finite oriented trace. -/
theorem regularized_trace_test {N M : ℕ} (s v : Fin N → ℝ)
    (H : Fin M → ℂ → ℂ) (m : Fin M → ℝ) (d : Fin M → ℂ)
    (hH : ∀ j, NormalizedPick (H j) (m j))
    (hkernel : ∀ z : ℂ, 0 < z.im → ∑ j, d j*H j z = traceIntegral s v (traceKernel z))
    (hmass : ∑ j, d j*(m j : ℂ) = traceIntegral s v (fun _ ↦ 1))
    {Q : ℂ → ℂ} (hQ : Differentiable ℂ Q) (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    traceIntegral s v (fun r ↦ Q (cayleyAt x ((r : ℂ)+I*(ε : ℂ)))) =
      ∑ j, d j*((m j : ℂ)*Q 0 +
        (2*I)⁻¹*circleLinearPart Q (correction x ε (H j) (m j))) := by
  let p (r : ℝ) := cayleyAt x ((r : ℂ)+I*(ε : ℂ))
  let B (j : Fin M) := correction x ε (H j) (m j)
  let Bsum (w : ℂ) := ∑ j, d j*B j w
  let g (w : ℂ) (r : ℝ) := diskKernelCorrection (p r) w
  have hpc (r : ℝ) : ‖p r‖ < 1 :=
    norm_cayleyAt_lt_one x (by simpa [Complex.mul_im] using hε)
  have hp : Continuous p := by
    unfold p cayleyAt
    apply Continuous.div₀
    · fun_prop
    · fun_prop
    · intro r h
      have he := congrArg Complex.im h
      simp [Complex.mul_im] at he
      linarith only [he, hε]
  have hg : ContinuousOn (Function.uncurry g) (sphere (0 : ℂ) |(1 : ℝ)| ×ˢ (univ : Set ℝ)) := by
    change ContinuousOn (fun u : ℂ×ℝ ↦ 2*I*u.1*p u.2/(1-u.1*p u.2)) _
    apply ContinuousOn.div₀
    · exact (((continuous_const.mul continuous_fst).mul (hp.comp continuous_snd))).continuousOn
    · exact (continuous_const.sub (continuous_fst.mul (hp.comp continuous_snd))).continuousOn
    · intro u hu h
      have he := congrArg norm (sub_eq_zero.mp h)
      rw [norm_one, norm_mul, mem_unitSphere_iff.mp hu.1, one_mul] at he
      linarith only [he, hpc u.2]
  have hcor (w : ℂ) (hw : w ∈ sphere (0 : ℂ) |(1 : ℝ)|) (hne : w ≠ 1) :
      Bsum w = traceIntegral s v (g w) := by
    let t := liftPoint x ε w
    have ht : 0 < t.im := liftPoint_im_pos x hε (mem_unitSphere_iff.mp hw).le hne
    have hz : (1-w)^2 ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hne.symm)
    have haux : ∑ j, d j*linearReference (m j) w =
        linearReference 1 w * traceIntegral s v (fun _ ↦ 1) := by
      rw [← hmass, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp [linearReference]
      ring
    have heq (r : ℝ) : g w r =
        (-4*w/(1-w)^2)*(traceKernel t r-linearReference 1 w) := by
      unfold g p
      rw [← corrected_kernel_identity x hε hw hne r]
      ring
    have hh : Bsum w =
        (-4*w/(1-w)^2) * ((∑ j, d j*H j t) - ∑ j, d j*linearReference (m j) w) := by
      dsimp only [Bsum, B]
      simp_rw [correction_formula (hH _) x ε hne]
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      unfold pullbackPick
      ring
    rw [hh, hkernel t ht, haux]
    rw [show g w = fun r ↦ (-4*w/(1-w)^2)*(traceKernel t r-linearReference 1 w) from funext heq]
    rw [traceIntegral_mul, traceIntegral_sub s v (continuous_traceKernel ht) continuous_const]
    congr 2
    simpa only [mul_one] using
      (traceIntegral_mul s v (linearReference 1 w) (fun _ ↦ 1)).symm
  have hcont : ContinuousOn (Function.uncurry (fun w r ↦ Q w⁻¹*g w r))
      (sphere (0 : ℂ) |(1 : ℝ)| ×ˢ (univ : Set ℝ)) := by
    apply ContinuousOn.mul _ hg
    have hi : ContinuousOn (fun w : ℂ ↦ w⁻¹) (sphere (0 : ℂ) |(1 : ℝ)|) :=
      fun w hw ↦ (continuousAt_inv₀ (unitSphere_ne_zero hw)).continuousWithinAt
    have hi' := hQ.continuous.comp_continuousOn hi
    exact hi'.comp continuous_fst.continuousOn (fun _ hw ↦ hw.1)
  have hpart : circleLinearPart Q Bsum =
      traceIntegral s v (fun r ↦ circleLinearPart Q (diskKernelCorrection (p r))) := by
    have he : (fun w ↦ Q w⁻¹*Bsum w) =ᶠ[codiscreteWithin (sphere (0 : ℂ) |(1 : ℝ)|)]
        (fun w ↦ traceIntegral s v (fun r ↦ Q w⁻¹*g w r)) := by
      filter_upwards [self_mem_codiscreteWithin (sphere (0 : ℂ) |(1 : ℝ)|),
        compl_singleton_mem_codiscreteWithin (1 : ℂ)] with w hw hne
      rw [hcor w hw hne, traceIntegral_mul]
    unfold circleLinearPart unitMean
    rw [Real.circleAverage_congr_codiscreteWithin he one_ne_zero]
    exact unitMean_trace_swap hcont s v
  have hL : circleLinearPart Q Bsum = ∑ j, d j*circleLinearPart Q (B j) := by
    unfold circleLinearPart unitMean
    have hE : (fun w ↦ Q w⁻¹*Bsum w) =
        fun w ↦ ∑ j, d j*(Q w⁻¹*B j w) := by
      funext w
      dsimp only [Bsum]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hE, Real.circleAverage_fun_sum]
    · apply Finset.sum_congr rfl
      intro j _
      exact unitMean_mul_const (d j) _
    · intro j _
      have hh := (correction_closedDisk (hH j) x hε).2
      rw [closure_ball _ (by norm_num : |(1 : ℝ)| ≠ 0)] at hh
      exact (circleLinearPart_integrable hQ.continuous (hh.mono sphere_subset_closedBall)).const_mul _
  have hplus (r : ℝ) : Q (p r) = Q 0+(2*I)⁻¹*circleLinearPart Q
      (diskKernelCorrection (p r)) := (diskKernel_test hQ (hpc r)).symm
  have hsub (r : ℝ) : circleLinearPart Q (diskKernelCorrection (p r)) =
      (2*I)*(Q (p r)-Q 0) := by
    have hI : (2*I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) I_ne_zero
    rw [hplus r]
    field_simp [hI]
    ring
  rw [hL] at hpart
  have hE : ∑ j, d j*((m j : ℂ)*Q 0+(2*I)⁻¹*circleLinearPart Q (B j)) =
      Q 0 * (∑ j, d j*(m j : ℂ)) +
        (2*I)⁻¹ * ∑ j, d j*circleLinearPart Q (B j) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  change traceIntegral s v (fun r ↦ Q (p r)) = _
  rw [hE, hpart, hmass]
  have heq : (fun r ↦ circleLinearPart Q (diskKernelCorrection (p r))) =
      fun r ↦ (2*I)*(Q (p r)-Q 0) := funext hsub
  rw [heq, traceIntegral_mul,
    traceIntegral_sub (g := fun r ↦ Q (p r)) (f := fun _ ↦ Q 0) s v
      (hQ.continuous.comp hp) continuous_const]
  have he0 : traceIntegral s v (fun _ ↦ Q 0) = Q 0*traceIntegral s v (fun _ ↦ 1) := by
    simpa only [mul_one] using traceIntegral_mul s v (Q 0) (fun _ ↦ 1)
  rw [he0, ← mul_assoc, inv_mul_cancel₀ (mul_ne_zero (by norm_num) I_ne_zero), one_mul]
  ring

/-- The positive-density bound transfers to the unregularized oriented trace. -/
theorem oriented_trace_test_bound {N M : ℕ} (s v : Fin N → ℝ)
    (H : Fin M → ℂ → ℂ) (m cap : Fin M → ℝ) (d : Fin M → ℂ)
    (hH : ∀ j, NormalizedPick (H j) (m j))
    (hkernel : ∀ z : ℂ, 0 < z.im → ∑ j, d j*H j z = traceIntegral s v (traceKernel z))
    (hmass : ∑ j, d j*(m j : ℂ) = traceIntegral s v (fun _ ↦ 1))
    {Q : ℂ → ℂ} (hQ : Differentiable ℂ Q) (x : ℝ)
    (hbound : ∀ j (r : ℝ), (d j*Q (cayleyAt x r)).re ≤ cap j) :
    (traceIntegral s v (fun r ↦ Q (cayleyAt x r))).re ≤ ∑ j, m j*cap j := by
  let g (u : ℝ×ℝ) := Q (cayleyAt x ((u.2 : ℂ)+I*((u.1^2 : ℝ) : ℂ)))
  have hG : Continuous g := by
    apply hQ.continuous.comp
    unfold cayleyAt
    apply Continuous.div₀
    · fun_prop
    · fun_prop
    · intro u hu
      have he := congrArg Complex.im hu
      simp [Complex.mul_im] at he
      rw [← Complex.ofReal_pow, Complex.ofReal_re] at he
      nlinarith only [he, sq_nonneg u.1]
  let F (t : ℝ) := (traceIntegral s v (fun r ↦ g (t,r))).re
  have hF : Continuous F := by
    apply Complex.continuous_re.comp
    unfold traceIntegral
    refine continuous_finsetSum _ fun j _ ↦ continuous_const.mul ?_
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hG _ _
  have hb (t : ℝ) (ht : t ≠ 0) : F t ≤ ∑ j, m j*cap j := by
    dsimp only [F, g]
    rw [regularized_trace_test s v H m d hH hkernel hmass hQ x (sq_pos_of_ne_zero ht),
      Complex.re_sum]
    exact Finset.sum_le_sum fun j _ ↦
      disk_weighted_bound hQ (hH j) x (sq_pos_of_ne_zero ht) (hbound j)
  have hle : F 0 ≤ ∑ j, m j*cap j := by
    apply le_of_tendsto (hF.continuousAt.continuousWithinAt :
      Tendsto F (𝓝[≠] (0 : ℝ)) (𝓝 (F 0)))
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hb t ht
  simpa [F, g] using hle

end
end SPR.General.RadiusBound
