import SPR.General.RadiusBound.LogComponents

/-!
# Three normalized Pick functions for a signed logarithm

The two shifted logarithms account for the positive and negative
parts. The third comes from the distance between two points of the
unit disk. Its derivative supplies the extra boundary mass.
-/
namespace SPR.General.RadiusBound

open Complex
noncomputable section

/-- The coefficient of the positive Pick component. -/
def positiveLogWeight (k : ℝ) : ℂ := 1-I*(k : ℂ)

/-- The coefficient of the negative Pick component. -/
def negativeLogWeight (k : ℝ) : ℂ := -1-I*(k : ℂ)⁻¹

private theorem norm_sub_imag_le {z : ℂ} {δ : ℝ} (hδ : 0 ≤ δ) (hz : δ ≤ z.im) :
    ‖z-2*I*(δ : ℂ)‖ ≤ ‖z‖ := by
  have hsq : normSq (z-2*I*(δ : ℂ)) ≤ normSq z := by
    simp [normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]
    nlinarith only [mul_nonneg hδ (sub_nonneg.mpr hz)]
  simp only [normSq_eq_norm_sq] at hsq
  nlinarith only [hsq, norm_nonneg z, norm_nonneg (z-2*I*(δ : ℂ))]

private theorem disk_difference {A B : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hA : δ ≤ A.im) (hB : δ ≤ B.im) : δ*‖A-B‖ ≤ ‖A‖*‖B‖ := by
  have hAn : A ≠ 0 := by
    intro e
    simp [e] at hA
    linarith only [hA,hδ]
  have hBn : B ≠ 0 := by
    intro e
    simp [e] at hB
    linarith only [hB,hδ]
  have ha : ‖(A-2*I*(δ : ℂ))/A‖ ≤ 1 := by
    rw [norm_div, div_le_one (norm_pos_iff.mpr hAn)]
    exact norm_sub_imag_le hδ.le hA
  have hb : ‖(B-2*I*(δ : ℂ))/B‖ ≤ 1 := by
    rw [norm_div, div_le_one (norm_pos_iff.mpr hBn)]
    exact norm_sub_imag_le hδ.le hB
  have h := (norm_sub_le ((A-2*I*(δ : ℂ))/A) ((B-2*I*(δ : ℂ))/B)).trans
    (add_le_add ha hb)
  have he : (A-2*I*(δ : ℂ))/A-(B-2*I*(δ : ℂ))/B =
      2*I*(δ : ℂ)*(A-B)/(A*B) := by
    field_simp [hAn,hBn]
    ring
  rw [he, norm_div, norm_mul, norm_mul, norm_mul, norm_mul, norm_I,
    norm_real, Real.norm_eq_abs, abs_of_pos hδ] at h
  norm_num at h
  have hh := (div_le_iff₀ (mul_pos (norm_pos_iff.mpr hAn) (norm_pos_iff.mpr hBn))).mp h
  linarith only [hh]

private noncomputable def shift (k : ℝ) : ℂ :=
  ((1/(1+k^2) : ℝ) : ℂ) + I*((k/(1+k^2) : ℝ) : ℂ)

private theorem shift_fields {k : ℝ} (hk : 0 < k) :
    let D := shift k
    let δ := k/(1+k^2)
    0 < δ ∧ D.im = δ ∧ (D-1).im = δ ∧ ‖D‖*‖D-1‖ = δ ∧
      positiveLogWeight k*D = 1 ∧ negativeLogWeight k*(D-1) = 1 := by
  dsimp only
  have hn : 0 < (1+k^2) := by positivity
  have hδ : 0 < k/(1+k^2) := div_pos hk hn
  have hR : (shift k).re = 1/(1+k^2) := by
    simp only [shift, Complex.add_re, Complex.mul_re, I_re, I_im, ofReal_im,
      ofReal_re, zero_mul, one_mul, sub_self, add_zero]
  have hI : (shift k).im = k/(1+k^2) := by
    simp only [shift, Complex.add_im, Complex.mul_im, I_re, I_im, ofReal_im,
      ofReal_re, zero_mul, one_mul, zero_add]
  have hR' : (shift k-1).re = 1/(1+k^2)-1 := by rw [Complex.sub_re, hR, one_re]
  have hI' : (shift k-1).im = k/(1+k^2) := by
    rw [Complex.sub_im, hI, one_im, sub_zero]
  refine ⟨hδ, hI, hI', ?_, ?_, ?_⟩
  · have he : normSq (shift k)*normSq (shift k-1) = (k/(1+k^2))^2 := by
      simp only [normSq_apply, hR,hR',hI,hI']
      field_simp [hn.ne']
      ring
    simp only [normSq_eq_norm_sq] at he
    rw [← mul_pow] at he
    exact (sq_eq_sq₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hδ.le).mp he
  · apply Complex.ext <;>
      simp only [positiveLogWeight, Complex.mul_re, Complex.mul_im,
        Complex.sub_re, Complex.sub_im, I_re, I_im, one_re, one_im,
        ofReal_re, ofReal_im, zero_mul, one_mul, mul_zero, sub_zero, zero_add, hR,hI]
    · field_simp [hn.ne']
      ring
    · ring
  · apply Complex.ext <;>
      simp only [negativeLogWeight, ← Complex.ofReal_inv, Complex.mul_re, Complex.mul_im,
        Complex.sub_re, Complex.sub_im, Complex.neg_im, Complex.neg_re, I_re, I_im,
        one_re, one_im, ofReal_re, ofReal_im, zero_mul, one_mul, mul_zero,
        neg_zero, sub_zero, zero_add, hR',hI']
    · field_simp [hn.ne', hk.ne']
      ring
    · field_simp [hn.ne', hk.ne']
      ring

/-- A normalized logarithm of a difference of two Pick functions can
be expressed as three normalized Pick functions with explicit masses. -/
theorem signedLog_decomposition {gp gm L : ℂ → ℂ} {mp mm k : ℝ}
    (hk : 0 < k) (hgp : NormalizedPick gp mp) (hgm : NormalizedPick gm mm)
    (hL : ∀ z, 0 < z.im → AnalyticAt ℂ L z)
    (hLexp : ∀ z, 0 < z.im → Complex.exp (L z) = 1 + gp z - gm z)
    (hL₀ : AnalyticAt ℂ L 0) (hLzero : L 0 = 0)
    (hL' : HasDerivAt L ((mp : ℂ) - (mm : ℂ)) 0) :
    ∃ H₀ Hp Hm : ℂ → ℂ,
      NormalizedPick H₀ (k*mp+mm/k) ∧ NormalizedPick Hp mp ∧ NormalizedPick Hm mm ∧
      ∀ z, L z = I*H₀ z+positiveLogWeight k*Hp z+negativeLogWeight k*Hm z := by
  let D := shift k
  let E := D-1
  let δ := k/(1+k^2)
  obtain ⟨hδ,hD,hE,hnorm,hpos,hneg⟩ := shift_fields hk
  have hD' : 0 < D.im := hD.symm ▸ hδ
  have hE' : 0 < E.im := hE.symm ▸ hδ
  let Wp := shiftedLog D gp
  let Wm := shiftedLog E gm
  let Hp (z : ℂ) := D*Wp z
  let Hm (z : ℂ) := E*Wm z
  let H₀ (z : ℂ) := -I*(L z-Wp z-Wm z)
  have hP := shiftedLog_normalized hD' hgp
  have hN := shiftedLog_normalized hE' hgm
  have hWP (z : ℂ) : Wp z = positiveLogWeight k*Hp z := by
    dsimp only [Hp]
    rw [← mul_assoc, show positiveLogWeight k*D=1 from hpos, one_mul]
  have hWN (z : ℂ) : Wm z = negativeLogWeight k*Hm z := by
    dsimp only [Hm]
    rw [← mul_assoc, show negativeLogWeight k*E=1 from hneg, one_mul]
  have hwp : Wp = fun z ↦ positiveLogWeight k*Hp z := funext hWP
  have hwn : Wm = fun z ↦ negativeLogWeight k*Hm z := funext hWN
  refine ⟨H₀,Hp,Hm,⟨?_,?_,?_,?_,?_⟩,hP,hN,?_⟩
  · intro z hz
    unfold H₀
    rw [hwp,hwn]
    exact analyticAt_const.mul (((hL z hz).sub
      (analyticAt_const.mul (hP.analyticUpper z hz))).sub
        (analyticAt_const.mul (hN.analyticUpper z hz)))
  · intro z hz
    let A := D+gp z
    let B := E+gm z
    have hA : δ ≤ A.im := by
      dsimp only [A]
      rw [Complex.add_im, show D.im=δ from hD]
      exact le_add_of_nonneg_right (hgp.im_nonneg z hz)
    have hB : δ ≤ B.im := by
      dsimp only [B]
      rw [Complex.add_im, show E.im=δ from hE]
      exact le_add_of_nonneg_right (hgm.im_nonneg z hz)
    have he : Complex.exp (L z) = A-B := by
      rw [hLexp z hz]
      dsimp [A,B,E]
      ring
    have hne (z : ℂ) (h : 0 < z.im) : z ≠ 0 := by
      intro he
      simp [he] at h
    have h := disk_difference hδ hA hB
    have haLog : Complex.exp (Complex.log (D+gp z)) = A :=
      Complex.exp_log (hne A (hδ.trans_le hA))
    have hbLog : Complex.exp (Complex.log (E+gm z)) = B :=
      Complex.exp_log (hne B (hδ.trans_le hB))
    have hlog : Real.exp ((L z-Wp z-Wm z).re) ≤ 1 := by
      simp only [Wp,Wm,shiftedLog,Complex.sub_re,Real.exp_sub,
        ← Complex.norm_exp,he,Complex.exp_log (hne D hD'),Complex.exp_log (hne E hE'),
        haLog,hbLog]
      have hA' := norm_pos_iff.mpr (hne A (hδ.trans_le hA))
      have hB' := norm_pos_iff.mpr (hne B (hδ.trans_le hB))
      have hD'' := norm_pos_iff.mpr (hne D hD')
      have hE'' := norm_pos_iff.mpr (hne E hE')
      have e : ‖A-B‖/(‖A‖/‖D‖)/(‖B‖/‖E‖) =
          (‖D‖*‖E‖)*‖A-B‖/(‖A‖*‖B‖) := by
        field_simp [hA'.ne',hB'.ne',hD''.ne',hE''.ne']
      rw [e, show ‖D‖*‖E‖=δ from hnorm, div_le_one (mul_pos hA' hB')]
      exact h
    rw [← Real.exp_zero] at hlog
    have hR := Real.exp_le_exp.mp hlog
    simpa [H₀, Complex.mul_im] using neg_nonneg.mpr hR
  · unfold H₀
    rw [hwp,hwn]
    exact analyticAt_const.mul ((hL₀.sub (analyticAt_const.mul hP.analyticZero)).sub
      (analyticAt_const.mul hN.analyticZero))
  · simp [H₀,Wp,Wm,shiftedLog,hgp.zero,hgm.zero,hLzero]
  · unfold H₀
    rw [hwp,hwn]
    have hh := ((hL'.sub (hP.derivative.const_mul (positiveLogWeight k))).sub
      (hN.derivative.const_mul (negativeLogWeight k))).const_mul (-I)
    convert hh using 1
    unfold positiveLogWeight negativeLogWeight
    push_cast
    ring_nf
    rw [I_sq]
    ring
  · intro z
    rw [← hWP, ← hWN]
    dsimp only [H₀]
    ring_nf
    rw [I_sq]
    ring

end
end SPR.General.RadiusBound
