import SPR.N6.Algebra.FirstBand.Source
import SPR.N6.Algebra.FirstBand.GapTactic

/-!
# Strict first-band positivity from the complete fifteen-entry certificate

The five quartic rows and three quadratic controls cover the two closed intervals.
The same coefficient theorem checks every control directly in the six positive gaps.
-/
namespace SPR.N6.FirstBand
noncomputable section

-- Quote and check each fixed control separately to bound temporary memory.
set_option Elab.async false
set_option maxRecDepth 16384

-- The fifteen quoted controls are elaborated and kernel-checked in a single theorem.
set_option maxHeartbeats 12000000 in
/-- The actual factored source is strictly positive throughout the first band. -/
theorem source_positive {a d e f g h m u : ℝ}
    (ha : 0 < a) (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h)
    (hm : 1 ≤ m) (hM : m ≤ (e+f+g)/f) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 < source a d e f g h m u := by

  have h0 : 0 < actual00 a d e f g h+actual01 a d e f g h*m+
      actual02 a d e f g h*m^2 := by
    apply ratio_positive he hf hg hm hM
    all_goals first_band_positive d, e, f, g, h, a

  have h1 : 0 < actual10 a d e f g h+actual11 a d e f g h*m+
      actual12 a d e f g h*m^2 := by
    apply ratio_positive he hf hg hm hM
    all_goals first_band_positive d, e, f, g, h, a

  have h2 : 0 < actual20 a d e f g h+actual21 a d e f g h*m+
      actual22 a d e f g h*m^2 := by
    apply ratio_positive he hf hg hm hM
    all_goals first_band_positive d, e, f, g, h, a

  have h3 : 0 < actual30 a d e f g h+actual31 a d e f g h*m+
      actual32 a d e f g h*m^2 := by
    apply ratio_positive he hf hg hm hM
    all_goals first_band_positive d, e, f, g, h, a

  have h4 : 0 < actual40 a d e f g h+actual41 a d e f g h*m+
      actual42 a d e f g h*m^2 := by
    apply ratio_positive he hf hg hm hM
    all_goals first_band_positive d, e, f, g, h, a

  have hp := quartic_positive h0 h1 h2 h3 h4 hu0 hu1
  have hid := convolution a d (w0 a d e f g h) (w1 a d e f g h) (den a d e f g h) (jump a d e f g h) (l0 a d e f g h) (l1 a d e f g h) (l2 a d e f g h) (mix a d e f g h) (z00 a d e f g h) (z01 a d e f g h) (z02 a d e f g h) (z10 a d e f g h) (z11 a d e f g h) (z12 a d e f g h) (z20 a d e f g h) (z21 a d e f g h) (z22 a d e f g h) m u
  have heq : 24*source a d e f g h m u =
      (actual00 a d e f g h+actual01 a d e f g h*m+actual02 a d e f g h*m^2)*(1-u)^4+
      4*(actual10 a d e f g h+actual11 a d e f g h*m+actual12 a d e f g h*m^2)*u*(1-u)^3+
      6*(actual20 a d e f g h+actual21 a d e f g h*m+actual22 a d e f g h*m^2)*u^2*(1-u)^2+
      4*(actual30 a d e f g h+actual31 a d e f g h*m+actual32 a d e f g h*m^2)*u^3*(1-u)+
      (actual40 a d e f g h+actual41 a d e f g h*m+actual42 a d e f g h*m^2)*u^4 := by
    simpa only [source,actual00 ,actual01 ,actual02 ,actual10 ,actual11 ,actual12 ,actual20 ,actual21 ,actual22 ,actual30 ,actual31 ,actual32 ,actual40 ,actual41 ,actual42,
      pow_zero,pow_one,mul_one,one_mul,mul_left_comm,mul_comm,mul_assoc] using hid
  rw [← heq] at hp
  linarith only [hp]

end
end SPR.N6.FirstBand
