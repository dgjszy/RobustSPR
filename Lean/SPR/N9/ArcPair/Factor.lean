import SPR.N9.ArcPair.Ratio

/-!
# Factoring the original late corner without expanding either true block
-/
namespace SPR.N9.ArcPair
noncomputable section

set_option maxHeartbeats 600000 in
-- The cancellation spans two degree-eight products and their four shared poles.
theorem factor {a b e f t r s h l c d j ρ π γ δ ξ K N : ℝ}
    (ha : 0 < a) (hf : 0 < f) (hr : r < t) (hs : s < t) (hu : ρ < t)
    (hv : π < t) (hj : j < t) :
    a * f * ((t - r) * (t - s)) * ((t - ρ) * (t - π)) * (t - j)*
        gap (b * e / (a * f)) (weak c d r s) (lower ξ K ρ π) (late h γ j l) N δ t =
    b * ((t - c) * (t - d) * (t - j)) * (e * (t * (t - ξ) * (t - K) * (t - N)))+
      a * ((t - r) * (t - s) * (t - h) * (t - l)) *
        (f * ((t - ρ) * (t - π) * (t - γ) * (t - δ))) := by
  have h₁ := sub_pos.mpr hr
  have h₂ := sub_pos.mpr hs
  have h₃ := sub_pos.mpr hu
  have h₄ := sub_pos.mpr hv
  have h₅ := sub_pos.mpr hj
  unfold gap weak lower late arc
  rw [sub_sub_sub_cancel_right, sub_add_sub_cancel, sub_add_sub_cancel,← neg_sub t l]
  rw [mul_sub]
  simp only [neg_mul,mul_neg,neg_div,sub_neg_eq_add]
  congr 1 <;> field_simp

end
end SPR.N9.ArcPair
