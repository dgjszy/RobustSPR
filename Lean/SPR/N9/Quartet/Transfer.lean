import SPR.N9.Quartet.Chord

/-!
# The same chord controls a remote zero and the value at the last contact
-/

namespace SPR.N9.Quartet

noncomputable section

/-- A line lies above the product at the first point and meets it at the second. -/
structure Transfer (u v p b Z k G : ℝ) (f : ℝ → ℝ) : Prop where
  uv : u < v
  vp : v < p
  pb : p < b
  pZ : p < Z
  cp : 0 < k
  h : Chord u v p G f
  pay : f u * (Z - u) ≤ k * (b - u)
  touch : f v * (Z - v) = k * (b - v)

namespace Transfer

variable {u v p b Z k G : ℝ} {f : ℝ → ℝ} (H : Transfer u v p b Z k G f)

include H

theorem slope : f v * (1 + (Z - u) * G) ≤ k := by
  have he := (le_div_iff₀ H.h.vp).mp H.h.left
  have hs := mul_le_mul_of_nonneg_right he (sub_pos.mpr
    (H.uv.trans (H.vp.trans H.pZ))).le
  apply le_of_mul_le_mul_left _ (sub_pos.mpr H.uv)
  linarith only [H.touch,hs,H.pay]

theorem projected : k * (b - p) ≤ f v * ((Z - p) - (p - v) * (Z - u) * G) := by
  linarith only [H.touch,mul_le_mul_of_nonneg_left H.slope (sub_pos.mpr H.vp).le]

theorem toll : G + 1 / (Z - v) < 1 / (b - v) := by
  have h := sub_pos.mpr (H.vp.trans H.pZ)
  have h₁ := sub_pos.mpr (H.vp.trans H.pb)
  have he : f v * (1 + (Z - v) * G) < k := by
    linarith only [H.slope,mul_pos (mul_pos H.h.vp (sub_pos.mpr H.uv)) H.h.cost]
  field_simp
  apply lt_of_mul_lt_mul_left _ H.h.vp.le
  linarith only [H.touch,mul_lt_mul_of_pos_right he h₁]

theorem remote :
    k * (b - p) < f p * ((Z - p) - (p - v) ^ 2 * G) := by
  have hv := sub_pos.mpr H.vp
  have hu := sub_pos.mpr H.uv
  have hp := pos_of_mul_pos_right ((mul_pos H.cp (sub_pos.mpr H.pb)).trans_le H.projected)
    H.h.vp.le
  have hh : 0 < (Z - p) - (p - v) ^ 2 * G := by
    have hz : 0 < Z - u - (p - v) := by linarith only [H.pZ,H.uv]
    linarith only [hp,mul_pos (mul_pos hv H.h.cost) hz]
  have ht := (le_div_iff₀ H.h.vp).mp H.h.right
  refine H.projected.trans_lt (lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right ht hh.le))
  have h₁ := mul_pos (mul_pos (mul_pos H.h.vp hv) hu) H.h.cost
  have h₂ := mul_pos (mul_pos H.h.vp (pow_pos hv 3)) (sq_pos_of_pos H.h.cost)
  linarith only [h₁,h₂]

end Transfer
end
end SPR.N9.Quartet

