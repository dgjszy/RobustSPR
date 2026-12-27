import SPR.N8.Head11.Early

/-!
# Using the octic tangent with an additional pole and an additional square
-/

namespace SPR.N9.Arc

noncomputable section

variable {t c a X Y J Z W R V s : ℝ}

/-- Only a finite secant of the extra factor is used. -/
private theorem prepay (hy : 0 < Y) (hz : 0 < Z) (hr : 0 ≤ R)
    (h : 1 + Z < (1 + Y) * (1 - R)) :
    1 < (1 + Y)*((1 - R)/(1 + Z)) ∧
      1 - (1 - R)/(1 + Z) ≤ Z+R ∧ Z+R < Y := by
  have hp : 0 < 1 + Z := by positivity
  refine ⟨?_,?_,?_⟩
  · rwa [← mul_div_assoc,one_lt_div hp]
  · rw [sub_le_comm,le_div_iff₀ hp]
    linarith only [sq_nonneg Z,mul_nonneg hz.le hr]
  linarith only [h,mul_nonneg hy.le hr]

set_option maxHeartbeats 800000 in
-- The last equality rearranges a square of four binomials.
theorem contradiction (ht : 0 < t) (ht' : t < 1) (hc : c < 1)
    (ha : 0 < t + c - 2 * a) (hj : 0 < J) (hy : J < Y) (hx : Y < X)
    (hz : 0 < Z) (hw : 0 < W) (hr : 0 ≤ R)
    (h : 1 + Z < (1 + Y) * (1 - R)) (he : V ≤ 1 + s)
    (val : ((1 - a) * (1 + X) * (1 + Y) * (1 + W)) ^ 2 * (1 - R) =
      (1 - t) * (1 - c) * (1 + J) * (1 + Z) * V)
    (tan : 2 * (-a + X + Y + W) - R = -t - c + J + Z + s) : False := by
  obtain ⟨hl,hs,hs'⟩ := prepay (hj.trans hy) hz hr h
  have ht₁ := SPR.N8.Head11.tangent ht ht' hc ha hj hy hx hl hs
    (by linarith only [hs',hj,hy])
  let f := (1-t)*(1-c)*(1+J)*(1+Z)
  let b := (2*X+2*Y-J-(Z+R))+(t+c-2 * a)
  have hf : 0 < f := by
    unfold f
    have ht₀ := sub_pos.mpr ht'
    have hc₀ := sub_pos.mpr hc
    positivity
  have hb : 0 < b := by unfold b; linarith only [ha,hs',hx,hy,hj]
  have hi : f * (1+b) < (1-a)^2*(1+X)^2*(1+Y)^2*(1-R) := by
    have hZ := add_pos zero_lt_one hz
    rw [← mul_div_assoc,← mul_div_assoc,lt_div_iff₀ hZ] at ht₁
    unfold f b
    convert ht₁ using 1 <;> ring
  have hh : f * (1+b+2*W) < f * (1+b) * (1+W)^2 := by
    rw [mul_assoc f (1+b)]
    apply (mul_lt_mul_iff_right₀ hf).mpr
    linarith only [mul_pos hw hb,sq_nonneg W,mul_pos (sq_pos_of_pos hw) hb]
  have he' : f*V ≤ f*(1+b+2*W) := by
    apply mul_le_mul_of_nonneg_left _ hf.le
    unfold b
    linarith only [he,tan]
  apply (he'.trans_lt (hh.trans (mul_lt_mul_of_pos_right hi (by positivity)))).ne
  unfold f
  convert val.symm using 1
  ring

end
end SPR.N9.Arc

