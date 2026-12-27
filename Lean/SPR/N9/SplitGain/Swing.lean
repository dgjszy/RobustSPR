import SPR.N9.SplitGain.Poles

/-!
# The signed differences that isolate each low residue
-/

namespace SPR.N9.SplitGain

noncomputable section


variable {r c s u v d k h z w y ξ α : ℝ}

/-- Weighting by the distance to one pole removes exactly that pole. -/
theorem swing (hr : 0 ≤ r) (hc : r < c) (hs : c < s) (hu : s < u) (hv : u < v)
    (hd : v < d) (hk : d < k) (hh : k < h)
    (ht : tilt c r s v d h < tilt c r s v d k)
    (hz : z = fraction u c r s * ψ d k h u)
    (hw : w = fraction v c r s * ψ d k h v) :
    let P := low r c s d k h / (v - r)
    let Q := second r c s d k h / (v - s)
    w < P + Q ∧
    (v - s) * w - (u - s) * z < (v - u) * (s - r) * P / (u - r) ∧
    (v - u) * (s - r) * Q / (u - s) < (u - r) * z - (v - r) * w := by
  dsimp only
  have hrs := hc.trans hs
  have hvk := hd.trans hk
  rw [poles hrs hu (hv.trans hvk) hh] at hz
  rw [poles hrs (hu.trans hv) hvk hh] at hw
  obtain ⟨hn,hf⟩ := fall hr hc hs hu hv hd hk hh ht
  have aux (t : ℝ) :
      (v - t) * w - (u - t) * z - ((v - t) * tail r c s d k h v - (u - t) * tail r c s d k h u) =
      (v - u) * (t - r) * (low r c s d k h / (v - r)) / (u - r) +
      (v - u) * (t - s) * (second r c s d k h / (v - s)) / (u - s) := by
    have cut (A x : ℝ) (hx : x < u) :
        (v - t) * (A / (v - x)) - (u - t) * (A / (u - x)) =
          (v - u) * (t - x) * (A / (v - x)) / (u - x) := by
      have h₁ := sub_pos.mpr hx
      have h₂ := sub_pos.mpr (hx.trans hv)
      field_simp
      ring
    rw [← cut _ _ (hrs.trans hu),← cut _ _ hu,hz,hw]
    ring
  have high {t : ℝ} (ht : t < u) :
      (v - t) * tail r c s d k h v < (u - t) * tail r c s d k h u := by
    linarith only [mul_lt_mul_of_pos_left hf (sub_pos.mpr ht),
      mul_neg_of_pos_of_neg (sub_pos.mpr hv) hn]
  refine ⟨by linarith only [hw,hn],?_,?_⟩
  · have he := aux s
    rw [sub_self,mul_zero,zero_mul,zero_div,add_zero] at he
    linarith only [he,high hu]
  have he := aux r
  rw [sub_self,mul_zero,zero_mul,zero_div,zero_add,← neg_sub s r,mul_neg,neg_mul,neg_div] at he
  linarith only [he,high (hrs.trans hu)]

theorem forward (hp : α < ξ) (hq : ξ < s) (hu : s < u) (hv : u < v)
    (hz : z * (u - ξ) < u - α) (hw : v - α < w * (v - ξ)) :
    v - u < (v - s) * w - (u - s) * z := by
  have h₁ := sub_pos.mpr (hq.trans hu)
  have h₂ := sub_pos.mpr ((hq.trans hu).trans hv)
  apply lt_of_mul_lt_mul_right _ (mul_pos h₁ h₂).le
  linarith only [mul_lt_mul_of_pos_right hz (mul_pos (sub_pos.mpr hu) h₂),
    mul_lt_mul_of_pos_right hw (mul_pos (sub_pos.mpr (hu.trans hv)) h₁),
    mul_pos (mul_pos (sub_pos.mpr hv) (sub_pos.mpr hq)) (sub_pos.mpr hp)]

end
end SPR.N9.SplitGain

