import SPR.N8.Late566.Peak

/-!
# The residual quadratic cannot have slope two at the maximum
-/

namespace SPR.N8.Late566

noncomputable section

/-- Here u,v,z are the scaled distances of the three double contacts,
and r,s,w are the corresponding three odd root distances. -/
theorem bend {u v z r s w B C k b : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hz : 0 < z) (hs : s < z) (hr : r < 1 + 2 * v)
    (hk : k ≤ 1) (hb : k ^ 2 + 2 * k ≤ b) (hc : B ^ 2 ≤ 4 * C)
    (ha : 2 * (1 + u + (1 + v) + (1 + z)) + B =
      1 + (1 + r + (1 + s) + (1 + w)) + (k + 2))
    (hd : 1 + ((1 + r) ^ 2 + (1 + s) ^ 2 + (1 + w) ^ 2) + b ≤
      2 * ((1 + u) ^ 2 + (1 + v) ^ 2 + (1 + z) ^ 2) + (B ^ 2 - 2 * C)) :
    B < 2 := by
  by_contra! hh
  let δ := w - z
  let ε := z - s
  have he : 0 < ε := sub_pos.mpr hs
  have hi : δ - ε = 2 * (u + v) - r + B - k := by unfold δ ε; linarith only [ha]
  have hg : 0 < δ - ε := by linarith only [hi, hu, hr, hh, hk]
  have hq : 0 < 2 * (u + v) + B - k := by linarith only [hu, hv, hh, hk]
  have h₁ : (2 * (u + v) + B - k) ^ 2 ≤ 2 * (r ^ 2 + δ ^ 2) := by
    have ht : 2 * (u + v) + B - k ≤ r + δ := by linarith only [hi, he]
    linarith only [pow_le_pow_left₀ hq.le ht 2, sq_nonneg (r - δ)]
  have h₂ : k ^ 2 - 2 + 2 * B - B ^ 2 + 2 * C + r ^ 2 + 2 * z * (δ - ε) +
      δ ^ 2 + ε ^ 2 - 2 * u ^ 2 - 2 * v ^ 2 ≤ 0 := by
    unfold δ ε
    linarith only [ha, hd, hb]
  have h₃ : 0 < (u + v) * (B - k) :=
    mul_pos (add_pos hu hv) (by linarith only [hh, hk])
  have h₄ := mul_nonneg (show 0 ≤ 2 - k by linarith only [hk]) (sub_nonneg.mpr hh)
  linarith only [h₂, h₁, hc, h₃, h₄, mul_pos hu hv, mul_pos hz hg, sq_nonneg ε,
    sq_nonneg (3 * k - 2)]

end
end SPR.N8.Late566
