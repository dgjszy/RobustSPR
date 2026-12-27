import SPR.N9.SplitGain.Swing

/-!
# The other signed difference, with both low residues retained
-/

namespace SPR.N9.SplitGain

noncomputable section


variable {r s u v ξ α K T P z w : ℝ}

theorem backward (h₁ : r < ξ) (h₂ : ξ < u) (h₃ : u < v)
    (hk : 0 < K) (ht : 0 < T)
    (hz : z * (u - ξ) < u - α) (hw : v - α < w * (v - ξ))
    (h : (v - u) * w * K < ((u - r) * z - (v - r) * w) * T) :
    (v - α) * K * (u - ξ) < ((ξ - r) * (v - α) - (v - ξ) * (u - r)) * T := by
  have h₄ := sub_pos.mpr (h₂.trans h₃)
  have ha := sub_pos.mpr (h₁.trans h₂)
  have hb := sub_pos.mpr ((h₁.trans h₂).trans h₃)
  have hc := sub_pos.mpr h₃
  have hd := sub_pos.mpr h₂
  apply lt_of_mul_lt_mul_right _ hc.le
  linarith only [mul_lt_mul_of_pos_right h (mul_pos hd h₄),
    mul_lt_mul_of_pos_right hz (mul_pos (mul_pos ht ha) h₄),
    mul_lt_mul_of_pos_right hw (mul_pos (add_pos (mul_pos hc hk) (mul_pos hb ht)) hd)]

theorem unmix (h₁ : s < u) (h₂ : u < v) (ht : 0 < T)
    (hm : w * K < P * ((s - r) * T))
    (hg : (v - u) * (s - r) * P / (u - s) < (u - r) * z - (v - r) * w) :
    (v - u) * w * K < ((u - r) * z - (v - r) * w) * ((u - s) * T) := by
  have he := (div_lt_iff₀ (sub_pos.mpr h₁)).mp hg
  linarith only [mul_lt_mul_of_pos_right he ht,mul_lt_mul_of_pos_left hm (sub_pos.mpr h₂)]

end
end SPR.N9.SplitGain

