import SPR.N8.Raw11.Gain

/-!
# A reversed angular reading requires ξ strictly below c
-/

namespace SPR.N8.Data33

noncomputable section

namespace Valid

variable {B : Frame} (H : Valid B)

include H

theorem unordered (h : First B) :
    B.φ B.p < B.φ B.q ∨ B.φ B.y < B.φ B.q := by
  by_contra! he
  have hn := H.ny.trans (H.yj.trans H.jp)
  have hp := H.pN.trans (H.Nd.trans H.dq)
  have hs := H.ξi.trans (H.in'.trans hn)
  have ht : B.q / (B.q - B.ξ) ≤ B.p / (B.p - B.ξ) := by
    rw [div_le_div_iff₀ (sub_pos.mpr (hs.trans hp)) (sub_pos.mpr hs)]
    linarith only [mul_pos H.ξp (sub_pos.mpr hp)]
  have hv : B.turn B.ξ B.q ≤ B.turn B.ξ B.p :=
    mul_le_mul ht (sub_le_sub_right he.1 _)
      (sub_pos.mpr (H.φ_gt (H.An.trans (hn.trans hp)))).le
      (div_pos H.pp (sub_pos.mpr hs)).le
  have hg : B.G ≤ B.W B.ξ :=
    ((div_lt_one (H.W_pos H.ξi.le)).mp (H.initial_valid h).beta_lt).le
  exact ((H.tail_valid H.pivot_ξ).angular_long (H.angular_of_pairs he.1 he.2)).not_ge
    (H.force_short H.pivot_ξ hg hv).le

theorem angle_long (h : First B) (hc : B.c ≤ B.ξ) {t : ℝ}
    (hn : B.n ≤ t) (ht : t < B.q) : B.φ B.q ≤ B.φ t := by
  have hi := H.in'.trans_le hn
  have hs := H.si.trans hi
  have hd : B.cross - B.c < t - B.cross :=
    (sub_lt_sub_right H.cross_i _).trans ((H.small_distance h hc).trans
      (by linarith only [hn, H.cross_i]))
  have hd' : B.cross - B.ξ < B.q - B.cross :=
    (sub_le_sub_left hc B.cross).trans_lt (hd.trans (sub_lt_sub_right ht _))
  have hm := mul_lt_mul_of_pos hd hd' (sub_pos.mpr (H.cs.trans H.cross_gt))
    (sub_pos.mpr (H.cross_i.trans (hi.trans ht)))
  have hu : B.U B.q ≤ B.U t := by
    rw [H.unit_cross hs, H.unit_cross (hs.trans ht)]
    apply add_le_add_right
    rw [div_le_div_iff₀
      (mul_pos (sub_pos.mpr (H.cs.trans (hs.trans ht))) (sub_pos.mpr (H.xs.trans (hs.trans ht))))
      (mul_pos (sub_pos.mpr (H.cs.trans hs)) (sub_pos.mpr (H.xs.trans hs)))]
    linarith only [mul_pos (mul_pos H.Mpos (sub_pos.mpr ht)) (sub_pos.mpr hm)]
  have ha := H.An.trans_le hn
  exact mul_le_mul hu (H.phi_mono ha ht.le) (one_pos.trans (H.phi_gt (ha.trans ht))).le
    (H.Upos hs).le

/-- Equality of c and ξ is included in the monotone side. -/
theorem ξc (h : First B) : B.ξ < B.c := by
  by_contra! hc
  have hp := H.pN.trans (H.Nd.trans H.dq)
  have hy := H.yj.trans H.jp
  rcases H.unordered h with hu|hu
  · exact hu.not_ge (H.angle_long h hc (H.ny.trans hy).le hp)
  · exact hu.not_ge (H.angle_long h hc H.ny.le (hy.trans hp))

end Valid

end
end SPR.N8.Data33
