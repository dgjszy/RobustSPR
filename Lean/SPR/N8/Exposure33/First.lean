import SPR.N8.Exposure33.Growth

/-!
# The divided contact at the first point
-/

namespace SPR.N8.Data33

noncomputable section

namespace Valid

variable {B : Frame} (H : Valid B)

include H

theorem zc : B.z < B.c := H.zρ.trans H.rc
theorem zs : B.z < B.s := H.zc.trans H.cs
theorem zi : B.z < B.i := H.zη.trans H.ηi
theorem zk : B.z < B.k := H.zi.trans H.ik
theorem zn : B.z < B.n := H.zi.trans H.in'
theorem zY : B.z < B.Y := H.zk.trans H.kY
theorem zπ : B.z < B.π := H.zξ.trans H.xp

theorem first_eq :
    B.G / B.W B.z * ((B.c - B.z) * (B.η - B.z)) =
      (B.r - B.z) * (B.s - B.z) *
        (B.θ * ((B.i - B.z) * (B.N - B.z)) / ((B.k - B.z) * (B.n - B.z))) := by
  have hd := sub_pos.mpr (H.zi.trans H.id')
  have hj := sub_pos.mpr (H.zi.trans H.ij)
  have hh := sub_pos.mpr (H.zi.trans H.ih)
  have hl := sub_pos.mpr (H.zi.trans H.il)
  have ho := sub_pos.mpr (H.zi.trans H.iO)
  have hy := sub_pos.mpr H.zY
  have hg := H.gp
  have hp := H.Gp
  have hN := sub_pos.mpr (H.zi.trans H.iN)
  have hn := sub_pos.mpr H.zn
  have hk := sub_pos.mpr H.zk
  have h := H.atZ
  unfold Frame.S Frame.X Frame.C Frame.L Frame.minus at h
  unfold Frame.θ Frame.W
  field_simp
  linarith only [h]

theorem first_factor :
    B.θ * ((B.i - B.z) * (B.N - B.z)) / ((B.k - B.z) * (B.n - B.z)) * (B.Y - B.z)
      < B.Y - B.z - B.shift := by
  rw [div_mul_eq_mul_div, div_lt_iff₀ (mul_pos (sub_pos.mpr H.zk) (sub_pos.mpr H.zn))]
  have h₀ := mul_lt_mul_of_pos_left
    (mul_lt_mul_of_pos_right (sub_lt_sub_right H.iA B.z) (sub_pos.mpr (H.zi.trans H.iN)))
    H.θpos
  have he := mul_lt_mul_of_pos_right (h₀.trans_le (H.pay_early H.z0 H.zξ))
    (sub_pos.mpr H.zY)
  linarith only [he, mul_pos (mul_pos H.shift_pos (sub_pos.mpr H.zn)) (sub_pos.mpr H.kY),
    mul_pos (mul_pos H.shift_pos (sub_pos.mpr (H.ξi.trans H.ik))) (sub_pos.mpr H.zY)]

theorem first_budget :
    B.G / B.W B.z * (B.Y - B.z) * ((B.c - B.z) * (B.η - B.z)) <
      (B.r - B.z) * (B.s - B.z) * (B.Y - B.z - B.shift) := by
  rw [mul_right_comm, H.first_eq, mul_assoc]
  exact mul_lt_mul_of_pos_left H.first_factor (mul_pos (sub_pos.mpr H.zr) (sub_pos.mpr H.zs))

theorem move_first {t : ℝ} (hz : B.z < t) (hi : t ≤ B.i) :
    B.G / B.W t * (B.Y - t) * ((B.c - B.z) * (B.η - B.z)) <
      (B.r - B.z) * (B.s - B.z) * (B.Y - B.z - B.shift) := by
  exact (mul_lt_mul_of_pos_right (H.G_step hz hi)
    (mul_pos (sub_pos.mpr H.zc) (sub_pos.mpr H.zη))).trans H.first_budget

end Valid

end
end SPR.N8.Data33
