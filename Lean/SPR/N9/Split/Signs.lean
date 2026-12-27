import SPR.N9.Split.Divide

/-!
# Strict margins from ordinary widths even when an outer coefficient vanishes
-/

namespace SPR.N9.Split

noncomputable section

namespace Scale

variable (S : Scale)

theorem yu : S.y < 1 := S.yx.trans S.lt
theorem zu : S.z < 1 := S.zy.trans S.yu

theorem Bpos : 0 < S.B := mul_pos (sub_pos.mpr S.yx) (sub_pos.mpr (S.zy.trans S.yx))
theorem Ppos : 0 < S.P := mul_pos (sub_pos.mpr S.yu) (sub_pos.mpr S.zu)
theorem Dpos : 0 < S.D := by unfold D; linarith only [S.yx,S.zu]

theorem d_bound : S.L.a * (1 - S.y) < S.d := by
  have h := mul_lt_of_lt_one_right S.zz S.L.small
  unfold d
  linarith only [h,S.zu]

theorem dpos : 0 < S.d :=
  lt_of_le_of_lt (mul_nonneg S.L.nonneg (sub_nonneg.mpr S.yu.le)) S.d_bound

theorem mpos : 0 < S.m := by
  have h₁ := mul_lt_mul_of_pos_right S.d_bound (sub_pos.mpr S.zu)
  have h₂ := mul_lt_mul_of_pos_right (sub_pos.mpr S.yx) S.dpos
  unfold m P D
  linarith only [h₁,h₂]

namespace Positive

variable {S} (h : S.Positive)
include h

theorem Mpos : 0 < S.M := by
  have := S.yp
  have := S.zz
  unfold M
  exact add_pos_of_pos_of_nonneg
    (add_pos_of_nonneg_of_pos h.square (mul_pos (add_pos S.yp S.zz) h.linear))
    (mul_nonneg (by positivity) h.zero)

theorem Npos : 0 < S.N := by
  have := S.yp
  have := S.zz
  unfold N
  have hp := add_pos_of_pos_of_nonneg h.cube
    (mul_nonneg (add_pos S.yp S.zz).le h.square)
  exact add_pos_of_pos_of_nonneg (add_pos hp (mul_pos (by positivity) h.linear))
    (mul_nonneg (by positivity) h.zero)

theorem initial : S.B * S.d / S.m < S.T := by
  have he := h.Npos
  rw [S.third,R] at he
  rw [div_lt_iff₀ S.mpos,m]
  linarith only [he]

theorem Tpos : 0 < S.T :=
  (div_pos (mul_pos S.Bpos S.dpos) S.mpos).trans h.initial

theorem Rpos : 0 < S.R := by
  have he := h.Npos
  rw [S.third] at he
  exact pos_of_mul_pos_right
    (lt_of_le_of_lt (mul_nonneg (mul_nonneg S.L.nonneg S.Ppos.le) h.Tpos.le)
      (sub_pos.mp he)) S.dpos.le

theorem Tlt : S.T < S.p - 1 := by
  rw [← sub_pos,S.second]
  exact add_pos_of_pos_of_nonneg h.Mpos (mul_nonneg S.L.nonneg h.Rpos.le)

theorem p1 : 1 < S.p := sub_pos.mp (h.Tpos.trans h.Tlt)

theorem price : S.p * (S.L.r + S.L.s - S.L.a) < 1 := by
  rw [← sub_pos,S.low]
  exact add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg h.linear (mul_nonneg (add_pos S.yp S.zz).le h.zero))
    (mul_nonneg S.L.nonneg (sub_nonneg.mpr h.Tlt.le))

end Positive

end Scale
end
end SPR.N9.Split

