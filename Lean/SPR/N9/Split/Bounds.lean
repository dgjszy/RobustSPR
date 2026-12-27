import SPR.N9.Split.Signs

/-!
# Both strict square bounds, and the shared price in either orientation
-/

namespace SPR.N9.Split

noncomputable section

namespace Scale

variable (S : Scale)

theorem less : (S.x - S.y) ^ 2 / (1 + S.x - 2 * S.y) < S.B / S.D := by
  have hd : 0 < 1 + S.x - 2 * S.y := by linarith only [S.yu,S.yx]
  have hp := mul_pos (mul_pos (sub_pos.mpr S.yx) (sub_pos.mpr S.yu))
    (sub_pos.mpr S.zy)
  rw [div_lt_div_iff₀ hd S.Dpos,B,D]
  linarith only [hp]

namespace Positive

variable {S} (h : S.Positive)
include h

theorem square_gap : S.B / S.D < S.T := by
  rw [div_lt_iff₀ S.Dpos,mul_comm]
  exact sub_pos.mp h.Rpos

theorem gain_sharp : S.B * (S.d + S.L.a ^ 2 * S.P) / S.m < S.p - 1 := by
  rw [div_lt_iff₀ S.mpos,mul_comm (S.p - 1),S.eliminate]
  exact lt_add_of_lt_of_nonneg (lt_add_of_pos_right _ (mul_pos S.mpos h.Mpos))
    (mul_nonneg (add_nonneg zero_le_one (mul_nonneg S.L.nonneg S.Dpos.le)) h.Npos.le)

theorem square_price :
    S.B / S.D < S.p - 1 ∧
      1 + (S.x - S.y) ^ 2 / (1 + S.x - 2 * S.y) < S.p :=
  ⟨h.square_gap.trans h.Tlt,by linarith only [S.less,h.square_gap,h.Tlt]⟩

theorem first : 0 < S.L.gap ∧ S.x * S.L.gap < S.p - 1 := by
  have hp := h.reflect.Tpos
  have hm := h.reflect.Tlt
  rw [S.flip.ratio] at hp hm
  exact ⟨pos_of_mul_pos_right hp S.pos.le,hm⟩

theorem second : S.x * (S.L.r * S.L.s - S.L.a) <
    S.L.gap * (1 - S.x * (S.L.r + S.L.s)) := by
  have hp := h.reflect.Rpos
  rw [S.flip.expand_R] at hp
  exact sub_pos.mp (pos_of_mul_pos_right hp S.pos.le)

theorem pair_price : S.p * (S.L.r + S.L.s - S.L.a) < 1 ∧
    S.p * (S.H.r + S.H.s - S.H.a) < 1 := ⟨h.price,h.reflect.price⟩

theorem symmetric (u : Side) (hu : u = S.L ∨ u = S.H) :
    (S.p - 1) / S.p < u.gap ∧ u.gap < (S.p - 1) / S.x := by
  have ha : S.p * (u.r + u.s - u.a) < 1 ∧ S.x * u.gap < S.p - 1 := by
    rcases hu with rfl|rfl
    · exact ⟨h.price,h.first.2⟩
    exact ⟨h.reflect.price,S.ratio ▸ h.Tlt⟩
  rw [div_lt_iff₀ S.gain,lt_div_iff₀ S.pos,mul_comm u.gap S.x]
  refine ⟨?_,ha.2⟩
  unfold Side.gap
  linarith only [ha.1]

end Positive
end Scale
end
end SPR.N9.Split

