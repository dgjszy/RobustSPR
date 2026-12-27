import SPR.N9.Shoulder.Source

/-!
# Charging the translated constant to the late value
-/

namespace SPR.N9.Shoulder

noncomputable section


namespace Source

variable (R : Source)

theorem rough : R.N ≤ (2 + R.x / R.f + R.x / R.g) * (R.N - R.x) := by
  have hp := R.xp
  have hx : 0 < 1 / R.x := one_div_pos.mpr hp
  have hh : R.G * R.X ≤ R.x * R.Y * (1 + (1 / R.x) * R.s) := by
    rw [show R.x * R.Y * (1 + (1 / R.x) * R.s) = R.G * R.Y by unfold s; field_simp; ring]
    exact mul_le_mul_of_nonneg_left R.finish (hp.trans R.xG).le
  have hl := gap_bound R.ap R.bp hx (le_refl 0) R.sp (R.bound hh hx)
  simp only [slope, mul_zero, zero_pow (by decide : 2 ≠ 0),add_zero,sub_zero] at hl
  have ht := mul_lt_mul_of_pos_left hl hp
  rw [show R.x * ((R.N - R.x) * (R.a + R.b + 1 / R.x)) =
      (R.N - R.x) * (R.x / R.g + R.x / R.f + 1) by unfold a b; field_simp] at ht
  linarith only [ht]

theorem expense : R.w ≤ R.C * height (R.x - R.f) (R.f - R.g) * R.N := by
  have hh := R.du
  have hi := R.uv
  have ht := early R.dp hh (sub_nonneg.mpr hi.le)
  rw [show R.u + (R.v - R.u)=R.v by ring] at ht
  rw [show R.x - R.f=R.u by unfold f; ring,show R.f - R.g=R.v - R.u by unfold f g; ring]
  have hc := R.cp
  have he := R.dξ
  have hd := R.dp
  have hb := R.dξ.trans (R.ξu.trans R.uβ)
  have hn := hb.trans (R.xb.trans R.xN)
  have hm := R.xp.trans R.xN
  apply R.first.trans
  calc
    _ ≤ R.C * R.δ * (R.u - R.δ) * (R.v - R.δ) * R.N := by
      have hv := hh.trans hi
      have := R.ξu
      have := R.βv
      gcongr
      linarith only [hd]
    _ = R.C * (R.δ * (R.u - R.δ) * (R.v - R.δ)) * R.N := by ring
    _ ≤ _ := by gcongr

theorem cheap : R.w * length R.f R.g ≤ R.x * R.X := by
  have hp := R.xp
  have hx := R.positive
  by_cases hl : R.x ≤ length R.f R.g
  · have hr := reserve R.gp R.gf R.fx hl
    have hc := R.cp
    have hm := height_pos (sub_pos.mpr R.fx) (sub_nonneg.mpr R.gf.le)
    have hn := sub_pos.mpr R.xN
    have ht := R.lp
    have h₁ := mul_le_mul_of_nonneg_right
      (R.expense.trans (mul_le_mul_of_nonneg_left R.rough (mul_pos hc hm).le)) ht.le
    have h₂ := mul_lt_mul_of_pos_left hr (mul_pos hc hn)
    have h₃ : R.C * R.f * R.g ≤ R.scale := by
      have hf := R.fp
      have hg := R.gp
      have he : R.f ≤ R.x - R.ξ := sub_le_sub_left R.ξu.le _
      have hb : R.g ≤ R.x - R.β := sub_le_sub_left R.βv.le _
      have := R.xe
      unfold scale
      gcongr
    have h₄ := mul_le_mul_of_nonneg_right h₃ (mul_pos (sq_pos_of_pos hp) hn).le
    linarith only [h₁,h₂,h₄,mul_lt_mul_of_pos_left R.cost hp]
  · exact (mul_le_mul_of_nonneg_right R.start R.lp.le).trans
      (by rw [mul_comm R.x]; exact mul_le_mul_of_nonneg_left (le_of_not_ge hl) hx.le)

theorem rate : R.w ≤ R.x * R.Y * R.c := by
  rw [c,mul_one_div,le_div_iff₀ R.lp]
  exact R.cheap.trans (mul_le_mul_of_nonneg_left R.finish R.xp.le)

theorem control :
    1 < (R.N - R.h) * slope R.a R.b R.c (R.h - R.x) := by
  have hh : R.G * R.X ≤ R.x * R.Y * (1 + R.c * R.s) := by
    have ht := mul_le_mul_of_nonneg_left R.rate R.sp.le
    unfold s at *
    linarith only [R.chord,ht]
  have hl := gap_bound R.ap R.bp R.kp (sub_nonneg.mpr R.xh.le)
    (sub_lt_sub_right R.hG _) (R.bound hh R.kp)
  rwa [show R.N - R.x - (R.h - R.x)=R.N - R.h by ring] at hl

end Source
end
end SPR.N9.Shoulder

