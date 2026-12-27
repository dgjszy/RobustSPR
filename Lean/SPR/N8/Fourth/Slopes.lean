import SPR.N8.Fourth.Gain

/-!
# Lower and upper bounds for the two derivative readings
-/

namespace SPR.N8.Fourth

open Polynomial

noncomputable section

variable {u v r : ℝ}

theorem plus_of (hr : 0 < r) (hu : 0 < u) (he : r * u = v) :
    plus r = v / (v + u) := by
  subst v
  unfold plus
  field_simp
  ring

theorem debt_of (hu : 0 < u) (he : r * u = v) (ht : r < 1) :
    debt r = v / (u - v) := by
  have hp := sub_pos.mpr ht
  rw [← he,show u-r*u = (1-r)*u by ring,debt]
  field_simp

namespace Window

variable (F : Window)

theorem above {z : ℝ} (hp : 0 < z) (hd : z < F.D) :
    z * value F.A F.B F.D F.Z F.J z <
      2 * z / (z + F.A) + 2 * z / (z + F.B) - 1 + z / (F.D - z) - 2 * debt z := by
  have h₁ := (hd.trans F.dt).trans F.tz
  have ht : 1/(F.J-z) ≤ 1/(F.Z-z) :=
    one_div_le_one_div_of_le (sub_pos.mpr h₁) (sub_le_sub_right F.zj.le _)
  have hh := mul_le_mul_of_nonneg_left ht hp.le
  have hg := div_pos hp (sub_pos.mpr h₁)
  have hz := div_self hp.ne'
  unfold value debt
  linear_combination hh+hg-hz

theorem below {z : ℝ} (hp : 0 < z) (hd : z < F.D) :
    2 * z / (z + F.B) - 1 + z / (F.D - z) - 4 * debt z <
      z * value F.A F.B F.D F.Z F.J z := by
  have h₁ := hd.trans F.dt
  have ht := one_div_le_one_div_of_le (sub_pos.mpr h₁) (sub_le_sub_right F.tz.le z)
  have hh := mul_le_mul_of_nonneg_left ht hp.le
  have hg := div_pos hp (sub_pos.mpr (h₁.trans (F.tz.trans F.zj)))
  have he := div_pos hp (add_pos hp F.ap)
  have hz := div_self hp.ne'
  unfold value debt
  linear_combination 2*hh+hg+2*he+hz

theorem early :
    F.U / (F.U + F.A) < F.t / (F.k + F.t) := by
  rw [div_lt_div_iff₀ (add_pos F.up F.ap) (add_pos F.kp F.tp)]
  have h₁ := mul_lt_mul_of_pos_left F.basic F.tp
  have h₂ : F.t*F.r*F.V = F.U := F.xv
  linarith only [h₁,congrArg (fun x => F.k*x) h₂]

theorem H :
    1 + 2 * debt F.U < 2 * F.t / (F.k + F.t) + 2 * plus F.r + debt F.z := by
  have h := (mul_pos F.up F.hp).trans (F.above F.up F.ud)
  rw [plus_of F.rp F.bp F.rb,debt_of F.dp F.zd F.zt]
  linear_combination h+2*F.early

theorem V_test :
    1 + debt F.y < 4 * F.G / (F.G + F.m) + 2 * plus F.t + 4 * debt F.V := by
  have h := (F.below F.vp F.vd).trans_le (mul_le_mul_of_nonneg_left F.cap F.vp.le)
  rw [plus_of F.tp F.vp F.tv,add_comm F.B,debt_of F.dp F.yd F.yt,add_comm F.G]
  have he : F.V/(F.V+F.B)+F.B/(F.V+F.B) = 1 := by
    rw [← add_div,div_self (add_pos F.vp F.bp).ne']
  linear_combination h + 4*F.budget - 2*he

end Window

end
end SPR.N8.Fourth
