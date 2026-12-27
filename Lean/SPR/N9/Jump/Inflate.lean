import SPR.N9.Jump.Pair
import SPR.N9.Plane.Other

/-!
# Use one increase of the allowance in all three comparisons
-/
namespace SPR.N9.Plane.Data
noncomputable section

open Jump
variable (P : Data)

def extraL := 1 - 2 * P.h + P.b * P.h
def z₂ := P.firstZ P.extraL

theorem extra_one : P.extraL ≤ 1 := by
  unfold extraL
  linarith only [P.hp,mul_lt_of_lt_one_left P.hp P.b1]

structure JumpTests : Prop where
  zpos : 0 < P.z₂
  rise : P.rising P.z₂ (fun x => (P.h - x) * P.wave x)
  gain : P.gainNeed P.extraL < P.Y * P.gainBase
  angle : P.angular 1 * (P.p + P.t) * P.barrier P.extraL < P.bump P.extraL

namespace Tests
variable {P} (g : P.Tests)
include g

theorem ell_extra (h : P.h ≤ 1 / 2) : P.ell < P.extraL := by
  rw [P.ell_eq h,P.relation,extraL]
  exact add_lt_add_right ((mul_lt_of_lt_one_left P.ap P.k1).trans g.small) _

theorem z₂_lt (h : P.h ≤ 1 / 2) : P.z₂ < P.z := by
  apply lt_trans _ (P.z₁_lower.trans_le g.big_gap.low)
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (sub_lt_sub_left (g.ell_extra h) _)
    P.pp) (add_pos (mul_pos (by norm_num) P.pp) P.bp)

theorem inflate (h : P.h ≤ 1 / 2) (hp : 3 / 2 ≤ P.p) : P.JumpTests := by
  have he := g.ell_extra h
  have hz : 0 < P.z₂ := P.firstZ_pos hp P.extra_one
  refine ⟨hz,g.wave_rise (g.z₂_lt h) (add_pos hz P.bp).le,?_,?_⟩
  · apply lt_trans _ (g.paid_gain h hp)
    exact mul_lt_mul_of_pos_left (sub_lt_sub_left he _) (by linarith only [P.pp])
  have hu := P.barrier_pos hp P.extra_one
  have hv := P.barrier_pos hp P.ell_one
  have hf : P.bump P.ell < P.bump P.extraL :=
    mul_lt_mul_of_pos_left (add_lt_add_right (add_lt_add_right he _) _)
      (by linarith only [hp])
  have hd : P.barrier P.extraL < P.barrier P.ell :=
    mul_lt_mul_of_pos_left (sub_lt_sub_left (mul_lt_mul_of_pos_left he P.pp) _) (by norm_num)
  have hb := mul_lt_mul hf hd.le hu (P.bump_pos hp (P.ell0.trans he.le)).le
  apply lt_of_mul_lt_mul_right _ hv.le
  linarith only [mul_lt_mul_of_pos_right (g.paid_angle h hp) hu,hb]
end Tests
end
end SPR.N9.Plane.Data
