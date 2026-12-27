import SPR.N9.Raised.Close

/-!
# A quadratic height barrier replacing both derivative comparisons
-/
namespace SPR.N9.Plane.Data
noncomputable section

variable (P : Data)

def arch := P.b + P.h - P.b * P.h
def radius := Real.sqrt (P.b * P.h)

theorem arch_lt : P.arch < 1 := by
  unfold arch
  linarith only [mul_pos (sub_pos.mpr P.b1) (sub_pos.mpr P.h1)]
theorem arch_pos : 0 < P.arch := by
  unfold arch
  linarith only [P.hp,mul_pos P.bp (sub_pos.mpr P.h1)]
theorem radp : 0 < P.radius := Real.sqrt_pos.2 (mul_pos P.bp P.hp)
theorem rad_sq : P.radius ^ 2 = P.b * P.h := Real.sq_sqrt (mul_pos P.bp P.hp).le
theorem arch_ge : P.radius * (2 - P.h) < P.arch := by
  have he : P.b * (1 - P.h) ^ 2 < P.h :=
    (mul_lt_of_lt_one_right P.bp (pow_lt_one₀ (sub_pos.mpr P.h1).le
      (sub_lt_self _ P.hp) (by decide))).trans P.bh
  apply lt_of_pow_lt_pow_left₀ 2 P.arch_pos.le
  rw [mul_pow,P.rad_sq,arch]
  linarith only [mul_pos (sub_pos.mpr P.bh) (sub_pos.mpr he)]

namespace Ridge
variable {P} (g : P.Ridge)
include g

theorem angle_b : P.angleAt P.h * P.b < 1 := by
  by_contra! ht
  have hc := g.outer_angle P.zp.le P.same_gap
  have hh := mul_le_mul_of_nonneg_right ht (add_pos P.cp P.hp).le
  have ha := mul_pos (mul_pos (show 0 < P.angleAt P.h from
    pos_of_mul_pos_left (one_pos.trans_le ht) P.bp.le) (add_pos P.cp P.hp)) P.zp
  linarith only [hc,hh,ha,P.hp,P.zp]

theorem arch_sq : P.s ^ 2 * P.radius ^ 2 * ((1 - P.b) * (1 - P.h)) <
    (1 - P.s * P.arch) ^ 2 := by
  have he := g.angle_b
  have hi := sub_pos.mpr P.b1
  have hs := single P.hp P.h1 g.s1.le
  rw [angleAt,← P.ss,div_mul_eq_mul_div,div_lt_one (pow_pos hs 2)] at he
  field_simp at he
  rw [P.rad_sq,arch]
  linarith only [he]

theorem arch_bound : P.s * P.radius * (3 - 2 * P.h) < 1 := by
  have he := g.arch_sq
  have hu := sub_pos.mpr ((mul_lt_of_lt_one_left P.arch_pos g.s1).trans P.arch_lt)
  have hv := mul_pos (mul_pos (pow_pos P.sp 2) (pow_pos P.radp 2))
    (mul_pos (sub_pos.mpr P.bh) (sub_pos.mpr P.h1))
  have ht : P.s * P.radius * (1 - P.h) < 1 - P.s * P.arch := by
    apply lt_of_pow_lt_pow_left₀ 2 hu.le
    linarith only [hv,he]
  linarith only [ht,mul_lt_mul_of_pos_left P.arch_ge P.sp]
end Ridge
end
end SPR.N9.Plane.Data
