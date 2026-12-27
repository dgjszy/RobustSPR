import SPR.N9.Projection.Cases

/-!
# A two-point identity works on both sides of M(q) = 1
-/
namespace SPR.N9.Plane.Data
noncomputable section

open Projection
variable (P : Data)

def allowance (x : ℝ) := (x + P.h) * (P.M x - 1)
def toll (y : ℝ) := (1 + P.q) * (P.q + P.b * P.h * y) / (P.q + P.h) ^ 2

theorem toll_eq : P.toll P.Y = P.M P.q := by rw [toll,P.gain_product,M]

theorem toll_inc {a b : ℝ} (h : a < b) : P.toll a < P.toll b :=
  div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (add_lt_add_right
    (mul_lt_mul_of_pos_left h (mul_pos P.bp P.hp)) _) (add_pos one_pos P.qp))
    (pow_pos (add_pos P.qp P.hp) 2)

theorem allowance_eq {x : ℝ} (hx : 0 < x) :
    P.allowance x = 1 - 2 * P.h + P.k * P.a - (1 - P.h) * (P.h - P.k * P.a) / (x + P.h) := by
  have he := add_pos hx P.hp
  rw [allowance,M]
  field_simp
  ring

theorem allowance_lt {x : ℝ} (hx : 0 < x) (hu : x < P.q) :
    P.allowance x < P.allowance P.q := by
  rw [P.allowance_eq hx,P.allowance_eq P.qp]
  have hd := (mul_lt_of_lt_one_left P.ap P.k1).trans (P.ab.trans P.bh)
  exact sub_lt_sub_left (div_lt_div_of_pos_left
    (mul_pos (sub_pos.mpr P.h1) (sub_pos.mpr hd)) (add_pos hx P.hp)
    (add_lt_add_left hu P.h)) _

theorem toll_lt (hq : P.M P.q ≤ 1) {x : ℝ} (hx : 0 < x) (hu : x < P.q) :
    P.M x < P.M P.q := by
  have he := P.allowance_lt hx hu
  apply lt_of_mul_lt_mul_left _ (add_pos hx P.hp).le
  unfold allowance at he
  linarith only [he,mul_nonneg (sub_pos.mpr hu).le (sub_nonneg.mpr hq)]

theorem late_bound {m : ℝ} (hm : P.M P.v ≤ m) :
    (P.v - P.c) * (P.v + P.b) * P.M P.v ≤ (P.v - P.c) * (P.v + P.b) * m :=
  mul_le_mul_of_nonneg_left hm (mul_pos (sub_pos.mpr P.cv) (add_pos P.vp P.bp)).le

theorem later {a b : ℝ} (ha : P.p < a) (hb : a < P.q) (hh : 0 < b) :
    (a - P.p) / (a + b) < (P.q - P.p) / (P.q + b) := by
  rw [div_lt_div_iff₀ (add_pos (P.pp.trans ha) hh) (add_pos P.qp hh)]
  linarith only [mul_pos (add_pos P.pp hh) (sub_pos.mpr hb)]
end
end SPR.N9.Plane.Data
