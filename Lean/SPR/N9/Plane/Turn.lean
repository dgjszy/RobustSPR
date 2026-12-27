import SPR.N9.Plane.Tilt

/-!
# A square controls both orientations of the secant
-/
namespace SPR.N9.Plane
noncomputable section

namespace Data
variable (P : Data)

def R (m x : ℝ) := (1 - m ^ 2 * x) / (1 - m * P.ρ * x) ^ 2

def factor (m x : ℝ) :=
  x * (1 - P.k * m ^ 2 * x) / ((x - P.a) * (1 - m * P.ρ * x) ^ 2)

namespace Range
variable {P} {m : ℝ} (h : P.Range m)
include h

theorem turn : P.good (P.tilt m) := by
  have hp (x : ℝ) (hx : 0 < x) (hx' : x < 1) :=
    mul_pos (P.double hx hx' (sq_nonneg _) h.sq1) (single hx hx' P.m1.le)
  apply P.good_of_cross (f := fun x => (1 - m ^ 2 * x) * (1 - P.k * P.μ * x))
    (g := fun x => (1 - P.k * m ^ 2 * x) * (1 - P.μ * x))
    (hp P.b P.bp P.b1) (hp P.t P.tp P.t1)
  have ha := (mul_le_of_le_one_left P.mp.le P.k1.le).trans_lt P.m1
  have hb := (mul_le_of_le_one_right (mul_pos P.kp P.mp).le h.sq1).trans ha.le
  have hc := mul_pos (mul_pos P.kp P.mp) (pow_pos h.mpos 2)
  have he := (mul_le_of_le_one_right hc.le P.b1.le).trans hb
  have hl := single P.tp P.t1 he
  linarith only [mul_nonneg (sq_nonneg (P.t - P.b)) (mul_nonneg (sub_pos.mpr P.k1).le
    (mul_nonneg (sub_nonneg.mpr h.low) hl.le))]

theorem root (g : P.Tests) {x : ℝ} (hx : 0 < x) (hu : x < 1) :
    0 < 1 - m * P.ρ * x :=
  single hx hu ((mul_le_of_le_one_left P.rhop.le h.m1).trans g.rho1.le)

theorem factor_pos (g : P.Tests) {x : ℝ} (hx : P.a < x) (hu : x < 1) :
    0 < P.factor m x := by
  have hp := P.ap.trans hx
  exact div_pos (mul_pos hp (P.double hp hu (sq_nonneg _) h.sq1))
    (mul_pos (sub_pos.mpr hx) (pow_pos (h.root g hp hu) 2))

theorem factor_eq (g : P.Tests) {x : ℝ} (hx : P.a < x) (hu : x < 1) :
    P.R m x = P.factor m x * P.price m x := by
  have hp := P.ap.trans hx
  have hb := sub_pos.mpr hx
  have hd := P.double hp hu (sq_nonneg _) h.sq1
  have hr := h.root g hp hu
  rw [R,factor,price]
  rw [show 1 - P.a / x = (x - P.a) / x by rw [sub_div,div_self hp.ne'],
    div_mul_div_comm,div_mul_div_comm,div_eq_div_iff (pow_pos hr 2).ne'
      (mul_pos (mul_pos hb (pow_pos hr 2)) (mul_pos hd hp)).ne']
  ring

end Range

end Data

end
end SPR.N9.Plane
