import SPR.N9.Plane.Rho

/-!
# Two-point order for replacing positive factors in either orientation
-/
namespace SPR.N9.Plane
noncomputable section

namespace Data
variable (P : Data)

/-- Multiplying a decreasing pair by f preserves strict decrease. -/
def good (f : ℝ → ℝ) := (P.t - P.b) * (f P.t - f P.b) ≤ 0

theorem times {f g : ℝ → ℝ} (h : P.falls f) (h₁ : 0 < f P.b)
    (h₂ : P.good g) (hp : 0 < g P.t) : P.falls (fun x => g x * f x) := by
  unfold good at h₂
  unfold falls at *
  linarith only [mul_lt_mul_of_pos_left h hp,mul_le_mul_of_nonneg_left h₂ h₁.le]

theorem swap {f g m : ℝ → ℝ} (h : P.falls f) (h₁ : 0 < f P.b)
    (h₂ : P.good m) (hp : 0 < m P.t) (hb : g P.b = m P.b * f P.b)
    (ht : g P.t = m P.t * f P.t) : P.falls g := by
  rw [falls,ht,hb]
  exact P.times h h₁ h₂ hp

theorem good_of_cross {f g : ℝ → ℝ} (hb : 0 < g P.b) (ht : 0 < g P.t)
    (h : (P.t - P.b) * (f P.t * g P.b - f P.b * g P.t) ≤ 0) :
    P.good (fun x => f x / g x) := by
  unfold good
  field_simp
  linarith only [h]

/-- The square root parameter m can be increased after eliminating k. -/
structure Range (m : ℝ) : Prop where
  mpos : 0 < m
  m1 : m ≤ 1
  low : P.μ ≤ m ^ 2

def tilt (m x : ℝ) := (1 - m ^ 2 * x) * (1 - P.k * P.μ * x) /
    ((1 - P.k * m ^ 2 * x) * (1 - P.μ * x))

def price (m x : ℝ) := (1 - m ^ 2 * x) / (1 - P.k * m ^ 2 * x) * (1 - P.a / x)

theorem single {x u : ℝ} (hx : 0 < x) (hu : x < 1) (hw : u ≤ 1) :
    0 < 1 - u * x := sub_pos.mpr ((mul_le_of_le_one_left hx.le hw).trans_lt hu)

theorem double {x u : ℝ} (hx : 0 < x) (hu : x < 1) (hp : 0 ≤ u) (hw : u ≤ 1) :
    0 < 1 - P.k * u * x := single hx hu ((mul_le_of_le_one_left hp P.k1.le).trans hw)

namespace Range
variable {P} {m : ℝ} (h : P.Range m)
include h

theorem sq1 : m ^ 2 ≤ 1 := by nlinarith only [h.mpos,h.m1]
theorem tilt_pos {x : ℝ} (hx : 0 < x) (hu : x < 1) : 0 < P.tilt m x :=
  div_pos (mul_pos (single hx hu h.sq1) (P.double hx hu P.mp.le P.m1.le))
    (mul_pos (P.double hx hu (sq_nonneg _) h.sq1) (single hx hu P.m1.le))

theorem change {x : ℝ} (hx : 0 < x) (hu : x < 1) :
    P.price m x = P.tilt m x * P.base x := by
  have ha := P.double hx hu P.mp.le P.m1.le
  have hb := single hx hu P.m1.le
  have hc := P.double hx hu (sq_nonneg _) h.sq1
  rw [price,tilt,base,← mul_assoc]
  congr 1
  rw [div_mul_div_comm,div_eq_div_iff hc.ne' (mul_pos (mul_pos hc hb) ha).ne']
  ring

end Range

end Data

end
end SPR.N9.Plane
