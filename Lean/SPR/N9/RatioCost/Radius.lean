import SPR.N9.RatioCost.Grow
import SPR.N9.RatioCost.Model

/-!
# A six-step recurrence for the inverse quotient of the true model
-/
namespace SPR.N9.RatioCost
noncomputable section

namespace Finite
variable {x y z r s t a : ℝ}

theorem initial (hx : 0 < x) (h : x < y) (g : y < z) (hz : z < 1) :
    Chain x y z (1 - x) (1 - y) (1 - z) := by
  have one (u v : ℝ) (hu : 0 < u) (hv : u < v) (hw : v < 1) :
      Pair u v (1 - u) (1 - v) :=
    ⟨hu,hv,hw,sub_pos.mpr hw,sub_lt_sub_left hv _,by linarith⟩
  refine ⟨one x y hx h (g.trans hz),one y z (hx.trans h) g hz,?_⟩
  simp only [drop,sub_sub_sub_cancel_left,div_self (sub_pos.mpr g).ne',
    div_self (sub_pos.mpr h).ne',le_refl]

def radius (B H δ x : ℝ) : ℕ → ℝ
  | 0 => pole H x (pole B x (1 - x))
  | j + 1 => grow δ x (radius B H δ x j)

variable {B H δ : ℝ}
theorem chain_radius (hx : 0 < x) (h : x < y) (g : y < z) (hz : z < 1)
    (hb : 0 ≤ B) (hb' : B ≤ 1) (hh : 0 ≤ H) (hh' : H ≤ 1) (hd : 0 ≤ δ) (n : ℕ) :
    Chain x y z (radius B H δ x n) (radius B H δ y n) (radius B H δ z n) := by
  induction n with
  | zero => exact ((initial hx h g hz).add_pole hb hb').add_pole hh hh'
  | succ n ih => exact ih.add_growth hd

theorem grow_rel {f q : ℝ} (hx : 0 < x) (hr : 0 < r) (ha : 0 ≤ a)
    (h : (f - q) * r = x * q) :
    ((1 + a * x) * f - q) * grow a x r = x * q := by
  have hd := den ha (add_pos hx hr)
  unfold grow
  field_simp
  linear_combination (1 + a * x) * h

theorem pole_rel {q : ℝ} (hr : 0 < r) (ha : 0 ≤ a)
    (h : (1 - q) * r = x * q) :
    (1 - q * (1 - a * x)) * pole a x r = x * (q * (1 - a * x)) := by
  have hd := den ha hr
  unfold pole
  field_simp
  linear_combination (1 - a * x) * h

theorem radius_rel (hx : 0 < x) (hx' : x < 1) (hb : 0 ≤ B) (hb' : B ≤ 1)
    (hh : 0 ≤ H) (hh' : H ≤ 1) (hd : 0 ≤ δ) (n : ℕ) :
    0 < radius B H δ x n ∧
    ((1 + δ * x) ^ n - Chart.prod B H x) * radius B H δ x n = x * Chart.prod B H x := by
  induction n with
  | zero =>
    have hp := sub_pos.mpr hx'
    have hp' : 0 < pole B x (1 - x) :=
      div_pos (mul_pos (num hb' hx hx') hp) (den hb hp)
    refine ⟨div_pos (mul_pos (num hh' hx hx') hp') (den hh hp'),?_⟩
    rw [pow_zero]
    exact pole_rel hp' hh (pole_rel hp hb (by rw [sub_sub_cancel]))
  | succ n ih =>
    rw [radius,pow_succ']
    exact ⟨div_pos ih.1 (den hd (add_pos hx ih.1)),grow_rel hx ih.1 hd ih.2⟩

end Finite

end
end SPR.N9.RatioCost
