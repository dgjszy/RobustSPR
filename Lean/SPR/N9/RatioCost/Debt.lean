import SPR.N9.RatioCost.Common

/-!
# An affine-covariant cost written as one reciprocal secant
-/
namespace SPR.N9.RatioCost
noncomputable section

/-- The denominator of the last divided difference, after changing coordinates. -/
def debt (B H δ x : ℝ) := (x + δ)^4 / ((x - 1) * (x - B) * (x - H)) - x
def fee (B H δ X E V : ℝ) := X - V +
  (debt B H δ X + V) * (E - X) / (debt B H δ X - debt B H δ E)

namespace Cap
variable (P : Cap)
def low := (P.X - 1) / P.b
def high := (P.Y - 1) / P.p

theorem delta :
    (P.high - P.low) * P.b * P.p = P.m * (P.Y - P.X) := by
  have hb := P.bp
  have hp := hb.trans P.lt
  have hh := P.inc
  unfold high low m
  field_simp
  ring

theorem ordered : P.low < P.high := by
  have h := mul_pos P.pos P.inc
  rw [← P.delta] at h
  exact sub_pos.mp (pos_of_mul_pos_left (pos_of_mul_pos_left h (P.bp.trans P.lt).le) P.bp.le)

theorem equation (v : ℝ) :
    P.cost v = P.p⁻¹ - v +
      (P.high + v) * (P.b⁻¹ - P.p⁻¹) / (P.high - P.low) := by
  have hb := P.bp
  have hp := hb.trans P.lt
  have hh := P.inc
  have hm := P.pos
  have hd := sub_pos.mpr P.ordered
  rw [cost,div_eq_iff hm.ne',add_mul,div_mul_eq_mul_div,← sub_eq_iff_eq_add',
    eq_div_iff hd.ne']
  unfold high low m e
  field_simp
  ring
end Cap

namespace Chart
variable (C : Chart) {B H x : ℝ}

theorem invmodel (hx : 0 < x) (hx' : x < 1) (hb : B ≤ 1) (hh : H ≤ 1) :
    (C.model B H x - 1) / x = debt B H C.δ x⁻¹ := by
  have h₁ := sub_pos.mpr hx'
  have h₂ := pos hb hx hx'
  have h₃ := pos hh hx hx'
  have h (a : ℝ) : x⁻¹ - a = line a x / x := by
    rw [line,sub_div,mul_div_cancel_right₀ _ hx.ne',one_div]
  unfold debt model term prod rise
  rw [h B,h H,h 1,show line 1 x = 1 - x by rw [line,one_mul]]
  field_simp

theorem debt_eq (hb : 0 ≤ B) (hb' : B ≤ 1) (hh : 0 ≤ H) (hh' : H ≤ 1) (v : ℝ) :
    (C.cap hb hb' hh hh').cost v = fee B H C.δ C.p⁻¹ C.b⁻¹ v := by
  rw [Cap.equation,fee,← C.invmodel C.bp C.b1 hb' hh',← C.invmodel C.pp C.p1 hb' hh']
  rfl
end Chart

end
end SPR.N9.RatioCost
