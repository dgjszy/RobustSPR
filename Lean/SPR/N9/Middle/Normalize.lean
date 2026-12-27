import SPR.N9.Middle.Choose

/-!
# Normalize both inequalities with one distance and one common line
-/
namespace SPR.N9.Plane.Data
noncomputable section

open Middle
variable (P : Data)

def mz (R : ℝ) := P.mZ R / P.q
def mc (R : ℝ) := P.mC R / P.q
def ml (l : Bool) := if l then P.mU else 0
def my := P.mM * P.mR ^ 2
def mA := P.h * P.proj (Real.sqrt P.μ)

theorem ml_eq (l : Bool) : P.ml l = P.mLeft l / P.q := by
  cases l <;> simp [ml,mLeft,mU]

theorem mc_eq (R : ℝ) : P.mc R = P.x + (1 - P.x) * (P.mz R + P.mU) / (1 + P.mU) := by
  have hq := P.qp
  have hb := P.bp
  rw [mc,mC,lineC,lineRate,x,mz,mU]
  field_simp

theorem mCost {n d T R : ℝ} (w : P.Window n d T) (hz : 0 < P.mZ R) {l : Bool}
    (hc : P.cheap P.factor3 (P.mLeft l) (P.mZ R) (P.mC R)) :
    P.mG T * d * (P.mz R + P.ml l) * (P.x + P.ml l + (1 - P.x) / (1 - P.factor3)) <
      n * P.my * (P.x + P.ml l) * (P.mc R + P.ml l) := by
  have hf := P.bound3.trans_lt P.w1
  have hw := sub_pos.mpr hf
  have hn := w.np
  have hh := P.hp
  have hq := P.qp
  have hl : 0 ≤ P.mLeft l := by
    unfold mLeft
    split
    · exact P.bp.le
    exact le_rfl
  have ht : 0 < P.limit P.factor3 := add_pos P.pp (div_pos (sub_pos.mpr P.pq) hw)
  have he := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (P.mG_mono w.one)
    (add_pos_of_pos_of_nonneg hz hl).le) (add_pos_of_pos_of_nonneg ht hl).le
  have hi := mul_lt_mul_of_pos_left (he.trans_lt hc) (mul_pos hn hh)
  have hs : n * P.h * (P.mG T / T) = P.mG T * d := by
    rw [mul_comm n,← w.eq]
    have hp := w.span.pos
    field_simp
  have ha : P.x + P.ml l + (1 - P.x) / (1 - P.factor3) =
      (P.limit P.factor3 + P.mLeft l) / P.q := by
    rw [P.ml_eq,x,limit]
    field_simp
    ring
  rw [ha,P.ml_eq,mz,mc,x,my,P.mY,← hs,← add_div,← add_div,← add_div]
  simp only [div_eq_mul_inv] at hi ⊢
  linarith only [mul_lt_mul_of_pos_right hi (pow_pos (inv_pos.mpr hq) 2)]

theorem Ridge.mAngle {P : Data} (g : P.Ridge) {R : ℝ} (h : P.Span R)
    (hz : P.mZ R ≤ P.quietZ P.Y) :
    P.mA * (P.mB * P.mc R + P.mU) * (P.mz R + P.mU) <
      P.mU * (P.mc R - P.mz R) := by
  have ht := g.inner_angle g.gain_lt (g.mZ_pos h).le (g.mGap hz)
  have hq := P.qp
  have hh := P.hp
  rw [mA,mB,mU,mc,mz]
  field_simp
  linarith only [ht,mul_lt_mul_of_pos_left ht P.bp]

end
end SPR.N9.Plane.Data
