import SPR.N9.Middle.Normalize

/-!
# Divided difference of the actual cubic price factor
-/
namespace SPR.N9.Plane.Data
noncomputable section

open Middle
variable (P : Data)

def mDen := Middle.den P.x P.mB P.mU P.mM
def mQuot := Middle.quotient P.x P.mB P.mU P.mM

theorem mDen_pos : 0 < P.mDen := by
  have hx := P.xp
  have hb := P.mBp
  have hu := P.mUp
  have hm := P.mMp
  norm_num only [mDen,Middle.den,Cross.Cone.N,Nat.cast_one]
  positivity

theorem mNum : Middle.num P.x P.mB P.mU P.mM = P.factor3 * P.mDen := by
  have hp := P.pp
  have hb := P.bp
  have hm := P.mp
  have hh := P.hp
  have hq := P.qp
  norm_num only [mDen,Middle.den,Middle.num,Cross.Cone.N,Nat.cast_one,
    mul_comm P.mM P.mB,P.mBM]
  rw [x,mU,mB,factor3,pi,pi]
  field_simp

private theorem telescoping (x B u m : ℝ) :
    (1 - x) * Middle.quotient x B u m = Middle.den x B u m - Middle.num x B u m := by
  norm_num only [Middle.quotient,Middle.den,Middle.num,Cross.Cone.N,Nat.cast_one]
  generalize hl : u + m * B * x = L
  generalize hm : u + m * B = M
  have he : M - L = (1 - x) * (m * B) := by rw [← hl,← hm]; ring
  linear_combination x * (x + u) * (x * B + u) * (M ^ 2 + M * L + L ^ 2) * he

theorem mQuot_id : (1 - P.x) * P.mQuot = (1 - P.factor3) * P.mDen := by
  rw [mQuot,telescoping,P.mNum,sub_mul,one_mul]
  rfl

theorem mQuot_pos : 0 < P.mQuot := by
  have he := mul_pos (sub_pos.mpr (P.bound3.trans_lt P.w1)) P.mDen_pos
  rw [← P.mQuot_id] at he
  exact pos_of_mul_pos_right he (sub_pos.mpr P.x1).le

theorem mDiv : (1 - P.x) / (1 - P.factor3) * P.mQuot = P.mDen := by
  rw [div_mul_eq_mul_div,P.mQuot_id,mul_div_cancel_left₀ _
    (sub_pos.mpr (P.bound3.trans_lt P.w1)).ne']

end
end SPR.N9.Plane.Data
