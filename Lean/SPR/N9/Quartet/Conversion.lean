import SPR.N9.Quartet.Rounded
import SPR.N9.Quartet.FirstClose

/-!
# Changes of units for the two gain inequalities
-/

namespace SPR.N9.Quartet

noncomputable section

namespace Model

variable (M : Model)


open Seal

def G := M.p * M.g
def Q := M.p * M.q
def Y := M.p * (M.q - M.g)
def l := M.p * M.a
def B := M.p + M.l
def d := M.l * M.J / 2
def t := (M.G - M.m - M.d) / 2
def U := M.p * M.Q * M.r / M.m

theorem Gp : 0 < M.G := mul_pos M.pp M.gp
theorem Qp : 0 < M.Q := mul_pos M.pp M.qp
theorem Yp : 0 < M.Y := mul_pos M.pp (sub_pos.mpr M.gq)
theorem lp : 0 < M.l := mul_pos M.pp M.ap
theorem dp : 0 < M.d := half_pos (mul_pos M.lp M.jp)

theorem step_t (h : M.z - M.g + 2 * M.T + M.a * M.J / 2 < 0) :
    M.p * M.T < M.t := by
  have hz : M.p * M.z = M.m := mul_div_cancel₀ _ M.pp.ne'
  unfold t G d l
  linarith only [hz,mul_neg_of_pos_of_neg M.pp h]

theorem scaled_growth (h : M.p * M.T < M.t) :
    M.m ^ 2 * M.G * (M.p + M.t) < M.t * (M.p + M.Q) := by
  have he : 0 < 1 + M.q - M.m ^ 2 * M.g := by
    apply pos_of_mul_pos_left _ M.tp.le
    linarith only [M.growth,mul_pos (sq_pos_of_pos M.mp) M.gp]
  unfold G Q
  linarith only [mul_lt_mul_of_pos_left M.growth (sq_pos_of_pos M.pp),
    mul_lt_mul_of_pos_right h (mul_pos M.pp he)]

theorem scaled_one (hm : M.m ≤ 2) : 8 * M.U * M.G < M.J * (8 + 17 * M.Q) := by
  have hm₀ := M.mp
  rw [←M.actual]
  unfold U Q G
  field_simp
  linarith only [mul_lt_mul_of_pos_right (M.raised hm) M.rp]

theorem scaled_two (h : M.p * M.T < M.t) : M.U < M.J + (M.p + M.t) * M.Q * M.Y := by
  have hm := M.mp
  have hp := M.pp
  have hq := M.qp
  have hv := M.joint
  have hd := sub_pos.mpr M.gq
  unfold U Q Y
  field_simp at hv ⊢
  linarith only [hv,mul_lt_mul_of_pos_right h
    (show 0 < M.m * M.p ^ 2 * M.q * (M.q - M.g) by positivity)]

end Model
end
end SPR.N9.Quartet

