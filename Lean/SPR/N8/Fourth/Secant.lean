import SPR.N8.Fourth.Slopes
import SPR.N8.Fourth.Difference

/-!
# Eliminating the unbounded location A from the secant test
-/

namespace SPR.N8.Fourth

open Polynomial

noncomputable section

namespace Window

variable (F : Window)

theorem late :
    F.V / (F.V + F.A) ≤ 1 / (1 + F.a) := by
  rw [div_le_div_iff₀ (add_pos F.vp F.ap) (add_pos one_pos F.a_pos)]
  have h : F.a*F.V < F.A := F.basic
  linarith only [h]

theorem first :
    left F.U F.V F.A < F.t / (F.k + F.t) * (1 / (1 + F.a)) := by
  rw [left,mul_div_mul_comm]
  exact (mul_lt_mul_of_pos_right F.early (div_pos F.vp (add_pos F.vp F.ap))).trans_le
    (mul_le_mul_of_nonneg_left F.late (div_pos F.tp (add_pos F.kp F.tp)).le)

theorem second : left F.U F.V F.B = plus F.r * (1 / (1 + F.t)) := by
  rw [left,mul_div_mul_comm,plus_of F.rp F.bp F.rb]
  congr 1
  rw [div_eq_div_iff (add_pos F.vp F.bp).ne' (add_pos one_pos F.tp).ne']
  linarith only [F.tv]

theorem C_test :
    1 + debt F.z * debt F.y <
      2 * F.t / (F.k + F.t) / (1 + F.a) + 2 * plus F.r / (1 + F.t) + 4 * debt F.U * debt F.V := by
  have he := F.diff
  rw [F.second] at he
  rw [debt_of F.dp F.zd F.zt,debt_of F.dp F.yd F.yt,debt,debt]
  unfold right at he
  simp only [mul_div_mul_comm] at he
  linear_combination he + 2*F.first

end Window

end
end SPR.N8.Fourth
