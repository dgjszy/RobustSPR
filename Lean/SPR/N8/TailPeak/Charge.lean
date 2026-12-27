import SPR.N8.TailPeak.Bend

/-!
# Charging a positive second derivative against the first derivative
-/

namespace SPR.N8.TailPeak

open Polynomial

noncomputable section

open Five

namespace Point

variable (P : Point)

def charge (m : ℝ) := P.G+(m-1-P.e)+P.ℓ

theorem v_eq (m : ℝ) :
    P.V m = (m - 1 - P.e) * (m - P.e + 2 * P.ℓ) - P.e * (P.e + 2 * P.A - 1) := by
  unfold V
  ring

theorem v_bound {m : ℝ} (hm : P.e < m - 1) :
    P.V m < (m - P.e + 2 * P.ℓ) * P.charge m := by
  rw [P.v_eq,charge]
  have hl := mul_pos (show 0 < m-P.e+2*P.ℓ by linarith only [hm,P.ℓp])
    (add_pos P.gp' P.ℓp)
  linarith only [hl,mul_pos P.ep (show 0 < P.e+2*P.A-1 by linarith only [P.ep,P.Ap])]

theorem changeBound {m : ℝ} :
    P.bend m + (2 * (m - P.e + P.ℓ)) * (P.charge m - P.cost m) ≤ P.V m := by
  rw [← P.cap_full]
  have hh := P.cap_bend m
  unfold cap at hh
  unfold charge cost pace cap e
  linarith only [hh,mul_pos (sub_pos.mpr P.BA) P.gap_p]

theorem pay {m : ℝ} (hm : P.e < m - 1) :
    P.bend m * P.charge m ≤ P.V m * P.cost m := by
  have hp : 0 < P.charge m := by unfold charge; linarith only [P.gp',hm,P.ℓp]
  have hh : 0 < P.charge m-P.cost m := by
    unfold charge cost pace e
    linarith only [P.gap_b,P.BA]
  have ht : P.V m < 2*(m-P.e+P.ℓ)*P.charge m := by
    linarith only [P.v_bound hm,mul_pos (show 0 < m-P.e by linarith only [hm]) hp]
  linarith only [mul_le_mul_of_nonneg_right (P.changeBound (m := m)) hp.le,
    mul_lt_mul_of_pos_right ht hh]

end Point

end
end SPR.N8.TailPeak
