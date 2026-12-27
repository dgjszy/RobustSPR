import SPR.N9.TripleLine.Column

/-!
# The second, complementary column

Normalize the coefficient of the linear polynomial using the weak
quartic and choose its constant to cancel the third coefficient. The
determinant of the two columns is exactly the prescribed monic square.
-/
namespace SPR.N9.TripleLine
noncomputable section
open Polynomial SPR.General.RadiusBound

variable {a : Fin 3 → ℝ} {X₀ V : ℝ[X]}

theorem lower_deg {U : ℝ[X]} {n : ℕ} (h : U.natDegree ≤ n + 1)
    (e : U.coeff (n + 1) = 0) : U.natDegree ≤ n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rcases eq_or_lt_of_le (show n + 1 ≤ k from hk) with rfl | hl
  · exact e
  exact coeff_eq_zero_of_natDegree_lt (h.trans_lt hl)

namespace Column

variable (M : Column X₀ V a)

def offset := X₀.coeff 3 - X₀.coeff 4 * M.P.coeff 2

def line := C (X₀.coeff 4) * X + C M.offset

def topRight := C M.σ⁻¹ * (M.line * M.P - X₀)

def bottomRight := C M.σ⁻¹ * (M.line * M.B + V)

theorem line_deg : M.line.natDegree ≤ 1 :=
  (natDegree_add_le _ _).trans (max_le
    ((natDegree_C_mul_le _ _).trans natDegree_X.le) (by simp))

theorem line_lead : M.line.coeff 1 = X₀.coeff 4 := by
  simp [line]

theorem top_degree (hx : X₀.natDegree ≤ 4) : M.topRight.natDegree ≤ 2 := by
  apply (natDegree_C_mul_le _ _).trans
  have hd : (M.line*M.P-X₀).natDegree ≤ 4 :=
    (natDegree_sub_le _ _).trans (max_le
      (natDegree_mul_le.trans (Nat.add_le_add M.line_deg M.pd)) hx)
  apply lower_deg (lower_deg hd ?_)
  · rw [line,add_mul,coeff_sub,coeff_add,mul_assoc,coeff_C_mul,coeff_C_mul,
      coeff_X_mul]
    change _ + M.offset * M.P.coeff 3 - X₀.coeff 3 = 0
    rw [M.lead,offset]
    ring
  · change (M.line*M.P-X₀).coeff (1+3) = 0
    rw [coeff_sub,coeff_mul_add_eq_of_natDegree_le M.line_deg M.pd,
      M.line_lead,M.lead,mul_one,sub_self]

theorem bottom_degree (hv : V.natDegree ≤ 3) : M.bottomRight.natDegree ≤ 3 :=
  (natDegree_C_mul_le _ _).trans ((natDegree_add_le _ _).trans
    (max_le (natDegree_mul_le.trans (Nat.add_le_add M.line_deg M.bd)) hv))

theorem scale : C M.σ * C M.σ⁻¹ = (1 : ℝ[X]) := by
  rw [← C_mul,mul_inv_cancel₀ M.pos.ne',map_one]

theorem recover_high : M.line*M.P - C M.σ*M.topRight = X₀ := by
  rw [topRight,← mul_assoc,M.scale,one_mul,sub_sub_cancel]

theorem recover_low : C M.σ*M.bottomRight - M.line*M.B = V := by
  rw [bottomRight,← mul_assoc,M.scale,one_mul,add_sub_cancel_left]

theorem determinant : M.P*M.bottomRight - M.B*M.topRight = square a := by
  apply mul_left_cancel₀ (show C M.σ ≠ 0 from C_ne_zero.mpr M.pos.ne')
  linear_combination M.eq + M.B * M.recover_high + M.P * M.recover_low

theorem bottom_lead (hx : X₀.natDegree ≤ 4) (hv : V.natDegree ≤ 3) :
    M.bottomRight.coeff 3 = 1 := by
  have he := congrArg (fun p : ℝ[X] => p.coeff 6) M.determinant
  have hlt : (M.B * M.topRight).natDegree < 6 :=
    (natDegree_mul_le.trans (Nat.add_le_add M.bd (M.top_degree hx))).trans_lt (by decide)
  simp only [coeff_sub,square_top,coeff_eq_zero_of_natDegree_lt hlt,sub_zero] at he
  rw [show 6 = 3+3 from rfl,coeff_mul_add_eq_of_natDegree_le M.pd (M.bottom_degree hv),
    M.lead,one_mul] at he
  exact he

theorem dual_eq : M.topRight * V + M.bottomRight * X₀ = M.line * square a := by
  linear_combination M.line * M.determinant - M.topRight * M.recover_low -
    M.bottomRight * M.recover_high

end Column
end
end SPR.N9.TripleLine
