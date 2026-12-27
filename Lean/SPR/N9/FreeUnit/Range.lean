import SPR.N9.FreeUnit.Links

/-!
# Strict simultaneous ranges before any interval updates
-/

noncomputable section
namespace SPR.N9.FreeUnit.Chart
open FreePin FreePin.Layout Terminal Terminal.Frame
variable (V : Chart)

theorem tail : 2 * V.Q < 15 := by
  rw [Q,← mul_div_assoc,div_lt_iff₀ V.pos]
  exact V.src.tail_length

theorem height : 2 * V.K + 1 < 4 * V.i := by
  have := V.pos
  rw [K,i,loc]
  field_simp
  exact V.src.height_limit

theorem quarter : 1 < 4 * V.i := by linarith only [V.height,V.Kp]

theorem third : V.κ < 3 * (V.Q - V.K) := by
  rw [κ,Q,K,← sub_div,show V.src.q - V.src.v - (V.src.k - V.src.v) =
    V.src.q - V.src.k by ring,← mul_div_assoc]
  exact div_lt_div_of_pos_right V.src.third_gap V.pos

theorem head : V.a < V.w := by
  apply lt_of_mul_lt_mul_right _ V.Qp.le
  rw [V.wQ,a,Q,K,div_mul_div_comm,div_lt_div_iff₀ (mul_pos V.pos V.pos) V.pos]
  have h : (V.src.v - V.src.i) * (V.src.q - V.src.v) < (V.src.k - V.src.v) * V.unit :=
    V.src.head_limit
  exact (mul_lt_mul_of_pos_right h V.pos).trans_eq (mul_assoc _ _ _)

theorem D_a : V.D * V.κ < V.a := by rw [V.Dκ,V.a_eq]; exact sub_lt_sub_left V.iA _

theorem D_q : V.D * V.q < 1 := by
  have he := mul_lt_mul_of_pos_right (V.D_a.trans V.head) V.Qp
  rw [mul_assoc,mul_left_comm V.D V.κ,V.wQ,← V.κK] at he
  apply lt_of_mul_lt_mul_right _ V.κp.le
  rw [V.q_eq]
  linarith only [he]

theorem D_w : V.w < 3 * (1 - V.w) * (1 - V.D) := by
  apply lt_of_mul_lt_mul_right _ V.Qp.le
  have hh := mul_lt_mul_of_pos_right V.third (sub_pos.mpr V.Do)
  rw [mul_comm V.κ,V.κK,← V.wQ] at hh
  linarith only [hh]

theorem w_limit : 4 * V.w < 3 := by
  linarith only [V.D_w,mul_pos (sub_pos.mpr V.wo) V.Dp]

theorem lower_A : 1 - ((3 - 4 * V.w) * V.Q) < V.A := by
  linarith only [V.third,V.wQ,V.κ_eq,V.k_eq]

theorem fρ : V.f < V.ρ := by
  apply div_lt_div_of_pos_right _ V.pos
  linarith only [V.src.head_offset,V.src.aρ]

theorem βξ : V.ξ + V.β < V.i := by
  rw [V.even_eq]
  linarith only [V.fp,V.ρp,V.ξπ]

theorem price_roots :
    2 * V.ρ < V.i - V.β ∧
    3 * (V.ρ + V.f) < 2 * (V.i - V.β) ∧
    V.i - V.β < 3 * V.π ∧
    V.i - V.β < 2 * (V.π + V.f) := by
  rw [V.even_eq]
  have h := V.ρη.trans (V.ηξ.trans V.ξπ)
  refine ⟨?_,?_,?_,?_⟩
  all_goals linarith only [V.fp,V.fρ,h]


end SPR.N9.FreeUnit.Chart
end
