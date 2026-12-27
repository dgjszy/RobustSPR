import SPR.N9.Recover115.Lower

/-!
# Eliminating d directly in the terminal secant
-/
namespace SPR.N9.Twelve.Frame.Fifth
noncomputable section

open SPR.N8 Fifth115
variable {D : Frame} (F : D.Fifth)

def taken := F.charge / (D.initial*D.scaleRoot D.τ)

theorem taken_eq (h : D.Live) : F.taken = (D.d-F.v)/(D.d-D.τ) := by
  rw [taken,← F.charge_eq,← h.start_eq,mul_div_mul_left _ _ D.gp.ne']

theorem taken_pos (h : D.Live) : 0 < F.taken := by
  rw [F.taken_eq h]
  exact div_pos (sub_pos.mpr F.vd) (sub_pos.mpr D.τd)

theorem left_over (h : D.Live) :
    1 - F.taken*((D.x-D.τ)/(D.x-F.v)) = (F.v-D.τ)*(D.x-D.d)/((D.d-D.τ)*(D.x-F.v)) := by
  rw [F.taken_eq h]
  have ht := sub_pos.mpr D.τd
  have hv := sub_pos.mpr F.vx
  field_simp
  ring

theorem portion {p q : ℝ} (h : D.Live) (hn : D.ν < D.m) (hj : D.j < p) (hq : p < q)
    (hs : D.L.val D.τ/(p-D.τ)/(q-D.τ) < D.L.val D.x/(p-D.x)/(q-D.x)) :
    F.draw p q*(q-D.x)*((D.x-D.i)/(D.x-F.v)*D.risk D.x) <
      1 - F.taken*((D.x-D.τ)/(D.x-F.v)) := by
  have hh := h.gate hj hq hs
  replace hh := hh.trans (mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_right (F.major hn hj) D.kernel_pos)
    (sub_pos.mpr (D.τj.trans (hj.trans hq))))
  rw [D.kernel_start,D.kernel_end] at hh
  rw [F.left_over h,draw,risk]
  have h₁ := sub_pos.mpr D.τi
  have h₂ := sub_pos.mpr D.τk
  have h₃ := sub_pos.mpr (D.τj.trans (hj.trans hq))
  have h₄ := F.upper_pos hn hj
  have h₅ := sub_pos.mpr F.vx
  have h₆ := sub_pos.mpr D.xβ
  have h₇ := sub_pos.mpr (D.xβ.trans D.βk)
  have h₈ := sub_pos.mpr (D.id'.trans D.dx)
  have h₉ := sub_pos.mpr D.τd
  have h₀ := sub_pos.mpr F.tv
  field_simp at hh ⊢
  exact hh

end
end SPR.N9.Twelve.Frame.Fifth
