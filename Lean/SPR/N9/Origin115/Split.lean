import SPR.N9.Origin115.Bill

/-!
# Original first contact with the leading ratio left visible
-/
namespace SPR.N9.Twelve.Frame
noncomputable section

open SPR.N8
variable (D : Frame)

def mass := (D.r-D.τ)*(D.s-D.τ)/((D.c-D.τ)*(D.η-D.τ))
def initial := D.mass*((D.τ-D.α)/D.τ)*(D.i-D.τ)
def shiftedLead := D.p/D.g

def baseDiscount (t : ℝ) := D.shiftedLead*((D.k-t)*(D.n-t)) / ((D.γ-t)*(D.δ-t))

theorem initial_pos : 0 < D.initial :=
  mul_pos (mul_pos (div_pos (mul_pos (sub_pos.mpr D.τr) (sub_pos.mpr D.τs))
    (mul_pos (sub_pos.mpr D.τc) (sub_pos.mpr D.τη)))
    (div_pos (sub_pos.mpr D.ατ) (D.αp.trans D.ατ))) (sub_pos.mpr D.τi)

namespace Live
variable {D} (h : D.Live)
include h

theorem pay_first : D.cash D.τ = D.initial * D.baseDiscount D.τ := by
  have h₁ := D.αp.trans D.ατ
  have h₂ := sub_pos.mpr D.τc
  have h₃ := sub_pos.mpr D.τη
  have h₄ := sub_pos.mpr D.τh
  have h₅ := sub_pos.mpr D.τl
  have h₆ := sub_pos.mpr (D.τx.trans D.xγ)
  have h₇ := sub_pos.mpr (D.τν.trans D.νδ)
  have h₈ := D.gp
  have he := h.first
  unfold S weak low odd at he
  unfold cash rent initial mass baseDiscount shiftedLead
  field_simp
  linear_combination D.p * he

theorem pay_b :
    D.cash D.b = D.short D.b * ((D.b-D.ρ)/(D.b-D.η)) := by
  have hr := D.ρη.trans D.ηb
  have he := h.short_eq (D.athe.trans D.ab') le_rfl hr.ne' (by simp [P])
  rw [he,cash,mul_assoc]
  have hv := sub_pos.mpr hr
  have hu := sub_pos.mpr D.ηb
  field_simp

end Live

end
end SPR.N9.Twelve.Frame
