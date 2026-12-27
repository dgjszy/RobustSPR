import SPR.N9.Angle115.Shift

/-!
# Five positive transfers on a single secant, with no derivatives
-/
namespace SPR.N9.Twelve.Frame
noncomputable section

open SPR.N8
variable (D : Frame)

open Budget115 Chord12

def quote := Budget115.price D.a D.b

def fees := D.quote D.h D.d + D.quote D.l D.j +
  D.quote D.γ D.β + D.quote D.δ D.ν + D.quote D.ρ D.η

def offset (t : ℝ) := D.rent t*((t-D.η)/(t-D.ρ))

theorem five_bill : Bill D.a D.b D.offset D.fees := by
  have h₁ := Bill.down D.ab' D.bd' (D.dx.trans (D.xβ.trans D.βh))
  have h₂ := Bill.down D.ab' D.bj' (D.jδ.trans D.δl)
  have h₃ := Bill.down D.ab' (D.bx.trans D.xβ) (D.βk.trans D.kγ)
  have h₄ := Bill.down D.ab' D.bν' D.νδ
  have h₅ := Bill.inside D.aρ D.ρη D.ηb
  exact (((h₁.mul h₂).mul h₃).mul h₄).mul h₅

theorem fees_pos : 0 < D.fees := by
  have h₁ := Bill.down D.ab' D.bd' (D.dx.trans (D.xβ.trans D.βh))
  have h₂ := Bill.down D.ab' D.bj' (D.jδ.trans D.δl)
  have h₃ := Bill.down D.ab' (D.bx.trans D.xβ) (D.βk.trans D.kγ)
  have h₄ := Bill.down D.ab' D.bν' D.νδ
  refine add_pos_of_nonneg_of_pos (((h₁.mul h₂).mul h₃).mul h₄).amount ?_
  exact div_pos (sub_pos.mpr D.ρη) (mul_pos (sub_pos.mpr D.aρ) (sub_pos.mpr D.ηb))

namespace Live
variable {D} (h : D.Live)
include h

theorem payment : Bill D.a D.b D.short D.fees := by
  have ha := h.short_eq D.athe D.ab'.le D.aρ.ne (by simp [P])
  have hb := h.short_eq (D.athe.trans D.ab') le_rfl (D.ρη.trans D.ηb).ne' (by simp [P])
  rw [mul_assoc] at ha hb
  refine ⟨D.ab',D.fees_pos.le,?_,?_⟩
  · rw [hb]
    exact mul_pos D.pp D.five_bill.last
  rw [ha,hb,mul_left_comm]
  exact mul_le_mul_of_nonneg_left D.five_bill.compare D.pp.le
end Live

end
end SPR.N9.Twelve.Frame
