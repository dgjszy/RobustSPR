import SPR.N9.Origin115.Link

/-!
# The first price at b and the cost paid between the two readings
-/
namespace SPR.N9.Twelve.Frame
noncomputable section

open SPR.N8
variable (D : Frame)

open Width115

def startBound := D.initial * (D.projected/(D.γ-D.τ))

def entry := D.short D.b * ((D.b-D.ρ)/(D.b-D.η))

def earlyCost := (1+(D.b-D.τ)*D.rateSum D.τ D.b)*D.entry

structure FirstPart : Prop where
  fee : D.entry = D.cash D.b
  price : D.earlyCost < D.startBound
  even : 0 < D.pairGap
  side : D.k + D.pairGap < D.γ

theorem Live.early_cost {D : Frame} (h : D.Live) {A : Axis} {o : ℝ}
    (hm : D.Matches A o) : D.FirstPart := by
  refine ⟨h.pay_b.symm,?_,hm.split.1,hm.split.2⟩
  have he := D.cash_step D.τb D.bd'
  rw [h.pay_first,h.pay_b] at he
  exact he.trans_lt (mul_lt_mul_of_pos_left hm.spend D.initial_pos)

end
end SPR.N9.Twelve.Frame
