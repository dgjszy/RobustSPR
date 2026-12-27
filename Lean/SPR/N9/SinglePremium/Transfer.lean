import SPR.N9.SinglePremium.Seed
import SPR.N9.SinglePremium.Bound
import SPR.N9.SingleWindow.Late

/-!
# Return the bound for the cross pairing to the last reading
-/
noncomputable section
namespace SPR.N9.SinglePremium
open Twelve SingleWindow SingleScale OuterOdds
variable (D : Frame)

theorem rate_pos : 0 < rate D D.x :=
  mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (div_pos (mul_pos (sub_pos.mpr (D.rs'.trans D.sx'))
      (sub_pos.mpr D.sx')) (sub_pos.mpr (D.cs.trans D.sx')))
      (div_neg_of_neg_of_pos (sub_neg.mpr (D.id'.trans D.dx)) (sub_pos.mpr D.τi)))
    (div_pos (sub_pos.mpr (D.xβ.trans D.βh)) (sub_pos.mpr D.τh)))
    (div_neg_of_pos_of_neg (sub_pos.mpr D.τd) (sub_neg.mpr D.dx))

theorem cost (h : D.Live) :
    rate D D.x * debit D * gain D < D.mass * (D.x - D.η) := by
  have hh := mul_lt_mul_of_pos_left (retain D) (mul_pos D.gp (rate_pos D))
  rw [← exchange D h,exact_x D h] at hh
  apply (mul_lt_mul_iff_left₀ (seed_pos D)).mp
  apply (mul_lt_mul_iff_right₀ D.gp).mp
  linarith only [hh]

variable (C : Pole44.Chart) (hs : C.row = 6)
include hs

theorem late :
    let t := readout C
    t.amount t.x * (t.Z / t.M) * (gap C C.l / t.J) < t.μ * (t.x - t.η) := by
  obtain ⟨L,h,_⟩ := C.real_live hs
  change (readout C).amount (rel C C.x)*_*_ < (readout C).μ * (rel C C.x - rel C C.η)
  rw [amount_eq C hs L,Z_eq,M_eq,J_eq,mass_eq,diff,div_mul_eq_mul_div,
    div_mul_eq_mul_div,← mul_div_assoc (OuterOdds.mass C)]
  exact div_lt_div_of_pos_right (cost _ h) (sub_pos.mpr C.τw)

theorem extra :
    let t := readout C
    t.extra * (gap C C.l / t.J) < t.μ * (t.D - t.X) := by
  let t := readout C
  have hx := sub_pos.mpr (t.ew.trans t.xw)
  have he := mul_lt_mul_of_pos_right (late C hs) (div_pos (sub_pos.mpr t.XD) hx)
  rw [mul_right_comm _ (gap C C.l / (readout C).J),Layout.late_eq,
    mul_assoc t.μ,mul_div_cancel₀ _ hx.ne'] at he
  exact he

theorem strong :
    let t := readout C
    floor (Real.sqrt t.head) * t.Z * t.weight t.X * (t.I - t.X) < t.μ * (t.D - t.X) := by
  let t := readout C
  have hp := mul_pos (mul_pos t.Zp t.weight_pos) (sub_pos.mpr (t.XT.trans t.TI))
  have hh := mul_lt_mul_of_pos_right (improved C) hp
  apply lt_trans _ (extra C hs)
  unfold Layout.extra
  dsimp only [t] at hh
  linarith only [hh]

end SPR.N9.SinglePremium
end
