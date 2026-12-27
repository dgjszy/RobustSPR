import SPR.N9.RightEven.Kernel

/-!
# The affine remainder has a nonpositive signed charge
-/
namespace SPR.N9.RightEven
noncomputable section

open SecPair PairJet TwinFee

namespace Frame

variable (P : Frame)

theorem remainder {G : Jet} (h : Down G) : P.dd true (P.rest G) ≤ 0 := by
  have hs : Crosses (P.shift P.N) :=
    ⟨(sub_neg.mpr P.pN).le, (sub_pos.mpr P.Nq).le⟩
  rw [rest,mul_comm]
  simpa using (h.mul (P.finalFactor P.qW)).bound P.toSpan true hs

theorem simple : Down P.core := by
  have hx : Down P.X⁻¹ := by simpa [Span.shift] using P.pole P.pp
  exact hx.mul (P.pole P.mp)

theorem due {R : Jet} (h : Down R) (L : Rates) :
    P.dd true (P.packet R L) ≤
      -(L.a * P.fee P.k₀ P.j₀ + (L.b + L.c / (P.q - P.α)) *
        P.fee P.k₁ P.j₁ / P.V) * (P.U⁻¹ * (val P.core true * val R true)) := by
  have a := P.unit (P.base.times h)
  have b := P.unit (P.more.times h)
  have c := P.unit ((P.more.times h).times (P.pole P.αp))
  have d := P.remainder (P.simple.mul h)
  have e := P.remainder ((P.pole P.mp).mul h)
  change P.dd true (P.node _) ≤ _ at a b c
  simp only [val_mul,val_inv,Span.val_shift,Span.high] at a b c
  simp only [packet,Span.dd_add,Span.dd_scalar,V,div_eq_mul_inv]
  linarith only [mul_le_mul_of_nonneg_left a L.ha,mul_le_mul_of_nonneg_left b L.hb,
    mul_le_mul_of_nonneg_left c L.hc,mul_nonpos_of_nonneg_of_nonpos L.he d,
    mul_nonpos_of_nonneg_of_nonpos L.hf e]

end Frame

end
end SPR.N9.RightEven
