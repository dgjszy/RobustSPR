import SPR.N9.Head.Quartic
import SPR.N9.Tangent.Width

/-!
# The initial tangent and its two ordinary widths

Read the lower quartic and the cubic in the same length units.
Equal readings at a,b and one derivative equality suffice.
-/

namespace SPR.N9.Head.Layout

open Polynomial Bands Ratio Shift

noncomputable section

variable (L : Layout)

open Tangent

abbrev R (p : ℝ[X]) := Envelope.value p L.γ L.j

abbrev slope (p : ℝ[X]) := Envelope.slope p L.γ L.j L.a

theorem line {z : ℝ} (hz : L.b < z) :
    Reading L.a L.b (X - C z) (1 - L.drop z) (-L.drop z) :=
  Reading.linear (L.ab.trans hz).ne

theorem cubic :
    Reading L.a L.b (L.D.P false) (L.B * (1-L.drop L.d) * (1-L.drop L.j))
      (-(1-L.B)-L.drop L.d-L.drop L.j) := by
  have h₀ : (L.D.P false).coeff 3 ≠ 0 := by
    intro he
    apply (L.low.sign false).ne
    rw [L.valid.lo_factor,he,map_zero,zero_mul,eval_zero]
  have hc := Reading.constant (x := L.a) (y := L.b)
    (show (C ((L.D.P false).coeff 3)).eval L.a ≠ 0 by rwa [eval_C])
    (by simp)
  have hh := hc.mul (((L.line L.bc).mul (L.line L.bd)).mul (L.line (L.bγ.trans L.γj)))
  rw [L.valid.lo_factor,B,sub_sub_cancel]
  simpa only [one_mul,zero_add,sub_eq_add_neg] using hh

theorem poles :
    Reading L.a L.b (Envelope.poles L.γ L.j) ((1-L.drop L.γ)*(1-L.drop L.j))
      (-L.drop L.γ-L.drop L.j) := by
  simpa only [Envelope.poles, sub_eq_add_neg] using (L.line L.bγ).mul (L.line (L.bγ.trans L.γj))

theorem cancel_value (p : ℝ[X]) {t : ℝ} (ht : t < L.γ) :
    L.R p t * (Envelope.poles L.γ L.j).eval t = p.eval t :=
  div_mul_cancel₀ _ (Envelope.poles_pos ht L.γj.le).ne'

namespace Residual

variable {L} {p : ℝ[X]} (h : L.Residual p)

include h

theorem quotient :
    ∃ v w, L.R p L.b = v * L.R p L.a ∧ (L.b-L.a)*L.slope p = w * L.R p L.a ∧
      Reading L.a L.b p (v*((1-L.drop L.γ)*(1-L.drop L.j)))
        (w+(-L.drop L.γ-L.drop L.j)) := by
  have ha : 0 < L.R p L.a := h.at_origin
  have hh := L.ab.trans L.bγ
  let v := L.R p L.b / L.R p L.a
  let w := (L.b-L.a)*L.slope p / L.R p L.a
  have hv : L.R p L.b = v * L.R p L.a := (div_mul_cancel₀ _ ha.ne').symm
  have hw : (L.b-L.a)*L.slope p = w * L.R p L.a := (div_mul_cancel₀ _ ha.ne').symm
  refine ⟨v,w,hv,hw,(h.pos (L.two_pos L.low)).ne',?_,?_⟩
  · rw [← L.cancel_value p L.bγ,← L.cancel_value p hh,hv,L.poles.sec]
    ring
  have ht : L.slope p * (Envelope.poles L.γ L.j).eval L.a =
      p.derivative.eval L.a - L.R p L.a * (Envelope.poles L.γ L.j).derivative.eval L.a :=
    div_mul_cancel₀ _ L.poles.ne
  rw [← L.cancel_value p hh]
  linear_combination -(L.b-L.a)*ht + (Envelope.poles L.γ L.j).eval L.a*hw +
    L.R p L.a*L.poles.tan

theorem read :
    ∃ v w, L.R p L.b = v * L.R p L.a ∧ (L.b-L.a)*L.slope p = w * L.R p L.a ∧
      Reading L.a L.b L.Q (L.m^2*(v*((1-L.drop L.γ)*(1-L.drop L.j))))
        (2*(-L.drop L.u-L.drop L.v)+(w+(-L.drop L.γ-L.drop L.j))) := by
  obtain ⟨v,w,hv,hw,hr⟩ := h.quotient
  refine ⟨v,w,hv,hw,?_⟩
  rw [h.factor]
  exact (((L.line L.bu).mul (L.line L.bv)).sq.mul hr)

end Residual

end
end SPR.N9.Head.Layout

