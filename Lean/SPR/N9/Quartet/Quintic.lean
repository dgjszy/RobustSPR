import SPR.N9.Quartet.Amount
import SPR.N9.Quartet.LogRates

/-!
# Three early roots and a distant fourth root force a strict relative slope
-/

namespace SPR.N9.Quartet

noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Five (Form)

namespace Shape

variable {L : Frame} {I : Plot L} {P : Bridge I} {K : Remainder P} (F : Shape K)


open SPR.N8.Fourth (Rate)

def last := (1 + L.W.coeff 4) * L.p + F.b

theorem last_pos : 0 < F.last := add_pos (mul_pos Plot.ζp L.pp) F.bp

theorem line_rate : Rate L.p (fun t => (1 + L.W.coeff 4) * t + F.b)
    ((1 + L.W.coeff 4) / F.last) := by
  unfold Rate
  dsimp only
  rw [show (1 + L.W.coeff 4) * L.p + F.b = F.last from rfl,mul_div_cancel₀ _ F.last_pos.ne']
  simpa only [mul_one] using ((hasDerivAt_id' L.p).const_mul (1 + L.W.coeff 4)).add_const F.b

def rel := 1 / (L.p - F.f) + 1 / (L.p - F.g) + 1 / (L.p - F.k) - 1 / (F.θ - L.p) +
  (1 + L.W.coeff 4) / F.last

theorem fp' : F.f < L.p := F.ft.trans (L.τy.trans L.yp)

theorem gp' : F.g < L.p := F.gb.trans (I.βv.trans L.vp)

theorem c_rate : Rate L.p K.C F.rel := by
  have he : K.C = fun t => (t - F.f) * (t - F.g) * (t - F.k) * (F.θ - t) *
      ((1 + L.W.coeff 4) * t + F.b) := funext F.eq
  rw [he,rel,sub_eq_add_neg _ (1 / (F.θ - L.p))]
  exact ((((Quartet.rise F.fp').mul (Quartet.rise F.gp')).mul
    (Quartet.rise (F.ko.trans I.Ωp))).mul
    (down (L.pw.trans F.wt))).mul F.line_rate

theorem c_low : 3 / L.p - 1 / (L.w - L.p) < F.rel := by
  have he {a : ℝ} (ha : 0 < a) (hp : a < L.p) :=
    one_div_lt_one_div_of_lt (sub_pos.mpr hp) (sub_lt_self L.p ha)
  have h₁ := he F.fp F.fp'
  have h₂ := he (L.τp.trans F.tg) F.gp'
  have h₃ := he (I.βp.trans F.bk) (F.ko.trans I.Ωp)
  have h₄ := one_div_lt_one_div_of_lt (sub_pos.mpr L.pw) (sub_lt_sub_right F.wt L.p)
  have h₅ : 0 < (1 + L.W.coeff 4) / F.last := div_pos Plot.ζp F.last_pos
  unfold rel
  linarith only [h₁,h₂,h₃,h₄,h₅,show 3 / L.p = 3 * (1 / L.p) by ring]

end Shape

end
end SPR.N9.Quartet

