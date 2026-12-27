import SPR.N8.TailPeak.ReadHigh
import SPR.N8.TailPeak.Negative
import SPR.N8.TailPeak.Crude

/-!
# No point with the tested coordinates can satisfy both budgets
-/

namespace SPR.N8.TailPeak

open Polynomial

noncomputable section

open Five

namespace Point

variable (P : Point)

open Test

namespace Conditions

variable {P : Point} {k : Mode} (H : P.Conditions k)

include H

theorem impossible (hx : (interval k).Has (120 * P.A))
    (hy : 240 * P.e < eMax k (120 * P.A)) (hl : P.j * P.t < P.h * P.l) : False := by
  let y := 240*P.e/eMax k (120*P.A)
  have he := mul_pos (by norm_num : (0:ℝ) < 240) P.ep
  have ht := he.trans hy
  have yp : 0 ≤ y := (div_pos he ht).le
  have yq : y < 1 := (div_lt_one ht).mpr hy
  have yr : eMax k (120*P.A)*y = 240*P.e := mul_div_cancel₀ _ ht.ne'
  let a := cut k (120*P.A)
  rcases lt_or_ge (240*P.ℓ) a with hn|hn
  · obtain ⟨i,b,hb,ha,h⟩ := H.negLow
    let o := (240*b-240)/(240*P.A-240)
    have hd : 0 < 240*P.A-240 := by linarith only [P.Ap]
    have ho : 0 ≤ o := div_nonneg (by linarith only [hb]) hd.le
    have ho' : o < 1 := (div_lt_one hd).mpr (by linarith only [ha])
    have ho'' : 240+(240*P.A-240)*o = 240*b := by
      unfold o
      rw [mul_div_cancel₀ _ hd.ne']
      ring
    have hp : 0 < 240*P.ℓ := mul_pos (by norm_num) P.ℓp
    have hh := hp.trans hn
    have hw := (div_lt_one hh).mpr hn
    have hs := (regions hx yp yq ho ho' (div_pos hp hh).le hw).1 i
    exact h.not_ge (P.readLow k i yr ho'' (mul_div_cancel₀ _ hh.ne') hs)
  · let t := P.ℓ-a/240
    have hp : 0 ≤ t := by unfold t; linarith only [hn]
    have hh : 0 < 1+t := by positivity
    have hw := (div_lt_one hh).mpr (show t < 1+t by linarith)
    have heq : a*(1-t/(1+t))+240*(t/(1+t)) = 240*P.ℓ*(1-t/(1+t)) := by
      field_simp
      unfold t
      ring
    have h := (regions hx yp yq le_rfl zero_lt_one (div_nonneg hp hh.le) hw).2
    exact (P.roof_neg H.up H.cg H.ge H.sg H.high hl).not_ge (P.readHigh k yr heq hw h)

end Conditions

end Point

end
end SPR.N8.TailPeak
