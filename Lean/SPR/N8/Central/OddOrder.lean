import SPR.N8.Central.Odd

/-!
# Pairing the five odd factors

If a−e is short, the two interior factors are dominated in reverse order.
The other factors are paid for by one u and two v distances.
-/

namespace SPR.N8.Central

open Polynomial

noncomputable section

open Middle Chord

namespace Data

variable (A : Data)

private theorem outer {e s u d : ℝ} (he : e < s) (hu : u ≤ d) :
    (d - e) * (u - s) ≤ (d - s) * (u - e) := by
  linarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_pos.mpr he).le]

private theorem regroup (a b c d e g h : ℝ) :
    a * b * c * d * e * (g ^ 2 * h) = (a * b) * (c * h) * (d * g) * (e * g) := by ring

theorem odd_order (hh : A.a - A.e ≤ A.s - A.b) :
    A.g A.e * (A.u - A.e) ≤ A.g A.s * (A.u - A.s) := by
  apply A.compare_odd
  rw [A.core_s,oddCore,shortWeight,shortWeight,regroup,regroup]
  have hx := A.ξb.trans A.bs
  have hc := A.ca.trans (A.ab.trans A.bs)
  have h₁ : A.c-A.e ≤ A.s-A.ξ := by linarith only [hh,A.ca,A.ξb]
  have h₂ : A.ξ-A.e ≤ A.s-A.c := by linarith only [hh,A.ca,A.ξb]
  have hi := mul_le_mul h₁ h₂ (sub_pos.mpr (A.ea.trans A.aξ)).le (sub_pos.mpr hx).le
  rw [mul_comm (A.s-A.ξ)] at hi
  have h₃ := outer A.es (A.ui.trans A.iβ).le
  have h₄ := outer A.es A.vd.le
  have h₅ := outer A.es (A.vd.trans A.dj).le
  have he := sub_pos.mpr A.ec
  have hu := sub_pos.mpr A.su
  have hv := sub_pos.mpr (A.su.trans A.uv)
  have hβ := sub_pos.mpr A.sβ
  have hd := sub_pos.mpr A.sd
  have hj := sub_pos.mpr (A.sd.trans A.dj)
  have hξ := sub_pos.mpr hx
  have hc' := sub_pos.mpr hc
  have hβ' := sub_pos.mpr (A.es.trans A.sβ)
  have hd' := sub_pos.mpr A.ed
  have hj' := sub_pos.mpr (A.ed.trans A.dj)
  have hu' := sub_pos.mpr (A.es.trans A.su)
  have hv' := sub_pos.mpr (A.es.trans (A.su.trans A.uv))
  exact mul_le_mul (mul_le_mul (mul_le_mul hi h₃ (by positivity)
    (by positivity)) h₄ (by positivity) (by positivity)) h₅ (by positivity)
    (by positivity)

end Data

end
end SPR.N8.Central
