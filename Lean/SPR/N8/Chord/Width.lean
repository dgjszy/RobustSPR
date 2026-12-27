import SPR.N8.Chord.Pair

/-!
# The even width in units of the chord

After reversal the width vanishes at the origin. Expand its cubic
quotient around the first endpoint of the chord. The same coefficients
will be used in the value, the two slopes and the late price.
-/

namespace SPR.N8.Back

open Polynomial

noncomputable section

/-- Normalized coefficients of the cubic quotient of the even width. -/
structure Expanded extends Physical where
  u : ℝ
  v : ℝ
  w : ℝ
  up : 0 ≤ u
  vp : 0 ≤ v
  wp : 0 ≤ w
  mix : 3 * w ≤ (toLayout.A - 1) * v
  identityW : ∀ y, E.eval (a + (b - a) * y) =
    (a + (b - a) * y) * (E.eval a / a) * (1 + u * y + v * y ^ 2 + w * y ^ 3)

namespace Physical

variable (P : Physical)

theorem width_value (t : ℝ) : P.E.eval t =
    t * (P.E.coeff 1 + P.E.coeff 2 * t + P.E.coeff 3 * t ^ 2 + P.E.coeff 4 * t ^ 3) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le P.width.degree)]
  norm_num [Finset.sum_range_succ,P.origin]
  ring

theorem expand : ∃ Q : Expanded, Q.toPhysical = P := by
  let c := P.E.eval P.a / P.a
  let d := P.b-P.a
  let p := P.E.coeff 2
  let q := P.E.coeff 3
  let r := P.E.coeff 4
  have hc : 0 < c := div_pos (P.width.pos _ P.ap) P.ap
  have hd : 0 < d := sub_pos.mpr P.ab
  have hp : 0 ≤ p := P.width.coeff _
  have hq : 0 ≤ q := P.width.coeff _
  have hr : 0 ≤ r := P.width.coeff _
  have ha := P.ap
  have h₀ : c = P.E.coeff 1 + p*P.a + q*P.a^2 + r*P.a^3 := by
    unfold c
    rw [P.width_value,mul_div_cancel_left₀ _ ha.ne']
  refine ⟨⟨P,(p+2*q*P.a+3*r*P.a^2)*d/c,(q+3*r*P.a)*d^2/c,r*d^3/c,
    by positivity,by positivity,by positivity,?_,?_⟩,rfl⟩
  · have he : P.A-1 = d/P.a := by rw [P.A_eq]; unfold d; field_simp
    rw [he]
    field_simp
    linarith only [mul_nonneg hq (sq_nonneg d),hq]
  · intro y
    rw [P.width_value]
    let t := P.a+d*y
    change t * (P.E.coeff 1 + p*t + q*t^2 + r*t^3) =
      t*c*(1+_+_+_)
    rw [mul_assoc]
    congr 1
    rw [mul_add c,mul_add c,mul_add c,mul_one,← mul_assoc c,← mul_assoc c,← mul_assoc c,
      mul_div_cancel₀ _ hc.ne',mul_div_cancel₀ _ hc.ne',mul_div_cancel₀ _ hc.ne',h₀]
    dsimp only [t]
    ring

end Physical

namespace Expanded

variable (P : Expanded)

/-- Full ratio W(b)/W(a). -/
def R := 1+P.u+P.v+P.w

theorem R1 : 1 ≤ P.R := by unfold R; linarith only [P.up,P.vp,P.wp]
theorem Rp : 0 < P.R := zero_lt_one.trans_le P.R1
theorem Ea : 0 < P.E.eval P.a := P.width.pos _ P.ap
theorem Eb : P.E.eval P.b = P.A * P.R * P.E.eval P.a := by
  have h := P.identityW 1
  simp only [mul_one,one_pow,add_sub_cancel] at h
  rw [P.A_eq]
  unfold R
  convert h using 1
  ring

end Expanded

end
end SPR.N8.Back
