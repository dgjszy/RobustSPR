import SPR.N8.Chord44.Pair

/-!
# The even width in units of the chord

Expand the ordinary quartic width around the first endpoint of the chord. The same coefficients
will be used in the value, the two slopes and the late price.
-/

namespace SPR.N8.Chord44

open Polynomial

noncomputable section

/-- Cubic Hermite interpolant plus its nonnegative remainder. Only v+w
has a prescribed sign. This covers both cubic and quartic ordinary widths. -/
structure Expanded extends Physical where
  u : ℝ
  v : ℝ
  w : ℝ
  rem : ℝ
  remp : 0 ≤ rem
  up : 0 ≤ u
  vp : 0 ≤ v + w
  wp : 0 ≤ w
  identityW : ∀ y, E.eval (a + (b - a) * y) =
    E.eval a * (1 + u * y + v * y ^ 2 + w * y ^ 3 + rem * y^2 * (y-1)^2)

namespace Physical

variable (P : Physical)

theorem width_value (t : ℝ) : P.E.eval t =
    P.E.coeff 0 + P.E.coeff 1 * t + P.E.coeff 2 * t ^ 2 + P.E.coeff 3 * t ^ 3 +
      P.E.coeff 4 * t ^ 4 := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le P.width.degree)]
  norm_num [Finset.sum_range_succ]

theorem expand : ∃ Q : Expanded, Q.toPhysical = P := by
  let c := P.E.eval P.a
  let d := P.b-P.a
  let p := P.E.coeff 1
  let q := P.E.coeff 2
  let r := P.E.coeff 3
  let s := P.E.coeff 4
  have hs : 0 ≤ s := P.width.coeff _
  have hc : 0 < c := P.width.pos _ P.ap
  have hd : 0 < d := sub_pos.mpr P.ab
  have hp : 0 ≤ p := P.width.coeff _
  have hq : 0 ≤ q := P.width.coeff _
  have hr : 0 ≤ r := P.width.coeff _
  have ha := P.ap
  have h₀ : c = P.E.coeff 0 + p*P.a + q*P.a^2 + r*P.a^3 + s*P.a^4 := by
    unfold c
    rw [P.width_value]
  refine ⟨⟨P,(p+2*q*P.a+3*r*P.a^2+4*s*P.a^3)*d/c,
    ((q+3*r*P.a+6*s*P.a^2)*d^2-s*d^4)/c,((r+4*s*P.a)*d^3+2*s*d^4)/c,
    s*d^4/c,by positivity,by positivity,?_,by positivity,?_⟩,rfl⟩
  · rw [← add_div]
    apply div_nonneg _ hc.le
    linarith only [show 0 ≤ (q+3*r*P.a+6*s*P.a^2)*d^2 from by positivity,
      show 0 ≤ (r+4*s*P.a)*d^3 from by positivity,show 0 ≤ s*d^4 from by positivity]
  · intro y
    rw [P.width_value]
    let t := P.a+d*y
    change P.E.coeff 0 + p*t + q*t^2 + r*t^3 + s*t^4 = c*(1+_+_+_+_)
    dsimp only [t]
    field_simp
    rw [h₀]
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
  simp only [mul_one,one_pow,add_sub_cancel,sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),
    mul_zero,add_zero] at h
  rw [P.A_eq]
  unfold R
  convert h using 1
  ring

end Expanded

end
end SPR.N8.Chord44
