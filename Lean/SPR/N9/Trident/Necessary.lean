import SPR.N9.Trident.Link
import SPR.N9.Trident.Price

/-!
# Consequences of both upper contacts
-/

namespace SPR.N9.Trident

noncomputable section

open Polynomial SPR.N8 SPR.N9.Spur
open SPR.N8.Five (Layout Form)
open SPR.N8.Twin (Pair quad)

open Triple (Window base)

namespace Link

variable {B : Data} {I : Interp B} {P : Project I} {R : Coordinates P} {W : Window}
  (U : Link R W)

include U

theorem fee : B.x * B.v ≤ B.j * B.p * W.R := by
  have hj : W.f * (1 + W.a) ≤ 1 + W.J := by
    rcases W.branches with ⟨hf,hj,_,_⟩|⟨hf,hj,_,_⟩|⟨hf,_,_,_⟩
    · rw [hf]; exact hj
    · rw [hf]; exact hj
    · rw [hf]; linarith only [W.aj]
  have hp : W.f * B.x ≤ B.j := by
    have hf := zero_lt_one.trans_le W.pf
    linarith only [mul_le_mul_of_nonneg_right hj B.vpos.le,U.j,
      congrArg (fun a : ℝ => W.f * a) U.a,mul_lt_mul_of_pos_left B.xy hf]
  rw [Window.R,← mul_div_assoc,le_div_iff₀
      (mul_pos (zero_lt_one.trans_le W.pf) (add_pos zero_lt_one W.pm))]
  linarith only [mul_le_mul_of_nonneg_right hp B.ppos.le,
    congrArg (fun a : ℝ => a * B.x * W.f) U.m]

theorem necessary (A : Upper B) {d w : ℝ}
    (he : e B * (B.l - A.Λ) ≤ B.γ * I.ω * I.ζ * d + w * B.v)
    (h₀ : 0 ≤ W.R + d) (h₁ : W.R + d ≤ 1) :
    base W.a W.J W.M W.T W.z W.P W.Z (W.R + d) < w := by
  have hh := A.price R U.fee he h₀ h₁
  apply lt_of_mul_lt_mul_right _ B.vpos.le
  unfold base
  rw [U.z]
  have h₁ := U.a
  have h₂ := U.j
  have h₃ := U.m
  have h₄ := U.p
  have h₅ := U.n
  have h₆ := U.t
  linear_combination hh + 2 * h₂ + 2 * h₃ + I.ζ * (1 - (W.R + d)) * h₆ -
    (1 - I.ζ * (1 - (W.R + d))) * (h₄ + h₅) - 2 * (1 + I.ζ * (1 - (W.R + d))) * h₁

end Link

end
end SPR.N9.Trident

