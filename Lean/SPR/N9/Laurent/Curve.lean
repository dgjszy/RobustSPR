import SPR.N9.Laurent.Frame

/-!
# The contact curve for the translated quartic E
-/

namespace SPR.N9.Laurent

noncomputable section

open Polynomial SPR.N8 SPR.N9.Spur
open SPR.N8.Twin (Pair quad)
open SPR.N8.Five (Layout Form)
open SPR.N8.Middle (Width)
open SPR.N8.Tail56 (Meter)

namespace Frame

variable (F : Frame)

open Fourth Middle
open Tail56 (shift pow rateDiv ratePow denom)

def divs (b : Bool) (t : ℝ) := (t - F.A.r) * (t - F.A.s) * t ^ 3 * shift b t

def test (b : Bool) (t : ℝ) :=
  F.B.δ * (t - F.A.h) * (F.A.l - t) * F.E.eval t / (t ^ 3 * shift b t)

theorem divPos {b : Bool} {t : ℝ} (ht : F.A.y < t) : 0 < divs F b t := by
  have hi := F.A.vy.trans ht
  have hm := F.A.ypos.trans ht
  have h₁ := sub_pos.mpr (F.A.sv.trans hi)
  have h₂ := sub_pos.mpr (F.A.ra.trans (F.A.av.trans hi))
  unfold divs shift
  split <;> positivity

theorem testEq (b : Bool) (t : ℝ) (ht : F.A.y < t) :
    divs F b t * test F b t = -(F.B.δ * F.A.X t * F.E.eval t) := by
  have hm := F.A.ypos.trans ht
  have he : 0 < shift b t := by unfold shift; split <;> positivity
  unfold divs test Layout.X
  field_simp
  ring

theorem curve (b : Bool) {t : ℝ} (ht : F.A.h < t) (hl : t < F.A.l) :
    HasDerivAt (test F b) (test F b t * (1 / (t - F.A.h) + 1 / (t - F.A.l)+
      slope F.E t-↑(pow b) / t)) t := by
  have hp := F.A.hpos.trans ht
  have h₁ : Rate t (fun z => z - F.A.h) (1 / (t - F.A.h)) := by
    unfold Rate
    rw [mul_one_div,div_self (sub_pos.mpr ht).ne']
    exact (hasDerivAt_sub_const_iff _).mpr (hasDerivAt_id' t)
  have h₂ : Rate t (fun z => F.E.eval z) (slope F.E t) := by
    unfold Rate Middle.slope
    rw [mul_div_cancel₀ _ (F.ew.pos _ hp).ne']
    exact F.E.hasDerivAt t
  have h₃ := (((Rate.constant F.B.δ).mul h₁).mul (Rate.linear hl.ne)).mul h₂
  have h₄ := rateDiv h₃ (ratePow b hp) (pow_pos hp _)
  unfold test
  simpa only [Rate,zero_add,denom] using h₄


end Frame

end
end SPR.N9.Laurent

