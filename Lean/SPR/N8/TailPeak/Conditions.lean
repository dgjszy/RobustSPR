import SPR.N8.TailPeak.Model
import SPR.N8.TailPeak.Weighted
import SPR.N8.TailPeak.Budget

/-!
# Parameter ranges for the two quadratic estimates
-/

namespace SPR.N8.TailPeak

open Polynomial

noncomputable section

open Five

namespace Point

variable (P : Point)

open Test

/-- The two options share the ordinary width comparison. -/
structure Conditions (k : Mode) : Prop where
  high : 5 / 2 ≤ P.G
  up : 0 < U k P.A
  cg : U k P.A < P.curve
  ge : 2 ≤ g k P.A
  sg : g k P.A < P.slope
  reading : let z := probe P.A P.e
            P.L.val (P.earlier z)/P.L.val P.t ≤ rate k P.A z/z^2

theorem hz : P.p₀ < probe P.A P.e := by
  unfold probe e
  linarith only [P.Ap₀]

theorem h1 : 1 < probe P.A P.e := P.p₀p.trans P.hz

variable {P : Point}

namespace Conditions

variable {k : Mode} (H : P.Conditions k)

include H

theorem two : 2 ≤ P.G := H.ge.trans (H.sg.le.trans P.sg)
theorem small : P.e < 3 := P.e3 H.up H.cg.le H.high

theorem necessary :
    ∃ i : Fin 3, ∃ b, 1 ≤ b ∧ b < P.A ∧
    let z := probe P.A P.e
    6 * U k P.A * (z - 1) * (z + P.ℓ) * zed z ^ i.val <
      25 * P.e * zed z ^ 2 * (rate k P.A z / z ^ 2) * (z - b) * P.cap (4 - i.val) b (b - 1) := by
  obtain ⟨i,hi,b,hb,hb',he⟩ := P.weighted P.hz H.up H.cg H.high H.reading
  have ht : i.val < 3 := by
    have h := P.cap_pos hi (index i)
    have hh : (i.val:ℝ) < 3 := by linarith only [h,P.ep]
    exact_mod_cast hh
  refine ⟨⟨i.val,ht⟩,b,hb,hb',?_⟩
  apply lt_of_mul_lt_mul_left _ P.ep.le
  have heq : probe P.A P.e-P.p₀ = 2*P.e/3 := by unfold probe e; ring
  have hea : probe P.A P.e-P.A = 5*P.e/3 := by unfold probe; ring
  rw [heq,hea] at he
  linarith only [he]

end Conditions

end Point

end
end SPR.N8.TailPeak
