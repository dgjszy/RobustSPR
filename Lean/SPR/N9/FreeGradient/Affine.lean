import SPR.N9.FreeGradient.Sixth
import SPR.N9.FreeCalc.Tilt

/-!
# An affine strict inequality holds at one closed endpoint, even for a point interval
-/

noncomputable section
namespace SPR.N9.FreeGradient
open Dyadic FreeCalc FreeUnit WindowProof
open SingleCalc (pre post sqD sqU rootD rootU)
open SingleEnclosure (left right hi_left hi_right strict strict' below_one nonempty subp positive_one sqL sqH)
open WindowCalc (cap)
open FreeBounds
variable {v : State} {t : FreeUnit.Chart} {f : FreeCalc.Range} {p : Gaps} {a : Axes}
open FreeCells
variable {j : Head} {y : Prices}
open FreeRates
variable {z : Slope}

theorem affine_end {a b x l u : ℝ} (hl : l ≤ x) (hu : x ≤ u)
    (h : 0 < a + b * x) : 0 < a + b * l ∨ 0 < a + b * u := by
  rcases le_total 0 b with hb|hb
  · exact Or.inr (h.trans_le (add_le_add_right (mul_le_mul_of_nonneg_left hu hb) _))
  exact Or.inl (h.trans_le (add_le_add_right (mul_le_mul_of_nonpos_left hl hb) _))

def strip (t : FreeUnit.Chart) (x : ℝ) :=
  (t.g - t.adjusted) * (1 - x) + t.g * (x * (1 / t.ch) / (1 - t.D))

def offer (t : FreeUnit.Chart) (x : ℝ) :=
  t.S * (1 - x * t.paid) + t.adjusted * (1 - t.S)

theorem true_offer (h : t.adjusted ≤ t.g) : strip t t.m * t.R < offer t t.m := by
  have hd := sub_pos.mpr t.Do
  have hh : t.m * (1 / t.ch) / (1 - t.D) ≤ t.r₁ := by
    rw [div_le_iff₀ hd,← mul_div_assoc,mul_one,div_le_iff₀ (one_pos.trans t.ch_gt)]
    exact t.κ_share.le
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (add_le_add_right (mul_le_mul_of_nonneg_left hh t.g_pos.le) _) t.Rp.le) (t.tilt_bound h)

theorem at_end (r : First f t) (h : t.adjusted ≤ t.g) :
    strip t (val f.m) * t.R < offer t (val f.m) ∨
      strip t (val f.M) * t.R < offer t (val f.M) := by
  have eq : ∀ x, offer t x - strip t x * t.R =
      offer t 0 - strip t 0 * t.R+
        (offer t 1 - strip t 1 * t.R - (offer t 0 - strip t 0 * t.R)) * x := by
    intro x
    unfold offer strip
    ring
  have ha := sub_pos.mpr (true_offer h)
  rw [eq] at ha
  have hh := affine_end r.m r.M ha
  rw [← eq,← eq,sub_pos,sub_pos] at hh
  exact hh


end SPR.N9.FreeGradient
end
