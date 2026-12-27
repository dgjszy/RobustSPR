import SPR.N9.FreeFees.Span

/-!
# Use a common short length in the two terms of the premium
-/

noncomputable section
namespace SPR.N9.FreeFees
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
open FreeGradient
variable {H : ℕ} {c : Budget}

def feeBase (v : State) (jm dist : ℕ) :=
  scale + divD dist (mulU jm (scale + mulU v.Q (jm + dist)))

theorem span_incr {x X j q : ℝ} (hx : 0 ≤ x) (he : x ≤ X) (hj : 0 < j) (hq : 0 < q) :
    x / (j * (1 + q * (j + x))) ≤ X / (j * (1 + q * (j + X))) := by
  have := hx.trans he
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_nonneg (sub_nonneg.mpr he)
    (show 0 ≤ j * (1 + q * j) by positivity)]

theorem fee_extra (h : Fits v t) (r : First f t) (u : Second p t) (b : Third a t) :
    val (feeBase v (upperJ a p) (dist v f a)) ≤ t.extra := by
  have hn := nn (dist v f a)
  have hu := cap_upper b u
  have hd := add_pos_of_pos_of_nonneg t.cap_pos hn
  have hp := add_pos one_pos (mul_pos t.Qp hd)
  have hh := prod_upper hu (addU unit.ge (prod_upper h.Q
    (addU hu (le_refl (val (dist v f a)))) hd.le)) hp.le
  rw [t.extra_exact]
  exact addL unit.le ((ratio_lower le_rfl hh (mul_pos t.cap_pos hp)).trans
    (span_incr hn (span_min h r b) t.cap_pos t.Qp))

def feeRisk (v : State) (f : FreeCalc.Range) (jm : ℕ) :=
  scale + divD (divD f.t v.S - jm) (mulU jm (scale + v.Q))

theorem fee_risk (h : Fits v t) (r : First f t) (u : Second p t) (b : Third a t) :
    val (feeRisk v f (upperJ a p)) ≤ t.price := by
  have hu := cap_upper b u
  have hp := add_pos one_pos (mul_pos t.Qp t.Pp)
  have hh := (mul_le_of_le_one_right t.Qp.le t.Po.le).trans h.Q
  rw [t.price_exact]
  exact addL unit.le (ratio_lower (diff_lower (ratio_min h r) hu t.cap_le)
    (prod_upper hu (addU unit.ge hh) hp.le) (mul_pos t.cap_pos hp))


end SPR.N9.FreeFees
end
