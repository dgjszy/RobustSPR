import SPR.N9.FreeRates.Mix

/-!
# Joint lower estimates for the mass, its scaled value and the fifth increment
-/

noncomputable section
namespace SPR.N9.FreeRates
open Dyadic FreeCalc FreeUnit WindowProof
open SingleCalc (pre post sqD sqU rootD rootU)
open SingleEnclosure (left right hi_left hi_right strict strict' below_one nonempty subp positive_one sqL sqH)
open WindowCalc (cap)
open FreeBounds
variable {v : State} {t : FreeUnit.Chart} {f : FreeCalc.Range} {p : Gaps} {a : Axes}
open FreeCells
variable {j : Head} {y : Prices}

theorem theta_min (u : Second p t) :
    val (scale - divU (mulU p.kap p.h) p.ds) ≤ t.θ := by
  refine sub_clamp t.θp.le unit.le (ratio_upper (prod_upper u.kap u.h t.Hp.le) u.ds u.dsp) ?_
  exact sub_le_comm.mp ((le_div_iff₀' t.Pₐp).mpr t.odd_scale.le)

theorem amount (j : Head) (h : Fits v t) (r : First f t) (u : Second p t) (b : Third a t) :
    val (prices v f p a j).V ≤ t.mass := by
  have hc := addL (addL unit.le u.AA) h.x
  have ht := (ratio_lower (theta_min u) h.S t.sp).trans ((div_le_iff₀' t.sp).mpr t.mass_s.le)
  exact lower_hi (lower_hi ((addL unit.le b.rlo).trans t.mass_room) ht)
    ((right _ _).trans (mix_right h r b hc))

theorem amount_scaled (j : Head) (h : Fits v t) (r : First f t) (u : Second p t)
    (b : Third a t) : val (prices v f p a j).Vs ≤ t.S * t.mass :=
  lower_hi (lower_hi (prod_lower u.s (amount j h r u b)) ((theta_min u).trans t.mass_s.le))
    (mix_scaled h r u b (addL (addL unit.le u.AA) h.x))


end SPR.N9.FreeRates
end
