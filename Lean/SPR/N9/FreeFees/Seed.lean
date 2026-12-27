import SPR.N9.FreeFees.Span

/-!
# The same height ratio at the fifth contact and its J correction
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

def principal (f : FreeCalc.Range) (j : Head) (H : ℕ) :=
  mulD j.alpha (divD f.e (f.e + H))

def seed (f : FreeCalc.Range) (p : Gaps) (a : Axes) (j : Head) (H : ℕ) :=
  mulD j.alpha (divD (f.e + hi (divD f.t (upperJ a p)) p.s) (f.e + H))

theorem principal_low (r : First f t) (d : Fourth j t) (hl : t.L ≤ val H) :
    val (principal f j H) ≤ t.α * t.heightRatio :=
  prod_lower d.alpha (lower_of_pair r.e hl t.Lp.le)

theorem short_height (r : First f t) : val (divD f.r f.k) ≤ t.heightRatio := by
  have he := upfrac r.r (nn _) one_pos
  refine le_trans ?_ (he.trans t.height_lower.le)
  apply ratio_lower le_rfl _ (add_pos_of_pos_of_nonneg one_pos (nn _))
  rw [FreeCalc.Range.k,sum,unit]

theorem beam_min (r : First f t) (u : Second p t) (b : Third a t) :
    val (hi (divD f.t (upperJ a p)) p.s) ≤ t.T / t.J := by
  apply lower_hi (ratio_lower r.t0 (J_upper b u) t.Jp)
  exact u.s.trans ((le_div_iff₀' t.Jp).mpr t.JS.le)

theorem seed_low (r : First f t) (u : Second p t) (b : Third a t)
    (d : Fourth j t) (hl : t.L ≤ val H) :
    val (seed f p a j H) ≤ t.α * ((t.E + t.T / t.J) / (t.E + t.L)) := by
  have he := (div_lt_one t.Jp).mpr t.TJ
  have hp := add_pos_of_nonneg_of_pos (nn f.e) t.Lp
  refine prod_lower d.alpha ((ratio_lower (addL (le_refl (val f.e)) (beam_min r u b))
    (addU le_rfl hl) hp).trans ?_)
  rw [div_le_div_iff₀ hp (add_pos t.Ep t.Lp)]
  linarith only [mul_nonneg (sub_nonneg.mpr r.e) (sub_nonneg.mpr (he.trans t.lo).le)]


end SPR.N9.FreeFees
end
