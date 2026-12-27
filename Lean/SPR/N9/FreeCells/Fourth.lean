import SPR.N9.FreeCells.Gain
import SPR.N9.FreeCells.Quotient

/-!
# Survival of the head guards including the strict mass and increment tests
-/

noncomputable section
namespace SPR.N9.FreeCells
open Dyadic FreeCalc FreeUnit WindowProof
open SingleCalc (pre post sqD sqU rootD rootU)
open SingleEnclosure (left right hi_left hi_right strict strict' below_one nonempty subp positive_one sqL sqH)
open WindowCalc (cap)
open FreeBounds
variable {v : State} {t : FreeUnit.Chart} {f : FreeCalc.Range} {p : Gaps} {a : Axes}

structure Fourth (j : Head) (t : FreeUnit.Chart) : Prop extends Shift j t where
  nu : t.ν ≤ val j.nu
  alpha : val j.alpha ≤ t.α
  mass : t.μ ≤ val j.mass
  delta : val j.delta ≤ t.Δ

theorem adjusted_mass {j : Head} (h : Fits v t) (r : First f t)
    (b : Third a t) (d : Shift j t) :
    t.μ ≤ val (if cmin v a == 0 then a.mass else
      lo a.mass (divU (scale + (divU j.X (cmin v a) - divD j.X f.I))
        (2 * scale + mulD j.eta (divD scale (cmin v a) + divD (2 * scale) (scale + v.Q))))) := by
  split
  · exact b.mass
  rename_i hh
  have hp := positive.mpr (Nat.pos_of_ne_zero (by simpa using hh : cmin v a ≠ 0))
  exact upper_lo b.mass (mass_up h r hp (c_lower h b) d.X d.eta)

set_option maxRecDepth 4000 in
theorem fourth (h : Fits v t) (r : First f t) (u : Second p t) (b : Third a t) :
    Fourth (FreeCalc.head v f p a) t := by
  have d := shifted h r u b
  have hn := nu_upper b d
  have hm := adjusted_mass h r b d
  have hd := delta_low h b d.eta
  refine ⟨d,?_,gain_lower h r u b,?_,?_⟩
  · dsimp only [FreeCalc.head] at hn ⊢
    exact hn
  · dsimp only [FreeCalc.head] at hm ⊢
    exact hm
  · dsimp only [FreeCalc.head] at hd ⊢
    exact hd

theorem pass_fourth {j : Head} (h : Fits v t) (d : Fourth j t) :
    passHead v j = true := by
  simp only [passHead,Bool.and_eq_true,and_assoc]
  exact ⟨fit d.eta d.etaU,strict h.need d.mass,strict (d.delta.trans_lt t.delta_limit) d.X⟩


end SPR.N9.FreeCells
end
