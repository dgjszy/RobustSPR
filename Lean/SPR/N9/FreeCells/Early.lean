import SPR.N9.FreeBounds.Product
import SPR.N9.FreeCalc.Head

/-!
# Keeping both appearances of E at the very same upper endpoint
-/

noncomputable section
namespace SPR.N9.FreeCells
open Dyadic FreeCalc FreeUnit WindowProof
open SingleCalc (pre post sqD sqU rootD rootU)
open SingleEnclosure (left right hi_left hi_right strict strict' below_one nonempty subp positive_one sqL sqH)
open WindowCalc (cap)
open FreeBounds
variable {v : State} {t : FreeUnit.Chart} {f : FreeCalc.Range} {p : Gaps} {a : Axes}

/-- Actual multiplier on the left of the earliest product inequality. -/
def early (t : FreeUnit.Chart) := max t.ξ ((1 - t.β / t.i) / 2)

theorem joint_ratio (h : Fits v t) (r : First f t) :
    t.E * (t.Q + t.a) / (t.q + t.E + t.a) ≤
    val f.E * (val v.Q + val f.A) / (1 + val v.Q + val f.E + val f.A) := by
  have hh := pair_step r.E (add_le_add h.Q r.A.le) (le_refl (0:ℝ))
    t.Ep.le (add_pos t.Qp t.ap).le le_rfl
  simp only [add_zero] at hh
  rw [t.q_eq,show 1 + t.Q + t.E + t.a = 1 + (t.Q + t.a) + t.E by ring,
    show 1 + val v.Q + val f.E + val f.A = 1 + (val v.Q + val f.A) + val f.E by ring]
  exact hh

theorem early_joint (h : Fits v t) (r : First f t) :
    (t.η + t.u) * ((1 - t.w) * (1 + val v.Q + val f.E + val f.A) * early t) ≤
      t.b * val f.E * t.T * (val v.Q + val f.A) * t.q := by
  have hl : (t.η + t.u) * (1 - t.w) * early t ≤ t.b * t.T * t.q*
      (t.E * (t.Q + t.a) / (t.q + t.E + t.a)) := by
    rw [← mul_div_assoc,le_div_iff₀ (add_pos (add_pos t.qp t.Ep) t.ap)]
    have hh := t.early_cap
    rw [← t.bE] at hh
    rw [early,← t.bE]
    linarith only [hh]
  have hg := hl.trans (mul_le_mul_of_nonneg_left (joint_ratio h r)
    (mul_pos (mul_pos t.bp t.tp) t.qp).le)
  rw [← mul_div_assoc,le_div_iff₀ (by have := nn v.Q; have := nn f.E; have := nn f.A; positivity)] at hg
  linarith only [hg]


end SPR.N9.FreeCells
end
