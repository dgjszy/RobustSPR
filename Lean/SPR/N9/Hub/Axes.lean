import SPR.N9.Hub.Roots
import SPR.N9.Hub.Layout
import SPR.N9.Pivot.Products

/-!
# Products at the same scale as the lower-even upper-odd spectrum
-/

namespace SPR.N9.Hub

noncomputable section


open Polynomial Bands Ratio Short

namespace Block

variable (B : Block)

open SPR.N8.Central

abbrev amp := B.P.coeff 4 * B.F.coeff 4

theorem two_fours (r s h l : ℝ) : (-r)*(-s)*(-h)*(-l) = r*s*h*l := by ring

theorem even_at (t : ℝ) :
    B.P.eval t * B.F.eval t = B.amp * evenProduct B.shape t := by
  rw [P,F,amp,P,F,B.valid.weak_eval,B.valid.edge_eval]
  have he (a b c d : ℝ) : (t-a)*(t-b)*(t-c)*(t-d) = (a-t)*(b-t)*(c-t)*(d-t) := by
    rw [← neg_sub a t,← neg_sub b t,← neg_sub c t,← neg_sub d t,two_fours]
  rw [he,he (B.D.z false false 0)]
  exact mul_mul_mul_comm _ _ _ _

theorem join (m : ℝ) (f : ℝ → ℝ)
    (h : ∀ t, (B.D.P true).eval t = m * ((B.c - t) * (B.d - t) * (B.j - t)) * f t) :
    Pivot.Values B.shape B.S B.amp (fun t ↦ m * B.H.coeff 4 * f t * (B.o-t)) := by
  constructor
  intro t
  rw [S,Data.Q,eval_add,eval_mul,eval_mul,eval_mul,eval_X]
  change B.P.eval t * B.F.eval t + t * (B.D.P true).eval t * B.H.eval t = _
  rw [B.even_at,h,H,B.valid.edge_eval true true]
  congr 1
  have he (a b c d : ℝ) : (t-a)*(t-b)*(t-c)*(t-d) = (a-t)*(b-t)*(c-t)*(d-t) := by
    rw [← neg_sub a t,← neg_sub b t,← neg_sub c t,← neg_sub d t,two_fours]
  rw [he]
  change t * (m * ((B.c - t) * (B.d - t) * (B.j - t)) * f t) * (B.H.coeff 4 *
    ((B.ξ-t)*(B.β-t)*(B.N-t)*(B.o-t))) = m * B.H.coeff 4 * f t * (B.o-t) *
      (t * ((B.c-t)*(B.d-t)*(B.j-t)) * ((B.ξ-t)*(B.β-t)*(B.N-t)))
  ac_rfl

theorem four : SPR.N8.Middle.Four B.P B.r B.s B.h B.l :=
  ⟨B.valid.hi,B.shape.rs,B.shape.sx.trans (B.shape.xy.trans B.shape.yh),
    B.shape.hl,B.valid.weak 1 (by decide) (by decide) (by decide),
    B.valid.weak 3 (by decide) (by decide) (by decide),
    B.valid.weak 5 (by decide) (by decide) (by decide),
    B.valid.weak 7 (by decide) (by decide) (by decide)⟩

theorem zu : B.S.eval B.u = 0 := B.mid.zero false true (by decide) (by decide)
theorem zv : B.S.eval B.v = 0 := B.mid₂.zero false true (by decide) (by decide)

end Block

end
end SPR.N9.Hub

