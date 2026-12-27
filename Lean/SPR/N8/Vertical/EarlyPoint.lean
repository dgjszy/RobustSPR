import SPR.N8.Vertical.Stretch
import SPR.N8.Vertical.Disk

/-!
# A normalized early distance and the cost of the first middle contact
-/

namespace SPR.N8.Vertical

open Polynomial

noncomputable section

open Infinity Projection
open Horizontal (node Frame quadAt)

namespace Mapped

variable {S Q : ℝ[X]} {P : Sheets S Q} {F : Frame} {C : Residual F} (p : Mapped P C)

include p

open Horizontal (chi)

theorem first_point {x z : ℝ} (hz : chi P.c P.d x = z)
    (hx : x < P.d) (ht : z < 1) :
    (1 - z) ^ 2 * P.L.val x = P.L.val P.d * dist C.m C.e z ∧
    (1 - z) * x = P.d * (F.O - z) ∧
    (1 - z) * (P.u - x) = (P.d - P.u) * (F.u * F.k / F.s + z) := by
  have hv : -z+1*1 ≠ 0 := by linarith only [ht]
  have hh : x = node P.c P.d 1 (-z) 1 := by
    apply sub_eq_zero.mp
    apply mul_right_cancel₀ hv
    rw [Horizontal.node_id hx.ne hv,hz]
    ring
  have he := p.first.form hv
  rw [← hh] at he
  have h₁ := Horizontal.node_id (c := P.c) P.ud.ne hv
  have hu : chi P.c P.d P.u = -(F.u*F.k)/F.s := by
    rw [eq_div_iff F.sp.ne',mul_comm,p.u]
  rw [← hh,hu,neg_div] at h₁
  refine ⟨?_,?_,?_⟩
  · rw [show 1-z = -z+1*1 by ring,he]
    unfold dist quadAt
    ring
  · have hx' := congrArg (fun q => q*(-z+1*1)) hh
    dsimp only at hx'
    rw [node,div_mul_cancel₀ _ hv] at hx'
    linarith only [hx',show P.d*F.O = P.c by rw [← p.O,mul_div_cancel₀ _ P.dp.ne']]
  · linarith only [h₁]

end Mapped

end
end SPR.N8.Vertical
