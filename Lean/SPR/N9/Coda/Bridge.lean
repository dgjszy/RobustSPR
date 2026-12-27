import SPR.N9.Coda.Lower
import SPR.N9.PeakPlace.Harmonic

/-!
# One common amplitude for both axes and every monomial
-/
namespace SPR.N9.Coda
noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Scale44

namespace Frame
variable (L : Frame)

variable (A : L.Form)

def box : PeakPlace.Box :=
  ⟨L.τ,L.x,L.y,L.r,L.c,L.s,L.d,L.h,L.j,L.l,L.z,A.Λ,L.first.pos,L.layout.head,
    L.layout.ra.trans (L.ab.trans L.layout.bc),L.layout.cs,L.layout.sd,L.layout.dx,
    L.xy,L.yh,L.layout.hj,L.layout.jl,L.lz,A.lp,A.J,
    fun i => L.P.coeff 4*L.E.coeff i.val/L.Q.coeff 9,
    fun i => L.Y.coeff 4*L.V.coeff i.val/L.Q.coeff 9,
    fun _ => div_nonneg (mul_nonneg (L.ok.lead _).le (L.ok.widths _ _)) L.top.le,
    fun _ => div_nonneg (mul_nonneg (L.ok.lead _).le (L.ok.widths _ _)) L.top.le⟩

theorem Q0 (t : ℝ) : L.Q.eval t = L.Q.coeff 9 * (L.box A).S t := A.val t

theorem even_raw (t : ℝ) :
    L.P.eval t = -(L.P.coeff 4 * (L.box A).X t) := by
  rw [L.ok.weak_eval]
  change L.P.coeff 4*((t-L.r)*(t-L.s)*(t-L.h)*(t-L.l)) =
    -(L.P.coeff 4*((t-L.r)*(t-L.s)*(t-L.h)*(L.l-t)))
  ring

theorem odd_raw (t : ℝ) :
    t * L.Y.eval t = -(L.Y.coeff 4 * (L.box A).T t) := by
  rw [L.ok.weak_eval]
  change t*(L.Y.coeff 4*((t-L.c)*(t-L.d)*(t-L.j)*(t-L.z))) =
    -(L.Y.coeff 4*(t*(t-L.c)*(t-L.d)*(t-L.j)*(L.z-t)))
  ring

theorem e_deg : L.E.natDegree ≤ 4 :=
  natDegree_sub_le _ _ |>.trans (max_le (L.ok.edge _ _) (L.ok.edge _ _))

theorem even_sum (t : ℝ) :
    L.Q.coeff 9 * (∑ i, (L.box A).even i t) = -(L.P.eval t*L.E.eval t) := by
  rw [L.even_raw A,neg_mul,neg_neg,eval_eq_sum_range' (show L.E.natDegree < 5 from
    Nat.lt_succ_of_le L.e_deg),← Fin.sum_univ_eq_sum_range,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change L.Q.coeff 9 * (L.P.coeff 4*L.E.coeff i.val/L.Q.coeff 9*
    ((L.box A).X t*t^i.val)) = _
  have := L.top
  field_simp

theorem odd_sum (t : ℝ) :
    L.Q.coeff 9 * (∑ i, (L.box A).odd i t) = -(t*L.Y.eval t*L.V.eval t) := by
  rw [L.odd_raw A,neg_mul,neg_neg,eval_eq_sum_range' (show L.V.natDegree < 4 from
    Nat.lt_succ_of_le L.degree),← Fin.sum_univ_eq_sum_range,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change L.Q.coeff 9 * (L.Y.coeff 4*L.V.coeff i.val/L.Q.coeff 9*
    ((L.box A).T t*t^i.val)) = _
  have := L.top
  field_simp

end Frame
end
end SPR.N9.Coda
