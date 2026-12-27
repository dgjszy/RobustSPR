import SPR.N9.LastSeven.Start

/-!
# Two polynomials which agree at both low roots
-/
namespace SPR.N9.LastSeven.Face
noncomputable section

open Polynomial SPR.General SPR.General.RadiusBound Bands Normal Limit
open scoped Topology
variable (M : Face)

def base (t : ℝ) := (M.i-t)*(M.h-t)*(M.k-t)*(M.l-t)*(M.n-t)
def early (t : ℝ) := M.κ*((M.c-t)*(M.ξ-t)-(M.r-t)*(M.s-t))
def late (t : ℝ) := M.σ*((M.d-t)*(M.j-t)*(M.z-t))*M.price t

theorem C_at (t : ℝ) :
    M.Cw.eval t = M.σ*((M.d-t)*(M.j-t)*(M.z-t))*(M.c-t) := by
  rw [M.weakC]
  simp only [← neg_sub t M.c,← neg_sub t M.d,← neg_sub t M.j,← neg_sub t M.z,
    neg_mul,mul_neg,neg_neg]
  ac_rfl

theorem expression (t : ℝ) (e : Bool) : (M.reduced e).eval t +
    M.κ*(M.r-t)*(M.s-t)*M.base t = M.Cw.eval t*(M.H e).eval t := by
  rw [M.lowerEval]
  unfold base
  simp only [← neg_sub t M.r,← neg_sub t M.s,← neg_sub t M.h,← neg_sub t M.l,
    ← neg_sub t M.i,← neg_sub t M.k,← neg_sub t M.n,neg_mul,mul_neg,neg_neg]
  rw [add_comm _ (M.Cw.eval t*_ ),add_assoc]
  conv_rhs => rw [← add_zero (M.Cw.eval t*_)]
  congr 1
  exact add_neg_eq_zero.mpr (by ac_rfl)

theorem line_eq (t : ℝ) :
    (M.reduced true).eval t - M.early t*M.base t =
      (M.c-t)*(M.ξ-t)*(M.late t-M.κ*M.base t) := by
  have he := M.expression t true
  rw [M.C_at,M.hh] at he
  simp only [early,late]
  rw [eq_sub_iff_add_eq.mpr he]
  ring

end
end SPR.N9.LastSeven.Face
