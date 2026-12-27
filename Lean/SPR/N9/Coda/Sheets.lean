import SPR.N9.Coda.Bridge

/-!
# The three probes on the opposite-corner spectrum and the two adjacent ones
-/
namespace SPR.N9.Coda
noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Scale44

namespace Frame
variable (L : Frame)

variable (A : L.Form)
theorem q10 (t : ℝ) :
    (L.D.Q true false).eval t =
      L.Q.coeff 9*((L.box A).S t-∑ i, (L.box A).even i t) := by
  rw [mul_sub,← L.Q0 A,L.even_sum A]
  simp only [Q,P,E,Data.Q,Data.W,eval_add,eval_mul,eval_X,eval_sub]
  ring

theorem q01 (t : ℝ) :
    (L.D.Q false true).eval t =
      L.Q.coeff 9*((L.box A).S t-∑ i, (L.box A).odd i t) := by
  rw [mul_sub,← L.Q0 A,L.odd_sum A]
  simp only [Q,Y,V,Data.Q,Data.W,eval_add,eval_mul,eval_X,eval_sub]
  ring

theorem q11 (t : ℝ) :
    (L.D.Q true true).eval t = L.Q.coeff 9*(L.box A).K t := by
  rw [PeakPlace.Box.K,mul_sub,← L.q10 A,L.odd_sum A]
  simp only [Y,V,Data.Q,Data.W,eval_add,eval_mul,eval_X,eval_sub]
  ring

theorem both0 : 0 < (L.D.Q true true).eval 0 := by
  simp only [Data.Q,eval_mul,eval_add,eval_X,zero_mul,add_zero]
  exact mul_pos (L.ok.start _) (L.ok.initial _ _)

theorem properties : (L.box A).Sheets := by
  constructor
  · intro t ht
    have hh := (L.ok.sheet true false).nonneg t ht.le
    rw [L.q10 A] at hh
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hh L.top)
  · intro t ht
    have hh := (L.ok.sheet false true).nonneg t ht.le
    rw [L.q01 A] at hh
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hh L.top)
  · intro t ht
    have hh := (L.ok.sheet true true).nonneg t ht.le
    rw [L.q11 A] at hh
    exact nonneg_of_mul_nonneg_right hh L.top
  · refine ⟨C (L.Q.coeff 9)⁻¹*L.D.Q true true,mul_ne_zero
      (C_ne_zero.mpr (inv_ne_zero L.top.ne')) ?_,fun t => ?_⟩
    · intro h
      have hh := L.both0
      rw [h,eval_zero] at hh
      exact lt_irrefl _ hh
    · rw [eval_mul,eval_C,L.q11 A,inv_mul_cancel_left₀ L.top.ne']
  · refine ⟨L.u,L.v,L.ju,L.uv,L.vl,?_,?_⟩
    · exact (mul_eq_zero.mp ((L.q11 A L.u).symm.trans
        (L.near.zero _ _ (by decide) (by decide)))).resolve_left L.top.ne'
    · exact (mul_eq_zero.mp ((L.q11 A L.v).symm.trans
        (L.far.zero _ _ (by decide) (by decide)))).resolve_left L.top.ne'

end Frame
end
end SPR.N9.Coda
