import SPR.N9.Twin66.Marked

/-!
# The original divided spectrum and its endpoints
-/
namespace SPR.N9.Twin66
noncomputable section

open Polynomial Bands Ratio Normal Quartet Hermite66
open SPR.N8.Middle (Width)
variable {L : Frame}

structure Quotient (L : Frame) where
  q : ℝ[X]
  poly : L.Q = ((X-C L.u)*(X-C L.v))^2 * q
  valid : Sheet q 5

theorem quotient (L : Frame) : Nonempty (Quotient L) := by
  have hr : StrictMono ![L.u,L.v] := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    exact L.uv
  have hp (i : Fin 2) : 0 < ![L.u,L.v] i :=
    L.up.trans_le (hr.monotone (Fin.zero_le i))
  have hz (i : Fin 2) : L.Q.eval (![L.u,L.v] i) = 0 := by
    fin_cases i
    · exact L.a₁.zero _ _ (by decide) (by decide)
    exact L.a₂.zero _ _ (by decide) (by decide)
  obtain ⟨q,hq,h⟩ := Sheet.divide (m := 5) (L.ok.sheet false true) hr.injective hp hz
  refine ⟨⟨q,?_,h⟩⟩
  simpa only [SPR.General.RadiusBound.nodeProduct,Fin.prod_univ_two,Matrix.cons_val_zero,
    Matrix.cons_val_one] using hq

namespace Quotient
variable (B : Quotient L)

theorem read (t : ℝ) : L.Q.eval t = L.U t ^ 2 * B.q.eval t := by
  rw [B.poly]
  simp only [eval_mul,eval_pow,eval_sub,eval_X,eval_C,Frame.U]

theorem top : B.q.coeff 5 = 1 + L.W.coeff 4 := by
  have hd := natDegree_mul_le.trans (Nat.add_le_add (L.ok.deg false) (L.ok.edge false false))
  have hq : L.Q.coeff 9 = 1 + L.W.coeff 4 := by
    rw [Frame.Q,Data.Q,coeff_add,coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by decide : 4+4 < 9)),
      zero_add,mul_assoc,coeff_X_mul,coeff_mul_add_eq_of_natDegree_le (L.ok.deg true)
        (L.ok.edge true true),L.weak,one_mul,Frame.W,Data.W,coeff_sub,L.monic]
    ring
  have hp : Monic (((X-C L.u)*(X-C L.v))^2) :=
    ((monic_X_sub_C _).mul (monic_X_sub_C _)).pow _
  have hn : (((X-C L.u)*(X-C L.v))^2).natDegree = 4 := by
    rw [natDegree_pow,natDegree_mul (monic_X_sub_C _).ne_zero (monic_X_sub_C _).ne_zero,
      natDegree_X_sub_C,natDegree_X_sub_C]
  rw [B.poly,show 9 = 4+5 by rfl,coeff_mul_add_eq_of_natDegree_le hn.le B.valid.degree,
    ← hn,hp.coeff_natDegree,one_mul,hn] at hq
  exact hq

end Quotient

end
end SPR.N9.Twin66
