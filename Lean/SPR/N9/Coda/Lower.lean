import SPR.N9.Coda.Layout
import SPR.N9.Coda.Cubic
import SPR.N9.Ratio.Residual

/-!
# The lower three-contact spectrum with its exact leading coefficient
-/
namespace SPR.N9.Coda
noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Scale44

namespace Frame
variable (L : Frame)

open SPR.General.RadiusBound

theorem leading : L.Q.coeff 9 = L.Y.coeff 4 * L.H.coeff 4 := by
  have hd := natDegree_mul_le.trans (Nat.add_le_add (L.ok.deg false) (L.ok.edge false false))
  rw [Q,Data.Q,coeff_add,coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by decide : 4 + 4 < 9)),
    zero_add,mul_assoc,coeff_X_mul,coeff_mul_add_eq_of_natDegree_le (L.ok.deg true)
      (L.ok.edge true false)]

theorem top : 0 < L.Q.coeff 9 :=
  L.leading.trans_gt (mul_pos (L.ok.lead _) (L.ok.top _ _))

structure Form where
  J : SPR.N8.Twin.Pair
  Λ : ℝ
  lp : 0 < Λ
  val : ∀ t, L.Q.eval t =
    L.Q.coeff 9*(((t-L.x)*(t-L.y))^2*((t-L.τ)^2*J.val t)*(t+Λ))

theorem lower : Nonempty L.Form := by
  have hm : StrictMono ![L.τ,L.x,L.y] := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    · exact L.τa.trans (L.ab.trans L.bx)
    exact L.xy
  have hp (i : Fin 3) : 0 < ![L.τ,L.x,L.y] i :=
    L.first.pos.trans_le (hm.monotone (Fin.zero_le i))
  have hz (i : Fin 3) : L.Q.eval (![L.τ,L.x,L.y] i) = 0 := by
    fin_cases i
    · exact L.first.zero _ _ (by decide) (by decide)
    · exact L.left.zero _ _ (by decide) (by decide)
    · exact L.right.zero _ _ (by decide) (by decide)
  obtain ⟨q,hq,hs⟩ := Sheet.divide (m := 3) (L.ok.sheet false false) hm.injective hp hz
  have h₀ : 0 < L.Q.eval 0 := by
    simp only [Q,Data.Q,eval_mul,eval_add,eval_X,zero_mul,add_zero]
    exact mul_pos (L.ok.start _) (L.ok.initial _ _)
  let f : Fin 3 → ℝ := ![L.τ,L.x,L.y]
  have hd : ((nodeProduct f)^2).natDegree = 6 := by
    rw [natDegree_pow,nodeProduct_degree,Fintype.card_fin]
  have hc : L.Q.coeff 9 = q.coeff 3 := by
    have hv := ((nodeProduct_monic f).pow 2).coeff_natDegree
    rw [hd] at hv
    rw [hq]
    change ((nodeProduct f)^2*q).coeff (6+3) = _
    rw [coeff_mul_add_eq_of_natDegree_le hd.le hs.degree,hv,one_mul]
  rw [hq,eval_mul,eval_pow] at h₀
  obtain ⟨A⟩ := cubic hs (hc.symm.trans_gt L.top) (pos_of_mul_pos_right h₀ (sq_nonneg _))
  refine ⟨⟨A.L,A.Λ,A.lp,fun t => ?_⟩⟩
  rw [hc,hq,eval_mul,eval_pow,eval_nodeProduct,Fin.prod_univ_three,A.val]
  change ((t-L.τ)*(t-L.x)*(t-L.y))^2*_ = _
  ring

end Frame
end
end SPR.N9.Coda
