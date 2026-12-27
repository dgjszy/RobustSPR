import SPR.N9.LastGrowth.First

/-!
# The common cubic factor of the lower even edge
-/
namespace SPR.N9.LastSeven.Face
noncomputable section

open Polynomial SPR.General SPR.General.RadiusBound Bands Normal Limit
open scoped Topology
open Ratio
variable (M : Face)

theorem cubic_edge : growth M.a M.g M.G = M.fee M.i + M.fee M.k + M.fee M.n := by
  let u : Fin 3 → ℝ := ![M.i,M.k,M.n]
  have hu : StrictMono u := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    · exact M.ig.trans M.gk
    exact M.axis false false (by decide : (2 : Fin 4) < 3)
  have hz : ∀ i, M.G.eval (u i) = 0 := by
    intro i
    rw [M.G_eval]
    fin_cases i <;> simp [u]
  rw [factor_growth hu.injective M.cubic hz M.Ga.ne M.Gg.ne',Fin.sum_univ_three]
  rfl

theorem low_read {t : ℝ} (ht : (M.reduced false).eval t = 0) :
    M.Xw.eval t*M.G.eval t = -(M.Cw.eval t*(M.H false).eval t) := by
  rw [reduced,eval_add,eval_mul,eval_mul] at ht
  exact eq_neg_of_add_eq_zero_left ht

theorem X_price : growth M.a M.g M.Xw + (M.fee M.i + M.fee M.k + M.fee M.n) =
    M.fee M.c + M.fee M.d + M.fee M.j + M.fee M.z +
    (M.fee M.η + M.fee M.B + M.fee M.L + M.fee M.o) := by
  have h₁ := M.low_read M.reducedZero
  have h₂ := M.low_read M.at_g
  have h₃ := mul_ne_zero M.Xa.ne' M.Ga.ne
  have h₄ := mul_ne_zero M.Xg.ne' M.Gg.ne'
  rw [h₁,neg_ne_zero] at h₃
  rw [h₂,neg_ne_zero] at h₄
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp h₃
  obtain ⟨hc,hd⟩ := mul_ne_zero_iff.mp h₄
  have he := congrArg₂ changeLog h₁ h₂
  rw [change_mul M.Xa.ne' M.Xg.ne' M.Ga.ne M.Gg.ne',change_neg,change_mul ha hc hb hd] at he
  have hx : growth M.a M.g M.Xw + growth M.a M.g M.G =
      growth M.a M.g M.Cw + growth M.a M.g (M.H false) := he
  rw [factor_growth (M.roots true).injective (M.deg true) (M.weak true) ha hc,
    factor_growth (M.axis true false).injective (M.edge true false) (M.root true false)
      hb hd,Fin.sum_univ_four,Fin.sum_univ_four,M.cubic_edge] at hx
  exact hx

end
end SPR.N9.LastSeven.Face
