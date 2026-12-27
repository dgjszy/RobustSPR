import SPR.N9.LastGrowth.Points

/-!
# Reading the true even width before taking logarithms
-/
namespace SPR.N9.LastSeven.Face
noncomputable section

open Polynomial SPR.General SPR.General.RadiusBound Bands Normal Limit
open scoped Topology
open Ratio
variable (M : Face)

def fee := step M.a M.g

theorem F_a : 0 < (M.F true).eval M.a := by
  have hr := M.ab.trans M.bρ
  have hp := M.aξ.trans M.ξπ
  have hk := M.ag.trans (M.gk.trans M.kγ)
  have hd := M.aN.trans M.Nδ
  rw [M.F_high,mul_assoc (_*_)]
  exact mul_pos (M.top false true) (mul_pos
    (mul_pos_of_neg_of_neg (sub_neg.mpr hr) (sub_neg.mpr hp))
    (mul_pos_of_neg_of_neg (sub_neg.mpr hk) (sub_neg.mpr hd)))

theorem E_at (t : ℝ) :
    M.E.eval t = (M.F true).eval t - t*M.G.eval t := by
  rw [E,Data.W,Model.low M,eval_sub,eval_mul,eval_X]

theorem E_price : growth M.a M.g M.E <
    M.fee M.ρ + M.fee M.π + M.fee M.γ + M.fee M.δ := by
  have ha : (M.F true).eval M.a ≤ M.E.eval M.a := by
    rw [M.E_at]; linarith only [mul_nonpos_of_nonneg_of_nonpos M.init M.Ga.le]
  have hg : M.E.eval M.g < (M.F true).eval M.g := by
    rw [M.E_at]; exact sub_lt_self _ (mul_pos M.gp M.Gg)
  have hp : 0 < M.E.eval M.g := M.positive_width false M.gp.le
  have hq := hp.trans hg
  have he : growth M.a M.g M.E < growth M.a M.g (M.F true) :=
    change_lt (M.F_a.trans_le ha) hp M.F_a hq
      (mul_lt_mul hg ha M.F_a hq.le)
  rw [factor_growth (M.axis false true).injective (M.edge false true)
    (M.root false true) M.F_a.ne' hq.ne',Fin.sum_univ_four] at he
  exact he

theorem upper_price : growth M.a M.g M.upper = growth M.a M.g M.Xw + growth M.a M.g M.E := by
  rw [growth,M.at_low M.at_g,M.at_low M.reducedZero]
  exact change_mul M.Xa.ne' M.Xg.ne' (M.positive_width false M.init).ne'
    (M.positive_width false M.gp.le).ne'

end
end SPR.N9.LastSeven.Face
