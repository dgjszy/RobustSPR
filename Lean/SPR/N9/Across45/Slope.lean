import SPR.N9.Across45.Place

/-!
# Price of the true odd ratio at every point above the lower even root
-/
namespace SPR.N9.Across45.Layout
noncomputable section

open Polynomial Normal Bands Ratio
variable (L : Layout)

namespace Inside
variable {L} {t : ℝ} (I : L.Inside t)

theorem val_v : 0 < L.F.eval L.v :=
  L.ok.third false false (L.iβ.trans L.βv) L.vk

theorem upper_v : 0 < L.H₁.eval L.v :=
  L.ok.third true true L.βv L.vN

include I

theorem at_probe : L.P.eval t * (-L.F.eval t) ≤ t * L.T.eval t * L.H.eval t := by
  have h := (L.ok.sheet false false).nonneg t I.pos.le
  rw [Normal.Data.Q,eval_add,eval_mul,eval_mul,eval_mul,eval_X] at h
  change 0 ≤ L.P.eval t * L.F.eval t + t * L.T.eval t * L.H.eval t at h
  linarith only [h]

theorem loss :
    Real.log (L.H₁.eval t) - Real.log (L.H.eval t) ≤
      step L.v t 0 + growth L.v t L.T + growth L.v t L.H₁ -
        growth L.v t L.P - growth L.v t L.F := by
  have h : 0 < L.P.eval L.v := L.early₂.sign false
  have h' : L.T.eval L.v < 0 := L.early₂.sign true
  have he := L.early₂.balance_row false true (by decide) (by decide)
  simp only [eval_mul,eval_X] at he
  change L.P.eval L.v*L.F.eval L.v = -(L.v*L.T.eval L.v*L.H₁.eval L.v) at he
  have hr := congrArg Real.log he
  have h₀ := Real.log_le_log (mul_pos I.peval (neg_pos.mpr I.feval)) I.at_probe
  rw [Real.log_mul h.ne' val_v.ne',Real.log_neg_eq_log,
    Real.log_mul (mul_ne_zero L.vpos.ne' h'.ne) upper_v.ne',Real.log_mul L.vpos.ne' h'.ne] at hr
  rw [Real.log_mul I.peval.ne' (neg_pos.mpr I.feval).ne',Real.log_neg_eq_log,
    Real.log_mul (mul_pos I.pos I.teval).ne' I.heval.ne',
    Real.log_mul I.pos.ne' I.teval.ne'] at h₀
  simp only [step,sub_zero,growth,changeLog]
  linarith only [hr,h₀]
end Inside

end
end SPR.N9.Across45.Layout
