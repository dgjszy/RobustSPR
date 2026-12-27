import SPR.N9.SingleEnclosure.Mass

/-!
# Fourth - contact enclosures and necessary guards
-/

noncomputable section
namespace SPR.N9.SingleEnclosure
open SingleScale (Layout)
open SingleCalc Dyadic WindowProof

structure Second (w : Fourth) (t : Layout) : Prop where
  fac : val w.fac ≤ t.overhead
  fac1 : 1 ≤ val w.fac
  s : val w.s ≤ t.σ
  U : t.o ≤ val w.U
  bill : val w.bill ≤ t.fee
  tau : (1 - t.η) * (t.κ / (1 - t.κ)) < val w.tau
  tp : 0 < val w.tau
  B : t.b < val w.B
  Q : t.q ≤ val w.Q
  Qu : val w.Q ≤ 1 / 2
  R : t.r ≤ val w.R
  Ru : val w.R ≤ 1 / 2
  mass : t.μ ≤ val w.mass

variable {v : State} {t : Layout} {f : Early}
variable (u : Laws t) (a : Fits v t) (h : First f t)
include u a h

theorem second : Second (fourth v f) t := by
  refine ⟨factor_le a h,factor_pos v f,new_s u a h,new_U u a h,
    bill_le a h,tau u a h,tau_pos u a h,new_B u a h,
    new_Q u a h,?_,new_R u a h,?_,mass u a h⟩
  · exact (left _ _).trans ((left _ _).trans h.Qu)
  exact (left _ _).trans half_unit.le

theorem pass_fourth : passFourth v f (fourth v f) = true := by
  have b := second u a h
  simp only [passFourth,Bool.and_eq_true,and_assoc]
  exact ⟨nonempty (t.fee_pos.trans (rem u a h)),fit b.s h.S,below b.s u.σ1,
    fit a.u b.U,positive' t.sigp h.S,nonempty b.tp,
    nonempty (bot_pos u a h),strict' h.b b.B⟩

end SPR.N9.SingleEnclosure
end
