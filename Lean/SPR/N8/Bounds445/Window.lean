import SPR.N8.Bounds445.Gain
import SPR.N8.Bounds445.Theta
import SPR.N8.Bounds445.MassBounds

/-!
# Lower bounds for the two debits at an arbitrary fixed sample
-/

namespace SPR.N8.Bounds445

noncomputable section

open Dyadic

open Scale44 Shared44 Projection445

namespace Fits

variable {P : Profile} {b : Cell} (h : Fits P b)

open Window445

variable {S : Window445.Sample P} {p : ℕ} (hp : val p = S.β)

include hp

theorem ptLo : Lo p S.β := hp.le
theorem ptHi : Hi p S.β := ⟨S.bp.le,hp.ge⟩

include h

theorem floor : Lo (b.floor p) S.D₁ := by
  have hl := ((keep₂.mul h.theta).mul ((ptHi hp).comp S.b1.le))
  have ha := hl.mul (Lo.one.add ((ptLo hp).mul h.inv))
  have hd : Hi (unit-down b.pLo (down p b.t)) S.den :=
    (h.pLo.mul ((ptLo hp).mul h.t)).comp (sub_nonneg.mp S.dp.le)
  apply ((ha.mul (h.gain hp)).div hd S.dp).to
  apply le_of_eq
  have hv := S.vp
  rw [Window445.Sample.D₁,Window445.Sample.D,Window445.Sample.fee]
  rw [show S.R/P.G.U = S.β*(P.G.t/P.G.U) by rw [Window445.Sample.R,mul_div_assoc]]
  have hd' := S.dp
  field_simp

theorem debit : Lo (b.debit p) S.debit :=
  (h.floor hp).div ((((ptLo hp).mul h.t).div h.M P.Mp).comp S.Y1.le)
    (sub_pos.mpr S.Y1)

theorem kUpper (V : Conditions P) : Hi (b.kUpper p) P.G.k := by
  unfold Cell.kUpper
  split
  · rename_i he
    have hx : S.β*P.G.v ≤ 2*P.xp := by
      have ht := (((ptHi hp).mul h.speed).le.trans (vle.mpr he)).trans (h.x.times 2).le
      simpa using ht
    have hu : P.xp = P.ξ := by
      have hh := mul_pos S.bp P.G.vp
      rcases max_choice P.ξ 0 with ha|ha
      · exact ha
      · change max P.ξ 0 = _ at ha
        unfold Profile.xp at hx
        linarith only [ha,hh,hx]
    have hr : S.R ≤ 2*P.U := by
      rw [hu,Profile.ξ,Geometry.v,← mul_div_assoc,← mul_div_assoc] at hx
      have ht := (div_le_div_iff₀ P.G.Jpos P.np).mp hx
      apply le_of_mul_le_mul_right _ P.G.Jpos
      exact (mul_le_mul_of_nonneg_left P.Jn.le S.Rp.le).trans ht
    have hh := S.demand (V.sample S)
    have hl : 0 ≤ S.lossAt S.D₁ := nonneg_of_mul_nonneg_right
      ((mul_nonneg S.Rp.le (sub_nonneg.mpr hr)).trans hh) P.Vp
    have hs : S.D₁ ≤ S.u^2 := (div_le_one (sq_pos_of_pos S.up)).mp (sub_nonneg.mp hl)
    have hc := loRoot S.up.le ((h.floor hp).to hs)
    exact Hi.one.sub hc S.u1.le |>.cross (ptLo hp) P.G.kp.le P.G.kl.le
      (by unfold Window445.Sample.u; exact le_of_eq (by ring))
  · exact Hi.one.to P.G.kp.le P.G.kl.le

end Fits

end
end SPR.N8.Bounds445
