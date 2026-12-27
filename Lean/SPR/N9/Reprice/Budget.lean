import SPR.N9.Reprice.Fact
import SPR.N9.Terminal.Paired

/-!
# Two combined factors paid by the same fourteen roots
-/
namespace SPR.N9.Reprice
noncomputable section

open Polynomial SecPair PairJet PairWidth Terminal

variable (T : Package)

def coverD := T.P.shift T.ρ * T.P.shift T.π * T.P.shift T.P.Y *
  T.P.shift T.P.i * jet T.P.toSpan T.D

def coverE := T.P.X * T.P.shift T.ξ * T.P.shift T.K *
  (T.P.shift T.P.Y * T.P.shift T.P.i * T.P.shift T.P.α^2)

theorem paid_at {L : Rates} (h : Readings T.P T.ρ T.π L) (b : Bool)
    (fee : ∀ z, T.P.p ≤ z → T.D.eval z ≤
      T.P.G.a/(T.P.G.d+T.P.I)*(z-T.P.α)*(z-T.ξ)*(z-T.K)*z) :
    val (coverD T) b ≤ val (coverE T) b * (T.P.G.a/(T.P.G.d+T.P.I)*T.P.bill L b) := by
  have hρ := T.P.away (T.ρK.trans T.Kp) b
  have hπ := T.P.away T.πp b
  have hi := T.P.away T.P.ip b
  have hy := T.P.away T.P.Yp b
  have hα := sub_pos.mpr (T.P.αp.trans_le (T.P.lower b))
  have hx := mul_le_mul_of_nonneg_left (fee _ (T.P.lower b))
    (mul_pos (mul_pos (mul_pos hρ hπ) hy) hi).le
  rw [h.price]
  simp only [coverD,coverE,val_mul,SecPair.val_pow,Span.val_shift,Span.val_X,
    (reads T.P.toSpan b T.D).1] at hx ⊢
  have hI := add_pos T.P.G.dp T.P.Ip
  field_simp at hx ⊢
  linarith only [hx]

theorem combine (hs : T.s = 1) (hA : T.A = 1) (hk : T.k = 0)
    (L : Rates) (h : T.E = PairWidth.expand T.P L) :
    coverD T*T.P.fcn + coverE T*factor T.P L = T.det := by
  have h₁ : coverD T*T.P.fcn = T.evenPart*jet T.P.toSpan T.D := by
    calc
      _ = T.evenPart*jet T.P.toSpan T.D *
          (T.P.shift T.P.Y*(T.P.shift T.P.Y)⁻¹)*(T.P.shift T.P.i*(T.P.shift T.P.i)⁻¹) := by
        unfold coverD Stage.fcn Package.evenPart
        ring
      _ = _ := by rw [T.P.inverse T.P.Yp,T.P.inverse T.P.ip,mul_one,mul_one]
  rw [h₁,Package.det,coverE,mul_assoc _ _ (factor T.P L),mul_comm _ (factor T.P L),
    restored,Package.oddPart,hs,hA,hk,Stage.tilt,const_one,const_zero,zero_mul,sub_zero,h]
  ring

end
end SPR.N9.Reprice
