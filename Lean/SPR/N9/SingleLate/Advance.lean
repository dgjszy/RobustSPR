import SPR.N9.SingleLate.Quote
import SPR.N9.SingleLate.TestPoint

/-!
# A single joint charge tightens both ends of four intervals

All of the new enclosures are derived from the same physical chart.
The carried term for the next fourth-contact bound is exactly the
lower estimate for D−X.
-/

noncomputable section
namespace SPR.N9.SingleLate
open SingleScale (Layout)
open SingleCalc Dyadic WindowProof SingleEnclosure
variable {v : State} {f : Early} {w : Fourth} {l : Ceiling} {p : Volume} {y : Charges}
variable {t : Layout} {q : Quote} {i : ℕ}

/-- Assemble a state before inserting the arithmetic expressions for its coordinates. -/
theorem assemble {a A b B c C d D e E f F g G q Q h k z j : ℕ}
    (ha : val a ≤ t.p) (hA : t.p ≤ val A) (hb : val b ≤ t.η) (hB : t.η ≤ val B)
    (hc : val c ≤ t.o) (hC : t.o ≤ val C) (hd : val d ≤ t.σ) (hD : t.σ ≤ val D)
    (he : val e ≤ t.X) (hE : t.X ≤ val E) (hf : val f ≤ t.I) (hF : t.I ≤ val F)
    (hg : val g ≤ t.M) (hG : t.M ≤ val G) (hf' : val F ≤ 1)
    (hq : val q ≤ t.q) (hQ : t.q ≤ val Q) (hq' : val Q ≤ 1 / 2)
    (hh : val h ≤ t.H) (hk : val k ≤ t.K) (hz : val z ≤ t.Z) (hj : val j ≤ t.D - t.X) :
    Fits ⟨⟨a,A,b,B,c,C,d,D,e,E,f,F,g,G⟩,q,Q,h,k,z,j⟩ t :=
  ⟨⟨ha,hA,hb,hB,hc,hC,hd,hD,he,hE,hf,hF,hg,hG,hf'⟩,hq,hQ,hq',hh,hk,hz,hj⟩

set_option maxHeartbeats 90000 in
theorem advance_fits (u : Laws t) (a : Fits v t) (h : First f t) (e : Second w t)
    (c : Third l t) (b : Late p t) (k : Fees y t) (hi : val i ≤ t.I)
    {cost : ℕ} (hq : Priced q t) (hp : val cost ≤ t.μ) :
    Fits (advance v f w l p y i q cost) t := by
  unfold advance
  dsimp only
  have h₁ := SingleRatio.return_I u.budget a.x c.T e.mass hq.prod hq.z
  have h₂ := SingleRatio.return_M u.budget hq.a e.mass
  have h₃ := SingleRatio.return_p h.c hp h.G e.Q
  have h₄ := SingleRatio.return_q h.c hp h.G a.P
  have hp₁ := lower_hi a.p h₃
  have hi₁ := upper_lo k.I h₁
  have hm₁ := upper_lo a.M h₂
  have hq₁ := lower_hi a.q h₄
  have hu := (left y.I (v.x + WindowCalc.cap (mulU (l.T - v.x) w.mass)
    (mulD q.prod q.z))).trans k.Iu
  exact assemble hp₁ a.P h.e a.E a.u e.U e.s h.S a.x h.X hi hi₁ b.m hm₁ hu
    hq₁ e.Q e.Qu k.h b.K hq.z hq.extra

end SPR.N9.SingleLate
end
