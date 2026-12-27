import SPR.N9.Reprice.Budget

/-!
# Terminal obstruction with a shifted simple pole
-/
namespace SPR.N9.Reprice
noncomputable section

open Polynomial SecPair PairJet PairWidth Terminal

variable (T : Package)

/-- Both decreasing weights are certified against one product R. -/
theorem impossible (h₁ : T.s = 1) (h₂ : T.A = 1) (h₃ : T.k = 0)
    (fee : ∀ z, T.P.p ≤ z → T.D.eval z ≤
      T.P.G.a/(T.P.G.d+T.P.I)*(z-T.P.α)*(z-T.ξ)*(z-T.K)*z)
    {R Z C : Jet} {a r s : ℝ}
    (hd : Paired (Z*coverD T) R) (he : Paired (Z*coverE T) R)
    (hr : ∀ b, 0 < val R b)
    (hc : Down C) (hs : val C true < val C false)
    (eq : T.P.shift T.P.δ * (C*Z) * T.det = const a*(T.P.shift r*T.P.shift s)*R) :
    False := by
  obtain ⟨B,hb,eb⟩ := hd.pay
  obtain ⟨J,hj,ej⟩ := he.pay
  obtain ⟨L,h⟩ := expansion T.P T.even T.evenDeg T.α0
  have read : Readings T.P T.ρ T.π L := ⟨h ▸ T.low,h ▸ T.mid,h ▸ T.high⟩
  have hz (b : Bool) : 0 < val Z b := by
    have hp := mul_pos (hb.pos b) (hr b)
    rw [← val_mul,eb,val_mul] at hp
    have hk := T.hp.trans_le (T.P.lower b)
    apply pos_of_mul_pos_left hp
    simp only [coverD,val_mul,(reads T.P.toSpan b T.D).1]
    exact (mul_pos (mul_pos (mul_pos (mul_pos (T.P.away (T.ρK.trans T.Kp) b)
      (T.P.away T.πp b)) (T.P.away T.P.Yp b)) (T.P.away T.P.ip b)) (T.oddPos _ hk)).le
  have cost (b : Bool) : T.P.dd b (test T.P L B J) ≤ 0 := by
    apply admissible T.P L b T.α0 hb hj
    apply le_of_mul_le_mul_right _ (hr b)
    rw [mul_right_comm (val J b),← val_mul,← val_mul,eb,ej,val_mul,val_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (paid_at T read b fee) (hz b).le
  have id : test T.P L B J*R = Z*T.det := by
    rw [separate,add_mul,mul_right_comm B,mul_right_comm J,eb,ej,mul_assoc,mul_assoc,
      ← mul_add,combine T h₁ h₂ h₃ L h]
  have atNode (b : Bool) := congrArg (fun x => val x b) id
  simp only [val_mul] at atNode
  have hl := mul_neg_of_pos_of_neg (hz false) T.signs.1
  have hq := mul_pos (hz true) T.signs.2
  rw [← atNode] at hl hq
  apply T.P.obstruct hc hs (neg_of_mul_neg_left hl (hr _).le)
    (pos_of_mul_pos_left hq (hr _).le) cost T.P.pδ T.P.δq (a := a) (r := r) (s := s)
  apply SecPair.remove hd.nonzero
  calc
    _ = T.P.shift T.P.δ * C * (test T.P L B J*R) := by ring
    _ = _ := by rw [id,← mul_assoc,← eq]; ring

end
end SPR.N9.Reprice
