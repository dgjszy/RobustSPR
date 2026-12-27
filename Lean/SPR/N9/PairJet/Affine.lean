import SPR.N9.PairJet.Charges

/-!
# Two extremal weights suffice for any remote root
-/
namespace SPR.N9.PairJet
noncomputable section

open SecPair PairCone
namespace Stage
variable (P : Stage)

def tilt (A k : ℝ) := const A - const k * P.shift P.γ

theorem ordinary : P.linear false = 1 := by
  simp [linear,Arm.Q,Arm.rate,arm]

theorem extreme : P.linear true = P.tilt (P.G.b^2) P.G.a := by
  change const (P.G.b*(P.gaps.r+P.gaps.j)) - const P.G.a * P.shift P.q =
    const (P.G.b^2) - const P.G.a * P.shift P.γ
  have hs : P.gaps.r+P.gaps.j = P.G.b-P.G.a := by
    change _ = P.G.a + P.gaps.r + P.gaps.j - P.G.a
    ring
  rw [hs,shift_add P.toSpan P.γ P.q,← P.be,const_mul,const_sub,const_pow]
  ring

theorem convex (A k : ℝ) :
    const P.G.a * P.tilt A k =
      const (P.G.a*A-k*P.G.b^2)*P.linear false + const k*P.linear true := by
  rw [P.ordinary,P.extreme,tilt,tilt,const_sub,const_mul,const_mul]
  ring

theorem blend (b : Bool) (g : Jet) (c : ℝ)
    (h : ∀ f, P.charge b f c ≤ -P.dd b (P.linear f * g))
    {A k : ℝ} (hk : 0 ≤ k) (ha : k*P.G.b^2 ≤ P.G.a*A) :
    A*(P.G.a/P.G.d*c*P.dd b P.fcn) ≤ -P.dd b (P.tilt A k * g) := by
  have he := congrArg (P.dd b) (congrArg (fun u => u*g) (P.convex A k))
  dsimp only at he
  rw [add_mul,mul_assoc,mul_assoc,mul_assoc,P.dd_add,P.dd_scalar,P.dd_scalar,
    P.dd_scalar] at he
  let y := P.G.a/P.G.d*c*P.dd b P.fcn
  have hl : y ≤ -P.dd b (P.linear false * g) := by
    have h₀ := h false
    rw [charge,show (P.arm b false).factor = 1 from Nat.cast_one,mul_one] at h₀
    exact h₀
  have hr : P.G.b^2*y ≤ -P.dd b (P.linear true * g) := by
    have h₁ := h true
    rw [charge,show (P.arm b true).factor = P.G.b^2 from rfl] at h₁
    unfold y
    linarith only [h₁]
  apply le_of_mul_le_mul_left _ P.G.ap
  change P.G.a*(A*y) ≤ _
  linarith only [he,mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr ha),
    mul_le_mul_of_nonneg_left hr hk]

end Stage

end
end SPR.N9.PairJet
