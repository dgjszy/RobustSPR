import SPR.N9.PairJet.Affine

/-!
# The terminal inequalities for a shared affine factor
-/
namespace SPR.N9.PairJet
noncomputable section

open SecPair PairCone
namespace Stage
variable (P : Stage)

def extra := P.main * (P.shift P.i)⁻¹
def last := P.extra * (P.shift P.α)⁻¹

structure Remote (A k : ℝ) : Prop where
  pos : 0 < A
  slope : 0 ≤ k
  bound : k*P.G.b^2 ≤ P.G.a*A

theorem Remote.down {P : Stage} {A k : ℝ} (h : P.Remote A k) : Down (P.tilt A k) := by
  have hs : k*P.G.b < A := by
    apply lt_of_mul_lt_mul_right _ P.G.bp.le
    linarith only [h.bound,mul_lt_mul_of_pos_right (show P.G.a < P.G.b by
      rw [P.ae,P.be]; exact sub_lt_sub_right P.Nq _) h.pos]
  rw [P.be] at hs
  constructor
  · intro i
    simp only [tilt,val_sub,val_const,val_mul,Span.val_shift]
    exact sub_pos.mpr ((mul_le_mul_of_nonneg_left (sub_le_sub_right (P.upper i) _) h.slope).trans_lt hs)
  · simp only [tilt,val_sub,val_const,val_mul,Span.val_shift,Span.high,Span.low]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left (sub_le_sub_right P.lt.le _) h.slope) _
  · intro i
    simp only [tilt,dot_sub,dot_const,dot_mul,Span.dot_shift,val_const,mul_one,zero_mul,add_zero]
    exact sub_nonpos.mpr h.slope

/-- Exact form of the six comparisons, with k=0 or a nonzero remote factor. -/
theorem all (b : Bool) {A k : ℝ} (h : P.Remote A k) :
    A*(P.G.a/P.G.d*P.c₀ b*P.dd b P.fcn) ≤ -P.dd b (P.tilt A k * P.main) ∧
    A*(P.G.a/P.G.d*P.c₁ b*P.dd b P.fcn) ≤ -P.dd b (P.tilt A k * P.extra) ∧
    A*(P.G.a/P.G.d*P.c₂ b*P.dd b P.fcn) ≤ -P.dd b (P.tilt A k * P.last) := by
  refine ⟨P.blend b _ _ (P.zero b) h.slope h.bound,
    P.blend b _ _ ?_ h.slope h.bound,P.blend b _ _ ?_ h.slope h.bound⟩
  · intro f
    simpa only [g₁,g₀,extra,mul_assoc] using P.one b f
  · intro f
    simpa only [g₂,g₁,g₀,last,extra,mul_assoc] using P.two b f

end Stage

end
end SPR.N9.PairJet
