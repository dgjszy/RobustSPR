import SPR.N9.PairJet.First

/-!
# Successive readings of the same weighted jet
-/
namespace SPR.N9.PairJet
noncomputable section

open SecPair PairCone
namespace Stage
variable (P : Stage)

def scale (b f : Bool) := P.G.u*(P.arm b f).y*P.G.v*(P.arm b f).Z

structure Reads (b f : Bool) (g : Jet) (n C K : ℝ) : Prop where
  left : -(P.G.u*P.G.v) * val g false = n
  chord : P.scale b f * P.fore b g = C
  cost : P.den b f * (-P.dd b g) = K

theorem original (b f : Bool) :
    P.Reads b f P.main P.G.w (P.arm b f).B (P.arm b f).K₀ := by
  refine ⟨?_,P.first b f,P.ddG b f⟩
  rw [P.read_p]
  have hu := P.G.up
  have hv := P.G.vp
  field_simp

theorem Reads.drop {P : Stage} {b f : Bool} {g : Jet} {n C K e n' C' K' : ℝ}
    (h : P.Reads b f g n C K) (he : e < P.p)
    (hn : n'*(P.p-e) = n)
    (hc : C'*(P.node b-e) = C + n'*(P.arm b f).y*(P.arm b f).Z)
    (hk : K'*(P.q-e) = K + P.UV*C') :
    P.Reads b f (g*(P.shift e)⁻¹) n' C' K' := by
  have h₁ : -(P.G.u*P.G.v)*val (g*(P.shift e)⁻¹) false = n' := by
    rw [val_mul,val_inv,Span.val_shift,Span.low,← mul_assoc,h.left,← div_eq_mul_inv]
    exact (div_eq_iff (sub_pos.mpr he).ne').mpr hn.symm
  have h₂ : P.scale b f * P.fore b (g*(P.shift e)⁻¹) = C' := by
    apply mul_right_cancel₀ (sub_pos.mpr (he.trans_le (P.lower b))).ne'
    rw [hc,mul_assoc,P.fore_drop b g he,mul_sub,h.chord,← h₁]
    unfold scale
    ring
  refine ⟨h₁,h₂,?_⟩
  apply mul_right_cancel₀ (sub_pos.mpr (he.trans P.lt)).ne'
  rw [hk,mul_assoc,neg_mul,P.dd_drop b g he,← h.cost,← h₂,P.split_den]
  change P.UV*P.scale b f * _ = P.UV*P.scale b f * _ + _
  ring

end Stage

end
end SPR.N9.PairJet
