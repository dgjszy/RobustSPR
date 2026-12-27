import SPR.N9.PairWidth.End

/-!
# Multiplicative pairing with all denominator factors retained
-/
namespace SPR.N9.Terminal
noncomputable section

open SecPair

structure Paired (F G : Jet) : Prop where
  nonzero : ∀ b, val G b ≠ 0
  pay : ∃ H, Down H ∧ H*G = F

namespace Paired

theorem mul {A B C D : Jet} (h : Paired A B) (k : Paired C D) : Paired (A*C) (B*D) where
  nonzero i := mul_ne_zero (h.nonzero i) (k.nonzero i)
  pay := by
    obtain ⟨h₁,h₂,rfl⟩ := h.pay
    obtain ⟨k₁,k₂,rfl⟩ := k.pay
    exact ⟨_,h₂.mul k₂,by ring⟩

theorem compare (S : Span) {a b : ℝ} (ha : a ≤ b) (hb : b < S.p) :
    Paired (S.shift a) (S.shift b) :=
  ⟨fun i => (S.away hb i).ne',_,S.ratio ha hb,by
    rw [mul_right_comm,mul_assoc, S.inverse hb,mul_one]⟩

theorem strictly {F G D : Jet} (h : Paired F G)
    (hd : Down D) (hs : val D true < val D false) :
    ∃ H, Down H ∧ val H true < val H false ∧ H*G = D*F := by
  obtain ⟨J,hj,hj'⟩ := h.pay
  exact ⟨_,hd.mul hj,hd.strict_mul hj hs,by rw [mul_assoc,hj']⟩

end Paired

end
end SPR.N9.Terminal
