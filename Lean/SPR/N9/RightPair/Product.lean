import SPR.N9.RightPair.Terms

/-!
# One crossing times two factors with certified prices
-/
namespace SPR.N9.RightPair
noncomputable section

open SecPair

namespace Price
variable {C G : Jet} {a b σ : ℝ} (P : Span)

/-- Differentiate only at the last point. Keep the positive mixed term
at the first point in the payment for the remote factor. -/
theorem product (h : Price C (1+P.gap*σ) σ) (k : Price G a b)
    (hs : 0 ≤ σ) (ha : 0 ≤ a) {r : ℝ} (hp : P.p ≤ r) (hq : r ≤ P.q) :
    P.gap * P.dd true (P.shift r * (C*G)) ≤
      ((r-P.p)*((1-a)/P.gap) - (P.q-r)*b -
        σ*((P.q-r)+(r-P.p)*a)) * val C true * val G true := by
  have hd := P.pos
  have hr := (h.mul k (by positivity) ha).apply P hp hq
  rw [val_mul,sq,mul_assoc] at hr
  apply le_of_mul_le_mul_left _ hd
  refine hr.trans_eq ?_
  field_simp
  ring

end Price

end
end SPR.N9.RightPair
