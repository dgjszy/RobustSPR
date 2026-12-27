import SPR.N9.PairJet.Crossing

/-!
# Pooling the three nonnegative Newton coefficients
-/
namespace SPR.N9.PairJet
noncomputable section

open SecPair PairCone

/-- Newton coefficients and the affine remainder. -/
structure Rates where
  a : ℝ
  b : ℝ
  c : ℝ
  e : ℝ
  f : ℝ
  ha : 0 ≤ a
  hb : 0 ≤ b
  hc : 0 ≤ c
  he : 0 ≤ e
  hf : 0 ≤ f

namespace Stage
variable (P : Stage)

def bill (L : Rates) (b : Bool) :=
  L.a*P.c₀ b + L.b*P.c₁ b + L.c*P.c₂ b

theorem paid (L : Rates) (b : Bool) {A k : ℝ} (h : P.Remote A k)
    {B J : Jet} (hf : Down B) (hj : Down J)
    (price : val B b ≤ val J b * (A*(P.G.a/P.G.d)*P.bill L b)) :
    P.dd b (B*P.fcn) + L.a*P.dd b (J*(P.tilt A k * P.main)) +
      L.b*P.dd b (J*(P.tilt A k * P.extra)) +
      L.c*P.dd b (J*(P.tilt A k * P.last)) ≤ 0 := by
  have hs := hf.bound P.toSpan b P.f_sign
  have h₁ := P.weighted b hj (P.down_main h)
  have h₂ := P.weighted b hj (P.down_extra h)
  have h₃ := P.weighted b hj (P.down_last h)
  have hf₁ := mul_le_mul_of_nonneg_left h₁.1 L.ha
  have hf₂ := mul_le_mul_of_nonneg_left h₂.1 L.hb
  have hf₃ := mul_le_mul_of_nonneg_left h₃.1 L.hc
  have u := mul_nonneg L.ha (hj.pos b).le
  have v := mul_nonneg L.hb (hj.pos b).le
  have w := mul_nonneg L.hc (hj.pos b).le
  rcases le_total (P.dd b P.fcn) 0 with hx | hx
  · linarith only [hs,hf₁,hf₂,hf₃,mul_nonpos_of_nonneg_of_nonpos (hf.pos b).le hx,
      mul_nonpos_of_nonneg_of_nonpos u h₁.2,mul_nonpos_of_nonneg_of_nonpos v h₂.2,
      mul_nonpos_of_nonneg_of_nonpos w h₃.2]
  · obtain ⟨e₀,e₁,e₂⟩ := P.all b h
    unfold bill at price
    linarith only [hs,hf₁,hf₂,hf₃,mul_le_mul_of_nonneg_right price hx,
      mul_le_mul_of_nonneg_left e₀ u,mul_le_mul_of_nonneg_left e₁ v,
      mul_le_mul_of_nonneg_left e₂ w]

end Stage

end
end SPR.N9.PairJet
