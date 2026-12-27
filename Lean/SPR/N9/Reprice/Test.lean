import SPR.N9.Reprice.Costs

/-!
# Only the combined weights have to decrease
-/
namespace SPR.N9.Reprice
noncomputable section

open SecPair PairCone PairJet

variable (P : Stage)

theorem down_main : ∃ B, Down B ∧ g₀ P = B * P.shift P.N :=
  ⟨_,(P.pole P.Yp).mul (P.pole P.αp),by unfold g₀; ring⟩

theorem down_extra : ∃ B, Down B ∧ g₁ P = B * P.shift P.N :=
  ⟨_,((P.pole P.Yp).mul (P.pole P.ip)).mul (P.pole P.αp),by unfold g₁ Stage.main; ring⟩

theorem down_last : ∃ B, Down B ∧ g₂ P = B * P.shift P.N := by
  obtain ⟨B,hb,he⟩ := down_extra P
  exact ⟨_,hb.mul (P.pole P.αp),by rw [g₂,he]; ring⟩

theorem paid (L : Rates) (b : Bool)
    {B J : Jet} (hf : Down B) (hj : Down J)
    (price : val B b ≤ val J b * (P.G.a/(P.G.d+P.I)*P.bill L b)) :
    P.dd b (B*P.fcn) + L.a*P.dd b (J*(g₀ P)) +
      L.b*P.dd b (J*(g₁ P)) +
      L.c*P.dd b (J*(g₂ P)) ≤ 0 := by
  have hs := hf.bound P.toSpan b P.f_sign
  have h₁ := P.weighted b hj (down_main P)
  have h₂ := P.weighted b hj (down_extra P)
  have h₃ := P.weighted b hj (down_last P)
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
  · have e₀ := zero P b
    have e₁ := one P b
    have e₂ := two P b
    unfold Stage.bill at price
    linarith only [hs,hf₁,hf₂,hf₃,mul_le_mul_of_nonneg_right price hx,
      mul_le_mul_of_nonneg_left e₀ u,mul_le_mul_of_nonneg_left e₁ v,
      mul_le_mul_of_nonneg_left e₂ w]

def test (L : Rates) (B J : Jet) :=
  B*P.fcn + const L.a*(J*g₀ P) + const L.b*(J*g₁ P) + const L.c*(J*g₂ P) +
  const L.e*((J*(P.shift P.α)⁻¹)*P.shift P.N) +
  const L.f*((J*(P.X*(P.shift P.α)⁻¹))*P.shift P.N)

/-- No monotonicity of xJ is needed. The last pole pays for the linear remainder. -/
theorem admissible (L : Rates) (b : Bool) {B J : Jet} (ha : 0 ≤ P.α)
    (hf : Down B) (hj : Down J)
    (price : val B b ≤ val J b * (P.G.a/(P.G.d+P.I)*P.bill L b)) :
    P.dd b (test P L B J) ≤ 0 := by
  have hm := paid P L b hf hj price
  have hx : Down (P.X*(P.shift P.α)⁻¹) := by
    simpa only [Span.shift,const_zero,sub_zero] using P.ratio ha P.αp
  have he (F : Jet) (hd : Down F) : P.dd b ((J*F)*P.shift P.N) ≤ 0 := by
    simpa using (hj.mul hd).bound P.toSpan b P.N_sign
  simp only [test,Span.dd_add,Span.dd_scalar]
  exact add_nonpos
    (add_nonpos hm (mul_nonpos_of_nonneg_of_nonpos L.he (he _ (P.pole P.αp))))
    (mul_nonpos_of_nonneg_of_nonpos L.hf (he _ hx))

end
end SPR.N9.Reprice
