import SPR.N9.Radial.Ceiling

/-!
# Preserve the common low-root allowance before division
-/
namespace SPR.N9.Extra
noncomputable section

open Polynomial SecPair PairWidth RightPair RightPair.Odd PairBridge PairBridge.Desk RightEven

variable (P : Span) (g Y i δ ξ : ℝ)

theorem discount {β : ℝ} (hβ : 0 ≤ β) (hξ : 0 ≤ ξ) (he : β + ξ ≤ i) {C : Jet} {σ : ℝ} (h : Price C (1+P.gap*σ) σ)
    (hs : 0 ≤ σ) (hg : g < P.p) (hy : Y < P.p)
    (hp : P.p ≤ δ) (hq : δ ≤ P.q)
    {D : ℝ[X]} (hc : PositiveCoeffs D) (hd : D.natDegree ≤ 4)
    (ht : D.coeff 4 = 1) {K : ℝ} (hk : 0 < K) (hK : K < P.p) (hi : 0 ≤ i)
    (hiK : i < K) (hx : ξ ≤ i) :
    P.dd true (cross P g Y δ C * paid P D K i) ≤
      ((P.q - β) * debit P g Y i δ + (D.eval P.q/(P.q*(P.q-ξ)*(P.q-K))) *
        slope P g Y i δ σ) * scale P C ξ/(P.q-i)/(P.q-Y)/P.gap := by
  have h₀ := hiK.trans hK
  have h₁ := hx.trans_lt h₀
  have fq := (hk.trans hK).trans P.lt
  have fv := sub_pos.mpr (h₀.trans P.lt)
  have fx := sub_pos.mpr (h₁.trans P.lt)
  refine (bill P g Y i δ h hs hg hy hp hq hc hd ht hk hK hi hiK).trans ?_
  apply div_le_div_of_nonneg_right _ P.pos.le
  apply div_le_div_of_nonneg_right _ (sub_pos.mpr (hy.trans P.lt)).le
  have hscl := scaled P D K i ξ h₀ hK (hk.trans hK) h₁
  rw [← (eq_div_iff fv.ne').mp hscl,RightPair.scale]
  have hb := mul_nonneg (debit_nonneg P g Y i δ hg hy h₀ hp hq) h.pos.le
  rw [le_div_iff₀ fv]
  have hc' : (P.q-i)*P.q ≤ (P.q-β)*(P.q-ξ) := by
    linarith only [mul_nonneg hβ hξ,mul_le_mul_of_nonneg_right he fq.le]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hc' hb]

end
end SPR.N9.Extra
