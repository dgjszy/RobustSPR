import SPR.N9.RightPair.Cross

/-!
# Odd bill before normalization by the companion scale
-/
namespace SPR.N9.RightPair
noncomputable section

open Polynomial SecPair PairWidth

namespace Odd
variable (P : Span) (g Y i δ : ℝ)

def slope (σ : ℝ) := base P g Y δ - σ*linear P g Y δ - debit P g Y i δ

theorem bill {C : Jet} {σ : ℝ} (h : Price C (1+P.gap*σ) σ)
    (hs : 0 ≤ σ) (hg : g < P.p) (hy : Y < P.p)
    (hp : P.p ≤ δ) (hq : δ ≤ P.q)
    {D : ℝ[X]} (hc : PositiveCoeffs D) (hd : D.natDegree ≤ 4)
    (ht : D.coeff 4 = 1) {K : ℝ} (hk : 0 < K) (hK : K < P.p) (hi : 0 ≤ i)
    (hiK : i < K) :
    P.dd true (cross P g Y δ C * paid P D K i) ≤
      (debit P g Y i δ + val (paid P D K i) true * slope P g Y i δ σ) *
      val C true/(P.q-Y)/P.gap := by
  have h₀ := base_bound P g Y δ h hs hg hy hp hq
  have h₁ := second P g Y i δ h hs hg hy (hiK.trans hK) hp hq
  have h₂ := signed P g Y i δ h hs hg hy (hiK.trans hK) hp hq
  rw [mul_comm] at h₀
  rw [mul_assoc,mul_comm P.gap] at h₁
  refine (bound P D K i hc hd ht hk hK hi hiK h₂
    ((le_div_iff₀ P.pos).mpr h₀) ((le_div_iff₀ P.pos).mpr h₁)).trans_eq ?_
  unfold slope
  ring

end Odd

end
end SPR.N9.RightPair
