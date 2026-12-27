import SPR.N9.Cross.Edges

/-!
# Eliminating the nearest weak root using the second double zero
-/

namespace SPR.N9.Cross

noncomputable section

namespace Tangent

theorem combined {T a b r S t m p H l : ℝ}
    (ht : 0 < T) (hr : 1 < r) (ha : r < a) (hb : a < b)
    (hs : T * S < 1) (ht₀ : 0 < t) (ht₁ : t < 1)
    (hm : 0 < m) (hp : 0 < p) (hH : m < H) (hl : 0 < l)
    (hh : T * (7 * b / 5) < 1)
    (hw : ∀ k : ℝ, k = 7 * b / 5 →
      2 * L T k a + 2 * L T k b + L T k t - L T k r - L T k S + U T k H+
        U T k l - 2 * U T k m - 2 * U T k p ≤ 4 * (1 - R T k)) :
    1120 * b * (2 * a - r + t + H + l - 2 * m - 2 * p - 4) + 656 * b ^ 2 ≤
      400 * (2 * a ^ 2 - r ^ 2 + t ^ 2 + m ^ 2 + 2 * p ^ 2) := by
  have hr₁ := zero_lt_one.trans hr
  have ha₁ := hr₁.trans ha
  have hb₁ := ha₁.trans hb
  have hk : 0 < 7 * b / 5 := by positivity
  have ha₂ : a ≤ 7 * b / 5 := by linarith only [hb,hb₁]
  have ht₂ : t ≤ 7 * b / 5 := by linarith only [ht₁,hr,ha,ha₂]
  have f₁ := diff ht hk hh (le_refl 0) ha₁.le ha₂
  have f₂ := diff ht hk hh hr₁.le ha.le ha₂
  have f₃ := diff ht hk hh (le_refl 0) ht₀.le ht₂
  have f₄ := mul_le_mul_of_nonneg_left (doubled ht hb₁ hh hs) hk.le
  have g₁ := mul_le_mul_of_nonneg_left (ascend ht hm.le hH.le (7 * b / 5)) hk.le
  have g₂ := mul_le_mul_of_nonneg_left (ascend ht (le_refl 0) hl.le (7 * b / 5)) hk.le
  have g₃ := spend ht hk hh hm
  have g₄ := spend ht hk hh hp
  have g₅ := mul_le_mul_of_nonneg_left (hw _ rfl) hk.le
  have h₁ : L T (7 * b / 5) 0 = 0 := by simp [L]
  have h₂ : U T (7 * b / 5) 0 = 0 := by simp [U]
  rw [h₁] at f₁ f₃
  rw [h₂] at g₂
  apply le_of_mul_le_mul_left _ (small ht hk hh)
  linarith only [f₁,f₂,f₃,f₄,g₁,g₂,g₃,g₄,g₅]

end Tangent
end
end SPR.N9.Cross

