import Mathlib.Tactic

/-!
# Three inequalities for the lengths at the first weak odd root

No length is normalized to one. The upper odd cubic bounds the last
root from below. The actual even width at the head and the middle
bounds the second odd root from below. These two bounds contradict
the estimate obtained from the two chords.
-/

namespace SPR.N8.Head

noncomputable section

/-- Consequence of the upper odd cubic increasing between b and g. -/
theorem odd_length {b c u i k g n : ℝ} (hbc : b < c) (hcu : c < u) (hui : u < i)
    (hik : i < k) (hkg : k < g) (hgn : g < n)
    (he : (i - b) * (k - b) * (n - b) < (i - g) * (k - g) * (n - g)) :
    (u-c) + (k-c) + (c-b) < n-c ∧ 4 * (u-c) < n-c := by
  have h₁ : (i-b)*(k-b) < (g-i-k+b)*(n-g) := by
    apply lt_of_mul_lt_mul_right _ (sub_pos.mpr (hbc.trans
      (hcu.trans (hui.trans (hik.trans hkg))))).le
    linarith only [he]
  have h₂ : (u-c)*(u-c) < (i-b)*(k-b) := by
    have h := sub_pos.mpr hcu
    exact (mul_lt_mul_of_pos_right (show u-c < i-b by linarith) h).trans
      (mul_lt_mul_of_pos_left (by linarith) (by linarith))
  have h₃ := h₂.trans h₁
  have h₄ := pos_of_mul_pos_left ((mul_pos (sub_pos.mpr hcu) (sub_pos.mpr hcu)).trans h₃)
    (sub_pos.mpr hgn).le
  have h₅ : 2*(u-c) < (g-i-k+b)+(n-g) := by
    by_contra! hn
    have hs := mul_self_le_mul_self (add_pos h₄ (sub_pos.mpr hgn)).le hn
    linarith only [hs,h₃,sq_nonneg ((g-i-k+b)-(n-g))]
  constructor <;> linarith

/-- Moving to the second odd root increases the upper even polynomial
past its reading at the head. Only its first two linear factors remain. -/
theorem even_length {z a c u k α β g l : ℝ}
    (hza : z < a) (ha : a < α) (hb : α < β) (hu : u < β) (hk : β < k)
    (hg : k < g) (hl : g < l)
    (he : (α - z) * (β - z) * (g - z) * (l - z) < (α - k) * (β - k) * (g - k) * (l - k)) :
    (c-a) - (c-α) + (u-c) < k-c := by
  have ht := hza.trans ha
  have hzk := ht.trans (hb.trans hk)
  have hpos := mul_pos (sub_pos.mpr ht) (sub_pos.mpr (ht.trans hb))
  have hh := mul_pos (sub_pos.mpr hg) (sub_pos.mpr (hg.trans hl))
  have hm : (g-k)*(l-k) ≤ (g-z)*(l-z) :=
    mul_le_mul (sub_le_sub_left hzk.le _) (sub_le_sub_left hzk.le _)
      (sub_pos.mpr (hg.trans hl)).le (sub_pos.mpr (hzk.trans hg)).le
  have h₁ : (α-z)*(β-z) < (α-k)*(β-k) := by
    apply lt_of_mul_lt_mul_right _ hh.le
    rw [mul_assoc ((α-z)*(β-z)),mul_assoc ((α-k)*(β-k))] at he
    exact (mul_le_mul_of_nonneg_left hm hpos.le).trans_lt he
  have h₂ : α+β < k+z := by
    apply lt_of_mul_lt_mul_right _ (sub_pos.mpr hzk).le
    linarith only [h₁]
  linarith

/-- The two lower bounds and the residual price are mutually incompatible. -/
theorem lengths {A B P U V K N : ℝ} (hB : 0 < B) (hP : B < P) (hA : P < A)
    (hU : 0 < U) (hV : U < V) (hK : V < K) (hN : K < N)
    (h₁ : U * V < A * B) (h₂ : P * K * N < (A + B) * U * V)
    (h₃ : U + K + B < N) (h₄ : 4 * U < N) (h₅ : A - P + U < K) : False := by
  have hp := hB.trans hP
  have ha := hp.trans hA
  have hv := hU.trans hV
  have hk := hv.trans hK
  have hn := hk.trans hN
  have hab := add_pos ha hB
  have h₆ : P*N < (A+B)*U := by
    apply lt_of_mul_lt_mul_right _ hv.le
    linarith only [h₂,mul_lt_mul_of_pos_left hK (mul_pos hp hn)]
  have h₇ : K*N < A*(A+B) := by
    apply lt_of_mul_lt_mul_right _ hB.le
    linarith only [h₂,mul_lt_mul_of_pos_left h₁ hab,mul_lt_mul_of_pos_right hP (mul_pos hk hn)]
  have h₈ : 4*P < A+B := by
    apply lt_of_mul_lt_mul_right _ hU.le
    linarith only [h₆,mul_lt_mul_of_pos_left h₄ hp]
  have h₉ : 3*(A+B) < 4*N := by linarith
  have h₁₀ : 3*P < 4*U := by
    apply lt_of_mul_lt_mul_right _ hab.le
    linarith only [h₆,mul_lt_mul_of_pos_left h₉ hp]
  have h₁₁ : A+B < N := by linarith
  have h₁₂ : K < A := by
    apply lt_of_mul_lt_mul_right _ hab.le
    linarith only [h₇,mul_lt_mul_of_pos_left h₁₁ hk]
  have h₁₃ : P < U := by
    apply lt_of_mul_lt_mul_right _ hab.le
    linarith only [h₆,mul_lt_mul_of_pos_left h₁₁ hp]
  linarith

end
end SPR.N8.Head
