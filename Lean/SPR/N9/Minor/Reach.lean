import SPR.N9.Minor.Symmetry
import SPR.N9.Minor.Compare

/-!
# The monotone second divided differences survive the two mixtures
-/

namespace SPR.N9.Minor

noncomputable section

open Cross.Cone
open Finset

namespace Site

variable (L : Site)

theorem reachMerge {p q : Jet ℝ} (ha : L.Reaches p) (hb : L.Reaches q)
    {k : ℝ} (hk : 0 < k) : L.Reaches (merge k p q) := by
  constructor
  · simp only [merge]
    linarith only [ha.1,mul_le_mul_of_nonneg_left hb.1 hk.le]
  · exact add_pos ha.2 (mul_pos hk hb.2)

theorem reachBlend {n : ℕ} {w : ℕ → ℝ} {f : ℕ → Jet ℝ}
    (h : ∀ i < n, L.Reaches (f i)) (hn : ∀ i < n, 0 ≤ w i)
    (hw : ∃ i < n, 0 < w i) : L.Reaches (blend n w f) := by
  constructor
  · simp only [blend,mul_sum]
    apply sum_le_sum
    intro i hi
    have ht := mem_range.mp hi
    rw [mul_left_comm,mul_left_comm _ (w i)]
    exact mul_le_mul_of_nonneg_left (h i ht).1 (hn i ht)
  · obtain ⟨i,hi,hh⟩ := hw
    simp only [blend]
    apply sum_pos'
    · exact fun j hj ↦ mul_nonneg (hn j (mem_range.mp hj)) (h j (mem_range.mp hj)).2.le
    · exact ⟨i,mem_range.mpr hi,mul_pos hh (h _ hi).2⟩

theorem spread {k : ℝ} (hk : 0 < k) {a w : ℕ → ℝ} (ha : L.Allowed a)
    (hp : 0 < sum₅ a) (hw : ∀ i < 3, 0 ≤ w i) (hh : 0 < w 0) :
    L.Reaches (L.result a k w) := by
  have hx : ∃ i ∈ range 5, 0 < a i := by
    by_contra! hn
    exact hp.not_ge (sum_nonpos hn)
  obtain ⟨i,hi,h₁⟩ := hx
  apply L.reachBlend _ hw ⟨0,by decide,hh⟩
  intro s hs
  apply L.reachBlend _ ha.nn ⟨i,mem_range.mp hi,h₁⟩
  intro j hj
  exact L.reachMerge (L.reaches hs (by omega)) (L.reaches hs (by omega)) hk

end Site

end
end SPR.N9.Minor

