import SPR.N9.CrossedPrice.Panel
import SPR.N9.CrossedPrice.Endpoints

/-!
# The two - power obstruction with the earlier pin eliminated

Subtract the two jet readings in the cubic Hermite identity. The
translated width test can be applied before dropping the pole charge.
-/
namespace SPR.N9.CrossedPrice
noncomputable section
open Polynomial SPR.N8

variable {z x c d u v s j b L : ℝ} {M W : ℝ[X]}

theorem compare (hw : Middle.Width W) (hb : 0 < b) (hd : M.natDegree ≤ 4)
    (hz : 0 < z) (hc : z < c) (hs : c < s) (hu : s < u) (hv : u < v)
    (hdz : z < d) (hx : v < x) (hdx : d < x) (hj : x < j)
    (h₁ : Jet M W c d u v j b z) (h₂ : Jet M W c d u v j b x)
    (hl : 0 ≤ L) (h₀ : L ≤ panel₀ c d s v z x)
    (h₄ : L * (v - z) ^ 4 ≤ panel₄ c d s v z x) :
    b * W.eval v * L <
      (x - z) ^ 3 * (M.coeff 4 - M.eval j / (j - x) ^ 2 / (j - z) ^ 2) := by
  have hz₁ := hc.trans (hs.trans hu)
  have hz₂ := hz₁.trans hv
  have hz₃ := hz₂.trans hx
  have hi := left_pos hc hdz hz₁ hz₂
  obtain ⟨ha, he⟩ := move hc hs hu hv hdz hx hdx hl h₀ h₄
  have hp := translate hw hz hz₂ hx hi (cost_pos hz₁ hv hx) hl
    (show L ≤ ratio c d u v x * endCost c d u v z x -
      ratio c d u v z * startCost z u v x from ha) he
  have hy := hermite hd (hz₃.trans hj) hj
  rw [h₁.value, h₂.value, h₁.deriv, h₂.deriv] at hy
  have ht := start_strict hc (hs.trans hu) hdz hz₃ v
  have hn := mul_lt_mul_of_pos_left ht (mul_pos (mul_pos hb hi) (hw.pos z hz))
  unfold endCost at hp
  linarith only [mul_le_mul_of_nonneg_left hp hb.le, hy, hn]

/-- At least one of the two extreme translated powers must pass. -/
theorem alternative (hw : Middle.Width W) (hb : 0 < b) (hd : M.natDegree ≤ 4)
    (hz : 0 < z) (hc : z < c) (hs : c < s) (hu : s < u) (hv : u < v)
    (hdz : z < d) (hx : v < x) (hdx : d < x) (hj : x < j)
    (h₁ : Jet M W c d u v j b z) (h₂ : Jet M W c d u v j b x)
    (hm : 0 < M.coeff 4) (hp : 0 ≤ M.eval j) :
    let k := (x - z) ^ 3 * M.coeff 4
    b * W.eval v * panel₀ c d s v z x < k ∨
    b * W.eval v * panel₄ c d s v z x < k * (v - z) ^ 4 := by
  dsimp only
  have hv' := hz.trans (hc.trans (hs.trans (hu.trans hv)))
  have hscale := mul_pos hb (hw.pos _ hv')
  have hh := pow_pos (sub_pos.mpr (hdz.trans hdx)) 3
  let L := (x - z) ^ 3 * M.coeff 4 / (b * W.eval v)
  have hl : 0 ≤ L := (div_pos (mul_pos hh hm) hscale).le
  by_contra! hh'
  have h₀ : L ≤ panel₀ c d s v z x := by
    unfold L
    rw [div_le_iff₀ hscale, mul_comm (panel₀ _ _ _ _ _ _)]
    exact hh'.1
  have h₄ : L * (v - z) ^ 4 ≤ panel₄ c d s v z x := by
    unfold L
    rw [div_mul_eq_mul_div, div_le_iff₀ hscale, mul_comm (panel₄ _ _ _ _ _ _)]
    exact hh'.2
  have h := compare hw hb hd hz hc hs hu hv hdz hx hdx hj h₁ h₂ hl h₀ h₄
  unfold L at h
  rw [mul_div_cancel₀ _ hscale.ne'] at h
  exact (not_lt.mpr (mul_le_mul_of_nonneg_left (sub_le_self _
    (div_nonneg (div_nonneg hp (sq_nonneg _)) (sq_nonneg _))) hh.le)) h

end
end SPR.N9.CrossedPrice
