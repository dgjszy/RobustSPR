import SPR.N9.CrossedMean.Move

/-!
# Support by a line in the ordinary exponent

A feasible line gives a necessary strict comparison at the later pin,
including its first derivative. No other derivative of the width is left.
-/
namespace SPR.N9.CrossedMean
noncomputable section
open Polynomial CrossedPrice SPR.N8

variable {z x c d u v s j ℓ a b : ℝ} {M W : ℝ[X]}

def price (c d s v z x : ℝ) (i : ℕ) :=
  unitCost (ratio c d s v z) (ratio c d s v x) (endCost c d s v z x) (fee c d s v z x) z x i

theorem estimate (hw : Middle.Width W) (hb : 0 < ℓ) (hd : M.natDegree ≤ 4)
    (hz : 0 < z) (hc : z < c) (hs : c < s) (hu : s < u) (hv : u < v)
    (hdz : z < d) (hx : v < x) (hdx : d < x) (hj : x < j)
    (h₁ : Jet M W c d u v j ℓ z) (h₂ : Jet M W c d u v j ℓ x)
    (ht : (x - z) * (4 / x) ≤ endCost c d s v z x)
    (h : ∀ i, i ≤ 4 → 0 < W.coeff i → v ^ i * (a + i * b) ≤ price c d s v z x i) :
    ℓ * action W a (b * v) v <
      (x - z) ^ 3 * (M.coeff 4 - M.eval j / (j - x) ^ 2 / (j - z) ^ 2) := by
  have he := hc.trans (hs.trans (hu.trans hv))
  have hp := hz.trans he
  have h₃ := early_grows hw hz hc hdz (hc.trans hs) hu hv hx
  have h₄ := late_grows hw (he.trans hx) (hp.trans hx)
    (hs.trans (hu.trans (hv.trans hx))) hdx hu (hv.trans hx) hx ht
  have h₅ := combine hw hz (hp.trans hx) hp (I := ratio c d s v z) (J := ratio c d s v x)
    (A := endCost c d s v z x) (B := fee c d s v z x) h
  have h₆ := mul_lt_mul_of_pos_left
    ((h₅.trans (sub_le_sub_right h₄ _)).trans_lt (sub_lt_sub_left h₃ _)) hb
  have hy := hermite hd (he.trans (hx.trans hj)) hj
  rw [h₁.value, h₂.value, h₁.deriv, h₂.deriv] at hy
  unfold action endCost at h₆
  unfold action
  linarith only [h₆, hy]

end
end SPR.N9.CrossedMean
