import SPR.N9.TwinSlide.Scale

/-!
# A residual zero is to the right of the displaced root
-/
namespace SPR.N9.TwinSlide
noncomputable section

open Polynomial Coupled

/-- The two sheet readings are taken at exactly the same point beyond all weak roots.
The sign of the upper odd axis there is not prescribed. -/
theorem overtake {F G H U X V J : ℝ} (hf : 0 < F) (fg : F < G)
    (hh : H < 0) (hu : H < U) (hv : 0 < V)
    (hs : 0 ≤ X*F+V*H)
    (hz : F*H*(X*G+V*U)+J*(X*F+V*H) = 0) : 0 < J + G*H := by
  have hn : 0 < F*(X*G+V*U)-G*(X*F+V*H) := by
    linarith only [mul_pos hv (mul_pos hf (sub_pos.mpr hu)),
      mul_pos hv (mul_pos (sub_pos.mpr fg) (neg_pos.mpr hh))]
  apply pos_of_mul_pos_left _ hs
  linarith only [hz,mul_pos (neg_pos.mpr hh) hn]

/-- The two interpolation poles and the genuine second and third bands.
The bound only consumes the cubic coefficient of the reflected width. -/
theorem remote {r a η ξ K B L N W w v p t c k : ℝ}
    (ra : r ≤ a) (aξ : a < ξ) (hη : η < ξ) (hξ : ξ < K)
    (hk : 0 < k) (hK : v < p) (hB : B < p)
    (hl : L < N) (hn : p < N) (hw : N < w) (ht : N < t)
    (hs : B-K ≤ p-v) (hc : W < c) (hp : 0 < W)
    (hm : k*(w-v) < W)
    (h : c*((t-η)*(t-B)*(t-L))*(t-r) <
       k*((t-ξ)*(t-K)*(t-N)*(t-w))*(t-a))
    (kB : K < B) :
    2*w ≤ t+p := by
  have bt := hB.trans (hn.trans ht)
  have kt := kB.trans bt
  have xt := hξ.trans kt
  have at' := aξ.trans xt
  have β := sub_pos.mpr bt
  have ι := sub_pos.mpr kt
  have χ := sub_pos.mpr xt
  have ν := sub_pos.mpr ht
  have α := sub_pos.mpr at'
  have cp := hp.trans hc
  have h₁ : (t-ξ)*(t-N)*(t-a) < (t-η)*(t-L)*(t-r) :=
    mul_lt_mul (mul_lt_mul (sub_lt_sub_left hη _) (sub_le_sub_left hl.le _) ν
      (sub_pos.mpr (hη.trans xt)).le) (sub_le_sub_left ra _) α
      (mul_pos (sub_pos.mpr (hη.trans xt)) (sub_pos.mpr (hl.trans ht))).le
  have h₂ : c*(t-B) < k*(t-K)*(t-w) := by
    apply lt_of_mul_lt_mul_right _ (mul_pos (mul_pos χ ν) α).le
    linarith only [h,mul_lt_mul_of_pos_left h₁ (mul_pos cp β)]
  have tw : 0 < t-w := pos_of_mul_pos_right ((mul_pos cp β).trans h₂) (mul_pos hk ι).le
  by_contra! bad
  have h₃ : (t-K)*(t-w) < (t-B)*(w-v) := by
    linarith only [mul_nonneg (sub_nonneg.mpr hs) tw.le,
      mul_pos (sub_pos.mpr hK) (sub_pos.mpr (hB.trans (hn.trans hw))),
      mul_pos β (sub_pos.mpr bad)]
  linarith only [h₂,mul_lt_mul_of_pos_left h₃ hk,mul_lt_mul_of_pos_right (hm.trans hc) β]

end
end SPR.N9.TwinSlide
