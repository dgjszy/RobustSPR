import SPR.N4.Proper.Square
import SPR.N4.Proper.Gap

/-!
# One actual cubic over every stable independent quartic box
-/

namespace SPR.N4.Proper

noncomputable section

open Polynomial General General.WideBoxes General.RadiusBound
open scoped Topology

variable {K : RawBox 4} {a b : ℝ[X]}

/-- All three higher-order parameters are explicit. The constant is
chosen below a single strictly positive bound. -/
theorem strict (hs : K.Stable) :
    ∃ b : ℝ[X], b.natDegree + 1 = 4 ∧ ∀ a, K.Contains a → ∀ w : ℝ, 0 < ratioRe a b w := by
  obtain ⟨u,v,h⟩ := gap hs
  let A := K.upper 4
  let l := K.lower 3
  let z := K.upper 3
  let g := A * u * v - K.upper 0
  have hg : 0 < g := sub_pos.mpr h.reserve
  have hl : 0 < l := K.positive 3
  have hz : 0 < z := hl.trans_le (K.ordered 3)
  have hA : 0 < A := (K.positive 4).trans_le (K.ordered 4)
  have h₂ := (K.positive 2).trans_le (K.ordered 2)
  obtain ⟨e,he,he'⟩ := exists_between (div_pos (mul_pos (mul_pos hz hl) hg) h₂)
  have hd : (cubic A u v l z e).natDegree = 3 := degree hA hl hz
  refine ⟨_,congrArg Nat.succ hd,fun a ha ↦ ?_⟩
  apply (Segment.frequencySPR_iff_pairing_pos (hs _ ha)).mpr
  intro w
  let t := w^2
  let E := a.coeff 0 - a.coeff 2 * t + a.coeff 4 * t^2
  let O := a.coeff 1 - a.coeff 3 * t
  have ht : 0 ≤ t := sq_nonneg w
  have h₀ : a.coeff 0 ≤ K.upper 0 := (ha.2 0).2
  have h₁ : K.lower 1 ≤ a.coeff 1 ∧ a.coeff 1 ≤ K.upper 1 := ha.2 1
  have h₂' : K.lower 2 ≤ a.coeff 2 ∧ a.coeff 2 ≤ K.upper 2 := ha.2 2
  have h₃ : l ≤ a.coeff 3 ∧ a.coeff 3 ≤ z := ha.2 3
  have h₄ : a.coeff 4 ≤ A := (ha.2 4).2
  have hE : E ≤ A * (t - u) * (t - v) - g := by
    have hsum : A * (u + v) * t = K.lower 2 * t := congrArg (· * t) h.sum
    unfold E g
    linarith only [h₀, hsum, mul_le_mul_of_nonneg_right h₂'.1 ht,
      mul_le_mul_of_nonneg_right h₄ (sq_nonneg t)]
  have ho : z * (u - t) ≤ O := by
    have h1 : z * u ≤ a.coeff 1 := h.lower.trans h₁.1
    unfold O
    linarith only [h1,mul_le_mul_of_nonneg_right h₃.2 ht]
  have hp : O ≤ l * (v - t) := by
    have h1 : a.coeff 1 ≤ l * v := h₁.2.trans h.upper
    unfold O
    linarith only [h1,mul_le_mul_of_nonneg_right h₃.1 ht]
  have hm := square hA hl hz hE ho hp
  have hx : e * a.coeff 2 < z * l * g :=
    (mul_le_mul_of_nonneg_left h₂'.2 he.le).trans_lt ((lt_div_iff₀ h₂).mp he')
  have hlow : 0 < e * E + t * (z * l * g) := by
    have ha₀ : 0 < a.coeff 0 := K.coeff_pos ha 0
    have ha₄ : 0 < a.coeff 4 := K.coeff_pos ha 4
    unfold E
    linarith only [mul_pos he ha₀,mul_le_mul_of_nonneg_right hx.le ht,
      mul_nonneg (mul_pos he ha₄).le (sq_nonneg t)]
  rw [pairing ha.1 hd]
  exact hlow.trans_le (add_le_add_right (mul_le_mul_of_nonneg_left hm ht) _)

end
end SPR.N4.Proper
