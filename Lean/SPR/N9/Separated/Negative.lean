import SPR.N9.Separated.Limit
import SPR.N9.Separated.Stable

/-!
# Excluding every nonzero weak numerator at every sufficiently small scale

The compact sphere included all signs. There is no condition on the
unknown real numerator other than the stated degree bound.
-/

namespace SPR.N9.Separated

noncomputable section

open Polynomial General General.WideBoxes General.RadiusBound General.Interface Set Filter
open scoped Topology

variable {K : RawBox 9} {c d b : ℝ[X]}

private theorem undo {s : ℝ} (hs : 0 < s) {b : ℝ[X]} (hb : b ≠ 0)
    (hd : b.natDegree ≤ 9) :
    ∃ (u : Vec) (r : ℝ), ‖u‖ = 1 ∧ 0 < r ∧ ∀ i : Fin 10, b.coeff i = r * balance s u i := by
  let v : Vec := fun i ↦ b.coeff i / weight s i
  have hv (i : Fin 10) : weight s i * v i = b.coeff i :=
    mul_div_cancel₀ _ (weight_pos hs i).ne'
  have he : v ≠ 0 := by
    intro h
    let j : Fin 10 := ⟨b.natDegree, by omega⟩
    have h₀ : v j = 0 := congrFun h j
    apply leadingCoeff_ne_zero.mpr hb
    change b.coeff j = 0
    rw [← hv, h₀, mul_zero]
  have hp := norm_pos_iff.mpr he
  refine ⟨‖v‖⁻¹ • v, ‖v‖, ?_, hp, fun i ↦ ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hp, inv_mul_cancel₀ hp.ne']
  simp only [balance, Pi.smul_apply, smul_eq_mul]
  rw [← hv i]
  field_simp

theorem negative_near (hl : Hard (low K)) (hr : Hard (low K.flip)) :
    ∀ᶠ s : ℝ in 𝓝 0, ∀ hs : 0 < s, (family K (sq_pos_of_pos hs)).NegativeTests := by
  filter_upwards [blocked hl hr] with s h
  intro hs b hb hd
  obtain ⟨u,r,hu,hp,hc⟩ := undo hs hb hd
  obtain ⟨v,hv,t,ht,hneg⟩ := h hs u hu
  refine ⟨_,original hv (sq_pos_of_pos hs),Real.sqrt t,?_⟩
  rw [identity (polynomial_degree_le _) hd (polynomial_coeff _)
    (v := fun i ↦ r * balance s u i) hc, Real.sq_sqrt ht.le, pair_scale]
  exact mul_neg_of_pos_of_neg hp hneg

theorem strong (hl : Hard (low K)) (hr : Hard (low K.flip)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, ∀ hp : 0 < h, h < δ → (family K hp).NegativeTests := by
  have ht : ∀ᶠ s : ℝ in 𝓝 0, 0 < s → ∀ hp : 0 < s^2, (family K hp).NegativeTests := by
    filter_upwards [negative_near hl hr] with s he
    exact fun hs _ ↦ he hs
  obtain ⟨δ,hδ,hf⟩ := from_square (P := fun h ↦ ∀ hp : 0 < h, (family K hp).NegativeTests) ht
  exact ⟨δ,hδ,fun h hp hd ↦ hf h hp hd hp⟩

end
end SPR.N9.Separated
