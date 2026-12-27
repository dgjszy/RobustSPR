import SPR.N8.Head11.Bands

/-!
# Strict lower endpoint signs at the two chords
-/

namespace SPR.N8.Head11

open Polynomial

noncomputable section

open General General.RadiusBound Five View Chord Middle

namespace Bands

variable {K : Box 8} {W : Witness K} {o : Bool} {B : Data} {b : ℝ} (Z : Bands W o B b)

include Z

theorem bp : 0 < b := B.apos.trans Z.ab
theorem bu : b < B.u := Z.bc.trans B.cu

theorem fa : (E K o false).eval B.a < 0 := by
  have hf := W.even_four o false
  have he := E_zero W.stable o false
  have h₀ := (hf.top he (W.band_pos o 0 false)).1
  have h₁ := sub_neg.mpr (Z.τ.trans B.τa)
  have h₂ : B.a < W.band o 2 false :=
    B.ac.trans_le (Z.c.trans (W.band_lt o (by decide)).le)
  have h₃ := h₂.trans hf.sh
  have h₄ := h₃.trans hf.hk
  rw [hf.factor (by intro h; simp [h] at he)]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg h₀ h₁) (sub_pos.mpr h₂)) (sub_pos.mpr h₃)) (sub_pos.mpr h₄)

theorem hv : (H K o false).eval B.v < 0 := by
  let P := H K o false
  let r : Fin 3 → ℝ := ![W.band o 1 false,W.band o 3 false,W.band o 5 false]
  have hm : StrictMono r := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    · exact W.band_lt o (by decide : rootIndex 1 false < rootIndex 3 false)
    · exact W.band_lt o (by decide : rootIndex 3 false < rootIndex 5 false)
  have hz : ∀ i, P.eval (r i) = 0 := by
    intro i
    fin_cases i
    · exact W.band_odd_zero o 1 false (by decide)
    · exact W.band_odd_zero o 3 false (by decide)
    · exact W.band_odd_zero o 5 false (by decide)
  have hc : P.coeff 3 < 0 := H_top _ _ W.stable _
  have hn : P ≠ 0 := by intro h; simp [h] at hc
  have hd : P.natDegree ≤ 3 := H_degree _ _ _
  have h₀ : P.leadingCoeff < 0 := by
    rw [leadingCoeff,hd.antisymm (le_natDegree_of_ne_zero hc.ne)]
    exact hc
  change P.eval B.v < 0
  conv_lhs => rw [factor_of_distinct_roots hn hd _ hm.injective hz,Fin.prod_univ_three]
  simp only [eval_mul,eval_sub,eval_X,eval_C]
  exact mul_neg_of_neg_of_pos h₀ (mul_pos_of_neg_of_neg
    (mul_neg_of_pos_of_neg (sub_pos.mpr ((Z.b₁.trans Z.bu).trans B.uv))
      (sub_neg.mpr (B.vx.trans Z.x))) (sub_neg.mpr (B.vy.trans Z.g)))

end Bands

end
end SPR.N8.Head11
