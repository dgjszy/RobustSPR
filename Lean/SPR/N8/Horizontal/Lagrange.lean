import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Reading a monic quartic at five ordered points

In the leading coefficient identity the first, middle and last
contributions have positive denominators. Only their signs matter.
-/

namespace SPR.N8.Horizontal

open Polynomial

noncomputable section

open Finset

variable {a c v d w : ℝ}

theorem leading (P : ℝ[X]) (hp : P.natDegree ≤ 4)
    (h₁ : a < c) (h₂ : c < v) (h₃ : v < d) (h₄ : d < w) :
    P.coeff 4 =
      P.eval a / ((a - c) * (a - v) * (a - d) * (a - w))+
      P.eval c / ((c - a) * (c - v) * (c - d) * (c - w))+
      P.eval v / ((v - a) * (v - c) * (v - d) * (v - w))+
      P.eval d / ((d - a) * (d - c) * (d - v) * (d - w))+
      P.eval w / ((w - a) * (w - c) * (w - v) * (w - d)) := by
  let f : Fin 5 → ℝ := ![a,c,v,d,w]
  have hm : StrictMono f := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    · exact h₁
    · exact h₂
    · exact h₃
    · exact h₄
  have hd : P.degree < (univ : Finset (Fin 5)).card := by
    refine degree_le_natDegree.trans_lt ?_
    norm_cast
    simp
    omega
  have h := Lagrange.coeff_eq_sum (s := univ) hm.injective.injOn hd
  have h0 : (univ : Finset (Fin 5)).erase 0 = {1,2,3,4} := by decide
  have h1 : (univ : Finset (Fin 5)).erase 1 = {0,2,3,4} := by decide
  have h2 : (univ : Finset (Fin 5)).erase 2 = {0,1,3,4} := by decide
  have h3 : (univ : Finset (Fin 5)).erase 3 = {0,1,2,4} := by decide
  have h4 : (univ : Finset (Fin 5)).erase 4 = {0,1,2,3} := by decide
  have hs (g : Fin 5 → ℝ) : ∑ i, g i = g 0+(g 1+(g 2+(g 3+g 4))) := by
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    rfl
  rw [hs,h0,h1,h2,h3,h4] at h
  simp (disch := decide) [Finset.prod_insert,f] at h
  simpa only [mul_assoc,add_assoc] using h

theorem price (P : ℝ[X]) (hp : P.natDegree ≤ 4) (hm : P.coeff 4 = 1)
    (h₁ : a < c) (h₂ : c < v) (h₃ : v < d) (h₄ : d < w)
    (ha : P.eval a < 0) (hv : P.eval v < 0) (hw : P.eval w < 0) :
    d - c < -P.eval c / ((c - a) * (v - c) * (w - c)) -
      P.eval d / ((d - a) * (d - v) * (w - d)) := by
  have h := leading P hp h₁ h₂ h₃ h₄
  rw [hm] at h
  have ha' := div_neg_of_neg_of_pos ha (mul_pos_of_neg_of_neg
    (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (sub_neg.mpr h₁)
      (sub_neg.mpr (h₁.trans h₂))) (sub_neg.mpr (h₁.trans (h₂.trans h₃))))
    (sub_neg.mpr (h₁.trans (h₂.trans (h₃.trans h₄)))))
  have hv' := div_neg_of_neg_of_pos hv (mul_pos_of_neg_of_neg
    (mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr (h₁.trans h₂)) (sub_pos.mpr h₂))
      (sub_neg.mpr h₃)) (sub_neg.mpr (h₃.trans h₄)))
  have hw' := div_neg_of_neg_of_pos hw (mul_pos (mul_pos (mul_pos
    (sub_pos.mpr (h₁.trans (h₂.trans (h₃.trans h₄)))) (sub_pos.mpr (h₂.trans (h₃.trans h₄))))
      (sub_pos.mpr (h₃.trans h₄))) (sub_pos.mpr h₄))
  have ht : 1 < P.eval c/((c-a)*(c-v)*(c-d)*(c-w))+
      P.eval d/((d-a)*(d-c)*(d-v)*(d-w)) := by linarith only [h,ha',hv',hw']
  have hd := sub_pos.mpr (h₂.trans h₃)
  rw [show (c-a)*(c-v)*(c-d)*(c-w) = -((c-a)*(v-c)*(w-c))*(d-c) by ring,
    show (d-a)*(d-c)*(d-v)*(d-w) = -((d-a)*(d-v)*(w-d))*(d-c) by ring,
    div_mul_eq_div_div,div_mul_eq_div_div,← add_div,lt_div_iff₀ hd,
    one_mul,div_neg,div_neg,← neg_div,← sub_eq_add_neg] at ht
  exact ht

end
end SPR.N8.Horizontal
