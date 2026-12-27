import SPR.N8.Five.Remove
import SPR.N8.Middle.Exclusion

/-!
# Evaluating four spectra before division by their shared positive scale
-/

namespace SPR.N8.Five

open Polynomial

noncomputable section

open General General.RadiusBound Middle View

variable {K : Box 8} {W : Witness K} {o b : Bool}
  {t a u v x y m p : Fin W.chart.rows}
  (R : W.Regular) (h : Pattern W.chart W.left W.right o b t a u v x y m p)

/-- The lower even endpoint is fixed throughout the odd-width subtraction. -/
structure Normal (W : Witness K) (o : Bool) (A : Layout) where
  L : Twin.Pair
  Q : ℝ → ℝ
  qform : Form 4 1 Q
  γ : ℝ
  δ : ℝ
  gp : 0 < γ
  dp : 0 < δ
  sp : 0 < scale W o
  base : ∀ z, (View.spectrum K W.poly o false false).eval z = scale W o * A.S L z
  axis : ∀ z, z * (od o (oddAxis W.poly)).eval z = scale W o * γ * A.T z
  finish : A.S L A.l = γ*A.T A.l*(H K o false).eval A.l
  odd : ∀ z, A.S L z+γ*A.T z*(D K o).eval z = A.U z^2*Q z
  left : ∀ z, (View.spectrum K W.poly o true false).eval z =
    scale W o*(A.S L z+δ*A.X z*(ev o (evenWidth K)).eval z)
  right : ∀ z, (View.spectrum K W.poly o true true).eval z =
    scale W o*(A.S L z+γ*A.T z*(D K o).eval z+δ*A.X z*(ev o (evenWidth K)).eval z)
  low : ∀ z, (View.spectrum K W.poly o false true).eval z =
    scale W o*(A.S L z+γ*A.T z*(D K o).eval z)

theorem normal : Nonempty (Normal W o (place R h)) := by
  let A := place R h
  let P := ev o (evenAxis W.poly)
  let f := scale W o
  obtain ⟨hp,hf,_,hx⟩ := amplitudes R h
  obtain ⟨k,hk,ht⟩ := odd R h
  obtain ⟨L,Q,hq,hs,hu⟩ := remove R h
  have hn : f ≠ 0 := hf.ne'
  have he : ∀ z, (View.spectrum K W.poly o false true).eval z =
      f*(A.S L z+k/f*A.T z*(D K o).eval z) := by
    intro z
    rw [spectrum_gap,ht,hs]
    change f *_+_ = _
    field_simp
    ring
  refine ⟨⟨L,Q,hq,k/f,P.leadingCoeff/f,div_pos hk hf,div_pos hp hf,hf,hs,?_,?_,?_,?_,?_,he⟩⟩
  · intro z
    change _ = f * (k / f) * A.T z
    rw [ht,mul_div_cancel₀ _ hn]
  · have hh := hs A.l
    rw [View.spectrum,eval_add,eval_mul,eval_mul,eval_mul,eval_X,ht,
      show P.eval A.l = 0 from (R.four o).fourth,zero_mul,zero_add] at hh
    change _ = f*A.S L A.l at hh
    change A.S L A.l = k/f*A.T A.l*_
    field_simp
    linear_combination -hh
  · exact fun z => mul_left_cancel₀ hn ((he z).symm.trans (hu z))
  · intro z
    rw [← W.even_difference,hx,hs]
    change f*_+P.leadingCoeff*_ * _ = f*(_+P.leadingCoeff/f*_ * _)
    field_simp
  · intro z
    rw [← W.even_difference,hx,he]
    change f*_+P.leadingCoeff*_ * _ = f*(_+P.leadingCoeff/f*_ * _)
    field_simp
    ring

end
end SPR.N8.Five
