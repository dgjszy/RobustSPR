import SPR.N8.Orientation.EndBand
import SPR.N8.Third.Strip
import SPR.N8.Head.Factor

/-!
# Factoring out the actual oriented origin

In both readings divide the spectrum by the positive leading coefficient
of the weak even block and by the physical squared frequency. Its odd
summand is a common polynomial of degree at most six. The leading
coefficient of the seventh-degree polynomial left is exactly that of
the chosen even denominator end.
-/

namespace SPR.N8.Witness.OneEnd

open Polynomial SPR.General SPR.General.RadiusBound View Third

noncomputable section

variable {K : Box 8} {W : Witness K} {d : Bool} (R : W.OneEnd d)

/-- Common odd term after division by t and the positive scale. -/
def oddTerm (W : Witness K) (d : Bool) :=
  C (ev d (evenAxis W.poly)).leadingCoeff⁻¹ *
    (od d (oddAxis W.poly) * H K d true)

theorem odd_degree (W : Witness K) (d : Bool) : (oddTerm W d).natDegree ≤ 6 := by
  have hd : (od d (oddAxis W.poly)).natDegree ≤ 3 :=
    od_degree _ (oddAxis_degree_le (natDegree_numeratorPoly_le _))
  exact (natDegree_C_mul_le ..).trans (natDegree_mul_le.trans
    (Nat.add_le_add hd (H_degree _ _ _)))

/-- The lower or upper even corner, with the weak endpoint removed. -/
def sheet (e : Bool) :=
  oddTerm W d + ((X-C (R.root 1))*(X-C (R.root 3))*(X-C (R.root 5))) * E K d e

theorem eval_sheet (e : Bool) (t : ℝ) :
    (R.sheet e).eval t = (oddTerm W d).eval t -
      triple (R.root 1) (R.root 3) (R.root 5) t * (E K d e).eval t := by
  simp only [sheet,eval_add,eval_mul,eval_sub,eval_C,eval_X,triple]
  ring

theorem physical (e : Bool) (t : ℝ) :
    (View.spectrum K W.poly d e true).eval t =
      (ev d (evenAxis W.poly)).leadingCoeff * t * (R.sheet e).eval t := by
  have h := R.leading
  have hn := leadingCoeff_ne_zero.mp h.ne'
  rw [View.spectrum,eval_add,eval_mul,eval_mul,eval_mul,eval_X,R.four.factor hn,R.eval_sheet]
  simp only [oddTerm,eval_mul,eval_C,triple]
  field_simp
  ring

theorem sheet_zero (e : Bool) {t : ℝ} (ht : 0 < t)
    (he : (View.spectrum K W.poly d e true).eval t = 0) : (R.sheet e).eval t = 0 := by
  rw [R.physical] at he
  exact (mul_eq_zero.mp he).resolve_left (mul_pos R.leading ht).ne'

theorem properties (e : Bool) : Sheet (R.sheet e) 7 := by
  let B := (X-C (R.root 1))*(X-C (R.root 3))*(X-C (R.root 5))
  have hb : B.Monic := ((monic_X_sub_C _).mul (monic_X_sub_C _)).mul (monic_X_sub_C _)
  have hd : B.natDegree = 3 := by
    simp only [B,natDegree_mul ((monic_X_sub_C (R.root 1)).mul (monic_X_sub_C (R.root 3))).ne_zero
      (monic_X_sub_C (R.root 5)).ne_zero,natDegree_mul (monic_X_sub_C (R.root 1)).ne_zero
      (monic_X_sub_C (R.root 3)).ne_zero,natDegree_X_sub_C]
  have hd' := (W.even_four d e).degree
  have hq := odd_degree W d
  constructor
  · exact natDegree_add_le_of_degree_le (hq.trans (by decide))
      (natDegree_mul_le.trans (Nat.add_le_add hd.le hd'))
  · have hh : B.coeff 3 = 1 := hd ▸ hb.coeff_natDegree
    obtain ⟨hp,he⟩ := (W.even_four d e).top (E_zero W.stable _ _) (W.band_pos _ _ _)
    change 0 < (oddTerm W d + B * E K d e).coeff 7
    rw [coeff_add,coeff_eq_zero_of_natDegree_lt (hq.trans_lt (by decide : 6 < 7)),
      zero_add,show 7 = 3+4 by rfl,coeff_mul_add_eq_of_natDegree_le hd.le hd',hh,one_mul,he]
    exact hp
  · intro t ht
    have hh := W.spectrum_nonneg d e true t ht
    rw [R.physical] at hh
    exact nonneg_of_mul_nonneg_right hh (mul_pos R.leading ht)

theorem third_zero (W : Witness K) (d : Bool) :
    (oddTerm W d).eval (W.band d 5 true) = 0 := by
  rw [oddTerm,eval_mul,eval_mul,W.band_odd_zero d 5 true (by decide),mul_zero,mul_zero]

end
end SPR.N8.Witness.OneEnd
