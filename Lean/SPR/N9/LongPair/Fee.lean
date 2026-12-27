import SPR.N9.LongPair.Distances

/-!
# A cubic width paid by three translated linear factors
-/
namespace SPR.N9.LongPair
noncomputable section

open Polynomial Bands Ratio Shift

namespace Chart
variable (C : Chart)

open SecPair PairWidth

theorem ipos : 0 < C.i := C.origin.trans C.αi
theorem Kγ : C.K < C.γ := C.KY.trans C.Yγ
theorem γpos : 0 < C.γ := C.ipos.trans (C.iK.trans C.Kγ)
theorem γN : C.γ < C.N := C.γp.trans C.pN

theorem lower_positive : 0 < (C.H false).eval C.γ := by
  rw [H,root_value C.R.ref.stable,Fin.prod_univ_four]
  have ha : C.η < C.γ := C.ηξ.trans (C.ξK.trans C.Kγ)
  have hb : C.B < C.γ := C.BY.trans C.Yγ
  have hc : C.γ < C.o := C.γq.trans (C.qW.trans C.Wo)
  simp only [← mul_assoc]
  exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg
    (mul_pos (mul_pos (C.lead_pos _ _) (sub_pos.mpr ha)) (sub_pos.mpr hb))
    (sub_neg.mpr C.γL)) (sub_neg.mpr hc)

theorem initial : (C.normWidth true).eval C.γ <
    (C.γ-C.ξ)*(C.γ-C.K)*(C.N-C.γ)*(C.W-C.γ) := by
  rw [normWidth,eval_mul,eval_C,C.odd,eval_sub]
  apply lt_of_lt_of_eq (mul_lt_mul_of_pos_left
    (sub_lt_self _ C.lower_positive) (inv_pos.mpr (C.focus_pos true)))
  rw [H,root_value C.R.ref.stable,Fin.prod_univ_four]
  change _ * (C.focus true * ((C.γ-C.ξ)*(C.γ-C.K)*(C.γ-C.N)*(C.γ-C.W))) = _
  rw [inv_mul_cancel_left₀ (C.focus_pos true).ne']
  ring

private theorem triple {g y a b c : ℝ} (hg : 0 < g) (h : g < y)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hag : a < g) (hbg : b < g) (hcg : c < g) :
    (g-a)*(g-b)*(g-c)*y^3 ≤ (y-a)*(y-b)*(y-c)*g^3 := by
  have v {x : ℝ} (hp : 0 < x) : (g-x)*y ≤ (y-x)*g := by
    linarith only [mul_pos hp (sub_pos.mpr h)]
  have hy := hg.trans h
  have va := mul_le_mul (v ha) (v hb) (mul_pos (sub_pos.mpr hbg) hy).le
    (mul_pos (sub_pos.mpr (hag.trans h)) hg).le
  have vb := mul_le_mul va (v hc) (mul_pos (sub_pos.mpr hcg) hy).le
    (mul_pos (mul_pos (sub_pos.mpr (hag.trans h)) hg)
      (mul_pos (sub_pos.mpr (hbg.trans h)) hg)).le
  linarith only [vb]

theorem terminal_fee {y : ℝ} (hy : C.p ≤ y) :
    (C.normWidth true).eval y ≤
      (C.N-C.γ)/(C.γ-C.i)*(y-C.i)*(y-C.ξ)*(y-C.K)*(C.W-C.γ) := by
  have h := C.γp.trans_le hy
  have hi := sub_pos.mpr (C.iK.trans C.Kγ)
  have hw := sub_pos.mpr (C.γq.trans (C.ql.trans C.lW))
  have ht := triple C.γpos h C.ipos (root_pos C.R.ref.stable true true 0)
    (C.ipos.trans C.iK) (C.iK.trans C.Kγ) (C.ξK.trans C.Kγ) C.Kγ
  have he := PairWidth.growth (C.normal true).coeff C.odd_bound C.γpos h
  have hm := he.trans (mul_le_mul_of_nonneg_right C.initial.le
    (pow_pos (C.γpos.trans h) 3).le)
  apply le_of_mul_le_mul_right _ (pow_pos C.γpos 3)
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hm hi.le,
    mul_le_mul_of_nonneg_right ht (mul_pos (sub_pos.mpr C.γN) hw).le]

end Chart

end
end SPR.N9.LongPair
