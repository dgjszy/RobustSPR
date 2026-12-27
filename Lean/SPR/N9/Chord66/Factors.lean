import SPR.N9.Chord66.Link

/-!
# Linear factors on the two sides of the interval
-/
namespace SPR.N9.Chord66
noncomputable section

open SPR.N8.Fourth (Rate)
open Quartet

namespace Link
variable {u v β a b : ℝ}

private theorem scalar {A B D E : ℝ} (h : β < u) (hv : u < v)
    (he : 0 ≤ E) (hab : B ≤ A)
    (h₁ : A-B = (v-u)*D) (h₂ : (u-β)*D ≤ (v-β)*B*E) :
    2*(u-β)*(A-B) ≤ (v-β)*(v-u)*(A+B)*E := by
  have ha := mul_le_mul_of_nonneg_left h₂ (sub_pos.mpr hv).le
  have hb := mul_nonneg (mul_nonneg (mul_nonneg (sub_pos.mpr (h.trans hv)).le
    (sub_pos.mpr hv).le) (sub_nonneg.mpr hab)) he
  rw [h₁]
  linarith only [ha,hb]

theorem early (h : β < u) (hv : u < v) (ha : a < b) (hb : b ≤ β) :
    Link u v β (fun t => t-a) (fun t => t-b) := by
  have hu := hb.trans_lt h
  have ha₁ := sub_pos.mpr (ha.trans hu)
  have ha₂ := sub_pos.mpr (ha.trans (hu.trans hv))
  have hb₁ := sub_pos.mpr hu
  have hb₂ := sub_pos.mpr (hu.trans hv)
  have he : (u-a)*(v-b) - (v-a)*(u-b) = (v-u)*(b-a) := by ring
  have hl := sub_nonneg.mp (he.ge.trans' (mul_pos (sub_pos.mpr hv) (sub_pos.mpr ha)).le)
  refine ⟨ha₁,ha₂,hb₁,hb₂,hl,_,_,rise (ha.trans (hu.trans hv)),rise (hu.trans hv),?_⟩
  apply scalar h hv
    (sub_nonneg.mpr (one_div_le_one_div_of_le hb₂ (sub_le_sub_left ha.le _))) hl he
  field_simp
  linarith only [mul_nonneg (mul_pos (sub_pos.mpr hv)
    (sub_pos.mpr ha)).le (sub_nonneg.mpr hb)]

theorem late (h : β < u) (hv : u < v) (ha : v < a) (hb : a ≤ b) :
    Link u v β (fun t => a-t) (fun t => b-t) := by
  have ht := ha.trans_le hb
  have ha₁ := sub_pos.mpr (hv.trans ha)
  have ha₂ := sub_pos.mpr ha
  have hb₁ := sub_pos.mpr (hv.trans ht)
  have hb₂ := sub_pos.mpr ht
  have he : (a-u)*(b-v) - (a-v)*(b-u) = (v-u)*(b-a) := by ring
  have hl := sub_nonneg.mp (he.ge.trans' (mul_nonneg (sub_pos.mpr hv).le (sub_nonneg.mpr hb)))
  refine ⟨ha₁,ha₂,hb₁,hb₂,hl,_,_,down ha,down ht,?_⟩
  apply scalar h hv (sub_nonneg.mpr (neg_le_neg
    (one_div_le_one_div_of_le ha₂ (sub_le_sub_right hb _)))) hl he
  field_simp
  linarith only [mul_nonneg (mul_pos (sub_pos.mpr hv)
    (sub_pos.mpr (h.trans (hv.trans ht)))).le (sub_nonneg.mpr hb)]

theorem last (h : β < u) (hv : u < v) (ha : v < a) :
    Link u v β (fun t => a-t) (fun _ => 1) := by
  have h₁ := sub_pos.mpr (hv.trans ha)
  have h₂ := sub_pos.mpr ha
  have hm : (a-v)*1 ≤ (a-u)*1 := by linarith only [hv]
  refine ⟨h₁,h₂,one_pos,one_pos,hm,_,0,down ha,?_,?_⟩
  · simp [Rate,hasDerivAt_const]
  apply scalar (D := 1) h hv (by simp [ha.le]) hm (by ring)
  field_simp
  linarith only [hv]

end Link

end
end SPR.N9.Chord66
