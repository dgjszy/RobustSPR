import SPR.N8.Vertical.TestLeft

/-!
# All three prices are valid on the entire compactified interval
-/

namespace SPR.N8.Vertical

open Polynomial

noncomputable section

open Certificate.Grid

namespace Test

open Horizontal.Test
open Horizontal (cap mix loc location)

namespace Inside

variable {F : Full} {b : Cell} (h : Inside F b)

include h

set_option maxHeartbeats 500000 in
-- The price, the cap and the two endpoints are controlled separately.
theorem left_ok {l u m : Fr} {x H : ℝ} (hl : Lo l x) (hu : Hi u x) (ht : x < 1)
    (hh : Hi m H)
    (hx : mix x F.v₀ ^ 3 * mix x F.v₀ < H * cap F.k F.h x / F.coeff * F.expense x F.v₀) :
    left b l u m = false := by
  apply Bool.eq_false_iff.mpr
  intro he
  simp only [left,Bool.and_eq_true,decide_eq_true_eq,positive] at he
  obtain ⟨⟨⟨⟨pt,pv⟩,pl⟩,pu⟩,hc⟩ := he
  have hg := h.peak_bound hl hu ht.le pl pu
  have hp := (hh.mul hg).div (l1.add (((h.al.mul h.kl).mul h.el).mul h.tl)) F.coeff_pos
  have hlx := below hl pl
  have hlt := hlx.trans ht.le
  have hs := exact_val l pl
  have t := below h.near_lo pt
  have v := above h.far_hi pv
  have t₁ := exact_val _ pt
  have v₁ := exact_val _ pv
  have t₂ := t.trans F.v_le
  have v₂ := unit pv
  obtain ⟨X,Y,hX,hY,h₁,h₂⟩ := Horizontal.Test.line t v
  have hb := quartic_test hp (h.cost_hi pl hu pt t₂) (h.cost_hi pl hu pv v₂)
    (mix_bound hs.1 t₁.2 hlt t₂) (mix_bound hs.1 v₁.2 hlt v₂)
    (mix_bound hs.1 t₁.2 hlt t₂) (mix_bound hs.1 v₁.2 hlt v₂) hX hY h₁ hc
  have heq :
      expense F x (val l) (val (near b))*X+expense F x (val l) (val (far b))*Y =
        expense F x (val l) F.v₀ := by
    unfold expense
    linarith only [congrArg (fun t => (1+F.j*x/8)*t) h₁,
      congrArg (fun t => (val l/8-(1+F.j*x/8))*t) h₂]
  rw [blend h₁ h₂,heq] at hb
  have vp : 0 < F.v₀ := div_pos F.sp (add_pos F.kp F.sp)
  have vt : F.v₀ < 1 := (div_lt_one (add_pos F.kp F.sp)).mpr
    (lt_add_of_pos_left _ F.kp)
  refine hx.not_ge (adjust hp.nn ?_ ?_ ?_ hb ?_)
  · unfold mix
    linarith only [vt,mul_nonneg hs.1.nn vp.le]
  · unfold mix
    linarith only [mul_le_mul_of_nonneg_right hlx vp.le]
  · unfold mix expense
    linarith only [vt,mul_nonneg (mul_nonneg (F.up.trans_le F.ju).le hl.nn)
      (sub_nonneg.mpr vt.le)]
  · unfold Full.expense expense mix
    ring

end Inside

end Test

end
end SPR.N8.Vertical
