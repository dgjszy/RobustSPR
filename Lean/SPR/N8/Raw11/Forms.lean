import SPR.N8.Raw12.Far
import SPR.N8.Upper566.Early
import SPR.N8.Upper566.Peel

/-!
# Two polynomial spectra on the boundary of word 011334566
-/

namespace SPR.N8.Data33

noncomputable section

open Five Polynomial

theorem cubic_left (a b c : ℝ) : Form 3 (-1) (fun t => (a - t) * (b - t) * (c - t)) := by
  have he : (fun t => (a - t) * (b - t) * (c - t)) =
    fun t => -1 * ((t - a) * (t - b) * (t - c)) := by
    funext t
    ring
  rw [he]
  simpa only [mul_one] using
    (((Form.linear a).mul (Form.linear b)).mul (Form.linear c)).times (-1)

namespace Frame

variable (B : Frame)
open Upper566.Reading.Valid

theorem weak_form : Form 4 1 B.X := quartic B.r B.s B.h B.l
theorem even_form : Form 4 1 B.F := quartic B.ρ B.π B.γ B.δ
theorem div_form : Form 7 1 B.S := by
  have h : Form 3 1 (fun t => -B.L t) := by
    simpa only [neg_mul, one_mul, neg_neg, L, mul_one] using
      (cubic_left B.i B.Y B.O).times (-1)
  have k : Form 6 ((-1) * (B.g * (-1))) (fun t => B.C t * B.minus t) :=
    (cubic_left B.c B.d B.j).mul ((cubic_left B.η B.k B.n).times B.g)
  simpa only [one_mul, add_zero, S] using! (B.weak_form.mul h).add (k.raise (by decide : 6 < 7))

theorem upper_form : Form 8 1 B.P := by
  have hm := ((Form.linear 0).mul (cubic_left B.c B.d B.j)).mul
    ((cubic_left B.η B.k B.n).times B.g)
  simpa only [one_mul, add_zero, sub_zero, P, C, minus] using!
    (B.weak_form.mul B.even_form).add (hm.raise (by decide : 7 < 8))

theorem paired (t : ℝ) : B.P t - B.X t * B.E t = t * B.S t := by
  unfold P E S
  ring

end Frame

namespace Valid

variable {B : Frame} (H : Valid B)
include H

theorem F_zero : 0 < B.F 0 := by
  simp only [Frame.F, sub_zero]
  exact mul_pos (mul_pos (mul_pos H.ρp H.πp) H.γp) H.δp

theorem P_zero : 0 < B.P 0 := by
  rw [Frame.P, zero_mul, zero_mul, add_zero]
  have hx : 0 < B.X 0 := by
    simp only [Frame.X, sub_zero]
    exact mul_pos (mul_pos (mul_pos H.rp H.sp) H.hp) H.lp
  exact mul_pos hx H.F_zero

theorem upper_cut (h : First B) : ∃ L : Twin.Pair, ∀ t, B.P t =
    ((t - B.a) * (t - B.b) * (t - B.y)) ^ 2 * L.val t := by
  obtain ⟨P, hd, ht, he⟩ := B.upper_form
  have hr : Early.Ray P := ⟨H.P_zero.trans_eq (he 0), fun t hp =>
    (H.spectra t hp).2.1.trans_eq (he t)⟩
  obtain ⟨L, hL⟩ := Upper566.peel hr hd (ht.symm ▸ one_pos) H.ap H.ab
    (H.bi.trans (H.in'.trans H.ny)) ((he _).symm.trans H.atA)
    ((he _).symm.trans h.atB) ((he _).symm.trans H.atY)
  exact ⟨L, fun t => by rw [he, hL, ht, one_mul]⟩

end Valid

end
end SPR.N8.Data33
