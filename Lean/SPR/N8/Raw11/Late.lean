import SPR.N8.Raw11.Forms

/-!
# Lower - axis zeros and the strict late sign
-/

namespace SPR.N8.Data33

noncomputable section

namespace Valid

variable {B : Frame} (H : Valid B)

include H

open Polynomial General Filter Set Topology

theorem late_S {t : ℝ} (ht : B.y < t) : 0 < B.S t := by
  have hp := H.yp.trans ht
  obtain ⟨hs, hp', hq, _⟩ := H.spectra t hp.le
  rcases lt_or_ge t B.l with hl|hl
  · have ha := H.si.trans (H.in'.trans (H.ny.trans ht))
    have hx : B.X t < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg
        (sub_neg.mpr (H.rs.trans ha)) (sub_neg.mpr ha))
        (sub_neg.mpr (H.hn.trans (H.ny.trans ht)))) (sub_pos.mpr hl)
    have he := mul_neg_of_neg_of_pos hx (H.even.pos t hp.le)
    exact pos_of_mul_pos_right ((B.paired t) ▸ sub_pos.mpr (he.trans_le hp')) hp.le
  · have hj := H.jl.trans_le hl
    have hd := H.dy.trans ht
    have hc : B.C t < 0 :=
      mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg
        (sub_neg.mpr (H.ci.trans (H.id'.trans hd))) (sub_neg.mpr hd)) (sub_neg.mpr hj)
    have he : B.S t - B.Q t = -(B.C t * B.D t) := by unfold Frame.S Frame.Q Frame.D;ring
    exact hq.trans_lt (sub_pos.mp (he.symm ▸ neg_pos.mpr
      (mul_neg_of_neg_of_pos hc (H.odd.pos t hp.le))))

theorem lower_cut (h : First B) : ∃ W : ℝ → ℝ, Continuous W ∧
    (∀ t, 0 < t → 0 ≤ W t) ∧ (∀ t, B.y < t → 0 < W t) ∧
    ∀ t, t * B.S t = ((t - 0) * (t - B.x)) ^ 2 * W t := by
  have hs := H.atZ
  rw [h.zero] at hs
  obtain ⟨f, ⟨P, _, _, he⟩, hf⟩ := Five.Form.cut (n := 6) B.div_form hs
  have e (t : ℝ) : B.S t = t * P.eval t := by rw [hf, he, sub_zero]
  have hp (t : ℝ) (ht : 0 < t) : 0 ≤ P.eval t :=
    nonneg_of_mul_nonneg_right ((H.spectra t ht.le).1.trans_eq (e t)) ht
  have hn : ∀ t : ℝ, 0 ≤ t → 0 ≤ P.eval t := by
    intro t ht
    apply ge_of_tendsto (P.continuous.continuousWithinAt (x := t) (s := Ioi t))
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact hp u (ht.trans_lt hu)
  have hz := (mul_eq_zero.mp ((e B.x).symm.trans H.atX)).resolve_left H.xpos.ne'
  obtain ⟨W, hw⟩ := sq_dvd_of_nonnegative_contact H.xpos hn hz
  have ha (t : ℝ) : t * B.S t = ((t - 0) * (t - B.x)) ^ 2 * W.eval t := by
    rw [e, hw, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
    ring
  refine ⟨_, W.continuous, ?_, ?_, ha⟩
  · intro t ht
    apply ge_of_tendsto (W.continuous.continuousWithinAt (x := t) (s := Ioi t))
    have hx : ∀ᶠ u in 𝓝[>] t, u ≠ B.x := by
      rcases lt_or_ge t B.x with hh|hh
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hh)] with u hu
        exact ne_of_lt hu
      · filter_upwards [self_mem_nhdsWithin] with u hu
        exact (hh.trans_lt hu).ne'
    filter_upwards [self_mem_nhdsWithin, hx] with u hu hne
    have h₁ := hp u (ht.trans hu)
    rw [hw, eval_mul, eval_pow, eval_sub, eval_X, eval_C] at h₁
    exact nonneg_of_mul_nonneg_right h₁ (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
  · exact fun t ht => pos_of_mul_pos_right
      ((mul_pos (H.yp.trans ht) (H.late_S ht)).trans_eq (ha t)) (sq_nonneg _)

end Valid

end
end SPR.N8.Data33
