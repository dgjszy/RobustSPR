import SPR.N8.Raw11.Late

/-!
# Applying the two weak - root inequalities on the actual limiting box
-/

namespace SPR.N8.Data33

noncomputable section

namespace Valid

variable {B : Frame} (H : Valid B)

include H

theorem width_form : Five.Form 4 0 B.E := by
  obtain ⟨P, hd, _, he⟩ := H.even.poly
  rw [← funext he]
  exact (Five.Form.poly hd).raise (by decide)

theorem F_a : 0 < B.F B.a :=
  mul_pos (mul_pos (mul_pos (sub_pos.mpr H.ar) (sub_pos.mpr H.aπ))
    (sub_pos.mpr (H.ai.trans H.iγ))) (sub_pos.mpr (H.ai.trans H.iδ))

theorem F_b (h : First B) : B.F B.b < 0 :=
  mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
    (sub_neg.mpr (H.re.trans h.eb)) (sub_pos.mpr (h.bc.trans H.cp)))
    (sub_pos.mpr (H.bi.trans H.iγ))) (sub_pos.mpr (H.bi.trans H.iδ))

theorem F_y : B.F B.y < 0 :=
  mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg
    (sub_neg.mpr (H.ρi.trans (H.in'.trans H.ny))) (sub_neg.mpr (H.pi.trans (H.in'.trans H.ny))))
    (sub_neg.mpr (H.gn.trans H.ny))) (sub_pos.mpr (H.yN.trans H.Nd))

theorem E_x : B.E B.x < B.F B.x := by
  have h : B.L B.x < 0 := mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (sub_neg.mpr H.ix) (sub_pos.mpr H.xY))
    (sub_pos.mpr (H.xn.trans H.nO))
  exact add_lt_of_neg_right _ (mul_neg_of_pos_of_neg H.xpos h)

/-- Both prices use the same residual quadratic from the upper spectrum. -/
theorem weak_distances (h : First B) :
    2 * B.r < B.a ∧ B.a * B.b < 2 * ((B.a - B.r) * (B.b - B.r)) ∧
      B.a * B.b < 2 * ((B.s - B.a) * (B.s - B.b)) := by
  obtain ⟨L, hu⟩ := H.upper_cut h
  obtain ⟨W, hc, hn, hl, hw⟩ := H.lower_cut h
  have ht (t : ℝ) :
      ((t - B.a) * (t - B.b) * (t - B.y)) ^ 2 * L.val t - B.X t * B.E t =
        ((t - 0) * (t - B.x)) ^ 2 * W t := by
    rw [← hu, B.paired, hw]
  let D : Bridge115.Data :=
    ⟨0, B.a, B.b, B.x, B.y, le_rfl, H.ap, H.ab, H.bi.trans H.ix, H.xy,
      L.val, B.X, B.E, B.F, W, Upper566.Reading.Valid.pair L, B.weak_form,
      0, le_rfl, zero_lt_one, H.width_form,
      B.even_form, fun _ hp => L.nn hp.le, H.even.pos, hc, hn, hl, by simp [Frame.E],
      H.F_a, H.F_b h, H.E_x, H.F_y, ht⟩
  have hr : D.X B.r = 0 := by change B.X _ = 0;simp [Frame.X]
  have hs : D.X B.s = 0 := by change B.X _ = 0;simp [Frame.X]
  have h₁ := D.half H.rp H.ra hr (H.even.mono le_rfl H.rp.le)
  have h₂ := D.distances H.rp (H.rs.trans (H.si.trans H.ix)) hr (H.even.mono le_rfl H.rp.le)
  have h₃ := D.distances H.sp (H.si.trans H.ix) hs (H.even.mono le_rfl H.sp.le)
  simp only [D, sub_zero] at h₁ h₂ h₃
  exact ⟨h₁, h₂, by linarith only [h₃]⟩

end Valid

end
end SPR.N8.Data33
