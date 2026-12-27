import SPR.N9.Anchor.Frame

/-!
# Elementary distance ratios on the three initial rows
-/

namespace SPR.N9.Anchor

noncomputable section

open Polynomial Bands Ratio Normal

namespace Frame

variable (L : Frame)

variable {e f : ℝ}

theorem x_pos : 0 < L.x := div_pos (sub_pos.mpr L.τr) (sub_pos.mpr L.rb)
theorem x_price : L.x < L.price := by
  apply (div_lt_div_iff₀ (sub_pos.mpr L.rb) (sub_pos.mpr L.ab)).mpr
  linarith only [mul_pos (sub_pos.mpr L.τb) (sub_pos.mpr L.ra)]

theorem price_pos : 0 < L.price := L.x_pos.trans L.x_price

theorem mp (h : L.b < e) : 0 < L.m e :=
  div_pos (sub_pos.mpr h) (sub_pos.mpr (L.τb.trans h))

theorem ml (h : L.b < e) : L.m e ≤ 1 :=
  (div_le_one (sub_pos.mpr (L.τb.trans h))).mpr (sub_le_sub_left L.τb.le _)

theorem mm (h : L.b < e) (hf : e < f) : L.m e ≤ L.m f := by
  apply (div_le_div_iff₀ (sub_pos.mpr (L.τb.trans h))
    (sub_pos.mpr (L.τb.trans (h.trans hf)))).mpr
  linarith only [mul_pos (sub_pos.mpr L.τb) (sub_pos.mpr hf)]

theorem np (h : L.a < e) : 0 < L.n e :=
  div_pos (sub_pos.mpr h) (sub_pos.mpr (L.τa.trans h))

theorem nm (h : L.a < e) (hf : e < f) : L.n e ≤ L.n f := by
  apply (div_le_div_iff₀ (sub_pos.mpr (L.τa.trans h))
    (sub_pos.mpr (L.τa.trans (h.trans hf)))).mpr
  linarith only [mul_pos (sub_pos.mpr L.τa) (sub_pos.mpr hf)]

theorem wp (h : L.τ < e) (hf : e < L.b) : 0 < L.w e :=
  div_pos (sub_pos.mpr hf) (sub_pos.mpr h)

theorem wm (he : L.τ < e) (h : e < f) : L.w f ≤ L.w e := by
  apply (div_le_div_iff₀ (sub_pos.mpr (he.trans h)) (sub_pos.mpr he)).mpr
  linarith only [mul_pos (sub_pos.mpr L.τb) (sub_pos.mpr h)]

theorem wm_eq (e : ℝ) : L.m e = -L.w e := by rw [m,w,← neg_div,neg_sub]

theorem J_pos : 0 < L.J := mul_pos (by have := L.price_pos; positivity) (L.np L.ac)

theorem J_eq : 1 - L.J = L.price * L.w L.c := by
  have := sub_pos.mpr L.ab
  have := sub_pos.mpr (L.τa.trans L.ac)
  unfold J price w n
  field_simp
  ring

theorem w_price : L.price * L.w L.a = 1 := by
  have := sub_pos.mpr L.ab
  have := sub_pos.mpr L.τa
  unfold price w
  field_simp

theorem n_le : (1 + L.price * L.m L.u) * L.n L.π ≤ L.n L.d := by
  have hπ := L.nm (L.aρ.trans (L.ρη.trans (L.ηξ.trans L.ξπ))) L.πb
  have h := L.nm (L.ab.trans L.bu) (L.uv.trans L.vd)
  have heu : (1 + L.price * L.m L.u) * L.n L.b = L.n L.u := by
    have := sub_pos.mpr L.ab
    have := sub_pos.mpr L.τb
    have := sub_pos.mpr (L.τb.trans L.bu)
    unfold price m n
    field_simp
    ring
  rw [← heu] at h
  exact (mul_le_mul_of_nonneg_left hπ
    (add_pos zero_lt_one (mul_pos L.price_pos (L.mp L.bu))).le).trans h

end Frame

end
end SPR.N9.Anchor

