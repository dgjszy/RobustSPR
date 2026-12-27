import SPR.N9.Pivot.Octic

/-!
# Read the same two factored axes at zero and the three anchors
-/

namespace SPR.N9.Pivot

noncomputable section


open Polynomial SPR.N8.Central

variable (L : Layout)

theorem e_sign : L.r = L.e ∨ L.α = L.e := by
  unfold Layout.e
  rcases le_total L.r L.α with h|h
  · exact Or.inr (max_eq_right h).symm
  exact Or.inl (max_eq_left h).symm

theorem vanish_e : evenProduct L L.e = 0 := by
  rcases e_sign L with h|h <;> simp [evenProduct,← h]

theorem vanish_s : evenProduct L L.s = 0 := by simp [evenProduct]

theorem even_zero : 0 < evenProduct L 0 := by
  have hs := L.sp
  have hh := L.xp.trans (L.xy.trans L.yh)
  have hl := hh.trans L.hl
  have hi := L.up.trans L.ui
  have hk := L.xp.trans L.xk
  have hn := L.dp.trans (L.dN.trans L.Nn)
  have hr := L.rp
  have ha := L.αp
  simp only [evenProduct,sub_zero]
  positivity

theorem even_center : 0 < evenProduct L L.d := by
  have hh := L.dx.trans (L.xy.trans L.yh)
  have hr := L.rs.trans L.sd
  have ha := L.αc.trans (L.ca.trans (L.ab.trans (L.bu.trans L.ud)))
  exact mul_pos
    (mul_pos (mul_pos (mul_pos_of_neg_of_neg (sub_neg.mpr hr) (sub_neg.mpr L.sd))
      (sub_pos.mpr hh)) (sub_pos.mpr (hh.trans L.hl)))
    (mul_pos (mul_pos (mul_pos_of_neg_of_neg (sub_neg.mpr ha)
      (sub_neg.mpr (L.iv.trans L.vd))) (sub_pos.mpr (L.dx.trans L.xk)))
      (sub_pos.mpr (L.dN.trans L.Nn)))

/-- The amplitudes may be different on the two odd readings. -/
structure Values (S : ℝ[X]) (K : ℝ) (f : ℝ → ℝ) : Prop where
  full : ∀ t, S.eval t = K * evenProduct L t + f t * oddProduct L t

namespace Values

variable {L} {S : ℝ[X]} {K : ℝ} {f : ℝ → ℝ} (V : Values L S K f)
include V

theorem zero : S.eval 0 = K * evenProduct L 0 := by
  rw [V.full]
  simp [oddProduct]

theorem center : S.eval L.d = K * evenProduct L L.d := by
  rw [V.full]
  simp [oddProduct]

theorem at_e : S.eval L.e = f L.e * oddProduct L L.e := by
  rw [V.full,vanish_e, mul_zero,zero_add]

theorem at_s : S.eval L.s = f L.s * oddProduct L L.s := by
  rw [V.full,vanish_s,mul_zero,zero_add]

end Values

end
end SPR.N9.Pivot

