import SPR.N8.Exposure33.Dense

/-!
# Pairing the larger early pole with the upper even zero
-/

namespace SPR.N8.Data33

noncomputable section

namespace Frame

variable (B : Frame)

def φ (t : ℝ) := B.U t * B.phi t
def pair (b t : ℝ) := (t - B.π) / (t * (t - b))
def pairWeight (a t : ℝ) :=
  B.M * (1 + (B.A - B.cross) / (t - B.A)) * (1 + (a - B.ρ) / (t - a))

end Frame

namespace Valid

variable {B : Frame} (H : Valid B)

include H

theorem phi_formula {t : ℝ} (ht : B.A < t) :
    B.phi t = 1 + (B.A - B.i + B.gap + B.prod / t) / (t - B.A) := by
  have hp := H.Ap.trans ht
  have ha := sub_pos.mpr ht
  unfold Frame.phi Frame.gap Frame.prod
  field_simp
  ring

theorem phi_gt {t : ℝ} (ht : B.A < t) : 1 < B.phi t := by
  rw [H.phi_formula ht]
  exact lt_add_of_pos_right _ (div_pos (add_pos (add_pos (sub_pos.mpr H.iA) H.gap_pos)
    (div_pos H.prod_pos (H.Ap.trans ht))) (sub_pos.mpr ht))

theorem φ_gt {t : ℝ} (ht : B.A < t) : 1 < B.φ t :=
  (H.phi_gt ht).trans (lt_mul_of_one_lt_left (one_pos.trans (H.phi_gt ht))
    (H.high_of_cross (H.cross_i.trans (H.iA.trans ht))))

theorem phi_mono {u t : ℝ} (hu : B.A < u) (h : u ≤ t) : B.phi t ≤ B.phi u := by
  have ha := sub_pos.mpr hu
  have hp := H.Ap.trans hu
  have hg := H.gap_pos
  have hr := H.prod_pos
  have hi := sub_pos.mpr H.iA
  rw [H.phi_formula (hu.trans_le h), H.phi_formula hu]
  gcongr

theorem pair_mono {b u t : ℝ} (hb : b < B.π) (hu : B.n ≤ u) (h : u ≤ t)
    (he : B.π * (B.π - b) < (B.n - B.π) ^ 2) :
    B.pair b t ≤ B.pair b u := by
  have hp := H.pi.trans H.in'
  have hh := sub_pos.mpr hp
  have h₁ := sub_pos.mpr ((hb.trans hp).trans_le hu)
  have h₂ := sub_pos.mpr (((hb.trans hp).trans_le hu).trans_le h)
  rw [Frame.pair, Frame.pair, div_le_div_iff₀ (mul_pos (H.np.trans_le (hu.trans h)) h₂)
    (mul_pos (H.np.trans_le hu) h₁)]
  have h₃ : B.π * (B.π - b) < (u - B.π) * (t - B.π) := by
    rw [sq] at he
    exact he.trans_le (mul_le_mul (sub_le_sub_right hu _) (sub_le_sub_right (hu.trans h) _)
      hh.le (sub_pos.mpr (hp.trans_le hu)).le)
  linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_pos.mpr h₃).le]

theorem pair_angle {a b t : ℝ} (ha : a < B.π) (hb : b < B.π)
    (e : ∀ u, (u - B.c) * (u - B.ξ) = (u - a) * (u - b)) (ht : B.A < t) :
    B.φ t = B.phi t + B.pairWeight a t * B.pair b t := by
  have hp := H.pi.trans (H.iA.trans ht)
  have ha' := sub_pos.mpr (ha.trans hp)
  have hb' := sub_pos.mpr (hb.trans hp)
  have ht' := H.Ap.trans ht
  have hu := sub_pos.mpr ht
  rw [Frame.φ, H.unit_cross (H.above_A ht), e]
  unfold Frame.pairWeight Frame.pair Frame.phi
  field_simp
  ring

end Valid

end
end SPR.N8.Data33
