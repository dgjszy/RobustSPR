import SPR.N8.Early445.Alpha

/-!
# Three upper bounds for the first weak odd displacement
-/

namespace SPR.N8.Early445

noncomputable section

open Scale44 Shared44 Projection445 Chord445

variable {G : Geometry} (E : Early G)

def W (G : Geometry) := G.w+(G.b-G.w)*G.μ

include E

theorem Wp : 0 < W G := add_pos G.wp (mul_pos (sub_pos.mpr G.wb) E.μp)

theorem fine : G.U ≤ G.a*W G/(G.a-G.w+G.z*W G) := by
  have h₁ := sub_pos.mpr G.c1
  have h₂ := add_pos (sub_pos.mpr G.wa) (mul_pos G.zp (Wp E))
  rw [Geometry.U,div_le_div_iff₀ h₁ h₂]
  unfold W
  linear_combination E.chord_bound + (G.c*(G.w+(G.b-G.w)*G.μ))*G.az

theorem simple :
    G.F ≤ G.μ + G.w/G.b*(1-G.μ*(1-G.b))/(1-G.w) := by
  have hh : G.U ≤ W G/(1-G.w) := by
    apply le_trans (fine E)
    have hd := add_pos (sub_pos.mpr G.wa) (mul_pos G.zp (Wp E))
    rw [div_le_div_iff₀ hd (sub_pos.mpr G.w1)]
    have hw : G.w ≤ W G := le_add_of_nonneg_right (mul_pos (sub_pos.mpr G.wb) E.μp).le
    have := mul_pos G.zp (Wp E)
    linear_combination G.z*W G * hw - G.w*W G * G.az
  have hw := sub_pos.mpr G.w1
  have hb := G.bp
  unfold Geometry.F
  field_simp at hh ⊢
  unfold W at hh
  linarith only [hh]

theorem slope : G.F ≤ G.μ * (1 + alpha G / (G.i/G.b)) := by
  have hc := sub_pos.mpr (G.cb.trans G.ba)
  have hw := sub_pos.mpr G.wa
  have hb := G.bp
  have hi := G.ip
  have h₀ : G.U ≤ G.a*G.c/(G.a-G.c) := by
    rw [Geometry.U,div_le_div_iff₀ (sub_pos.mpr G.c1) hc]
    linarith only [mul_nonneg (sq_nonneg G.c) (sub_nonneg.mpr G.a1.le)]
  have h₁ : G.a*G.c/(G.a-G.c) < G.b*G.μ+G.b*G.rate G.b*(G.w/(G.a-G.w)) := by
    rw [G.mu_eq]
    field_simp
    linarith only [mul_lt_mul_of_pos_right E.chord_bound G.ap]
  have h₂ : G.rate G.b*(G.w/(G.a-G.w)) ≤ G.μ*(alpha G/(G.i/G.b)) := by
    field_simp
    linarith only [linear E, mul_le_mul_of_nonneg_left G.rate_mono (mul_pos G.wp G.ip).le]
  rw [Geometry.F,div_le_iff₀ hb]
  linarith only [h₀,h₁,mul_le_mul_of_nonneg_left h₂ hb.le]

theorem half : G.w ≤ G.a/2 := by
  have he : G.μ*G.alpha < 1 :=
    (mul_lt_of_lt_one_right E.μp G.alpha1).trans G.mu1
  have hh := lt_mul_of_one_lt_right G.wp G.rate_gt
  have hw : G.w < G.a-G.w := by
    apply lt_of_mul_lt_mul_right _ G.ip.le
    exact (mul_lt_mul_of_pos_right hh G.ip).trans (E.linear.trans
      ((mul_lt_mul_of_pos_right (mul_lt_of_lt_one_left (sub_pos.mpr G.wa) he) G.bp).trans
        (mul_lt_mul_of_pos_left G.bi (sub_pos.mpr G.wa))))
  linarith only [hw]

end
end SPR.N8.Early445
