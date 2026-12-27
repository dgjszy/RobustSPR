import SPR.N8.Corridor566.Slopes

/-!
# The ordinary odd width limits the speed at the switch
-/

namespace SPR.N8.Corridor566

noncomputable section

namespace Scene.Valid

variable {D : Scene} (V : D.Valid)

include V

open Fourth Filter Topology

theorem switch_slope :
    1/(1-D.c) < 2/(1-D.a) + 2/(1-D.b) + 1 + 1/(D.d-1) - 1/(D.m-1) := by
  obtain ⟨e, he, _, hel⟩ := V.L_slope zero_lt_one D.wp
  have hp := D.P_slope D.bw (D.wn.trans D.nm) he
  have ht := D.T_slope
  have hd : 0 < D.gap 1 := by
    have h₁ := at_one D
    have h₂ : D.h₀ 1 < 0 := mul_neg_of_pos_of_neg D.gp
      (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr D.ηw)
        (sub_pos.mpr D.wk)) (sub_pos.mpr D.wn))
    exact sub_pos.mpr (h₂.trans h₁)
  obtain ⟨r, hr, hrp, _⟩ := V.odd.slope zero_le_one
  have hg : Rate 1 D.gap (r/D.gap 1) := by
    unfold Rate
    rwa [mul_div_cancel₀ _ hd.ne']
  have hm : IsLocalMin D.K 1 := by
    filter_upwards [lt_mem_nhds zero_lt_one] with t h
    rw [V.switch]
    exact V.top _ h.le
  have hh := hp.equal (ht.mul hg) hm V.switch (D.start_price.trans V.paid)
  have hw := D.wn.trans D.nm
  have hy := one_div_lt_one_div_of_lt (sub_pos.mpr hw) (sub_lt_sub_right D.mj 1)
  have hz : 1/(D.τ+1) < 1 := (div_lt_one (add_pos D.τp zero_lt_one)).mpr
    (lt_add_of_pos_left _ D.τp)
  rw [show 1/(1-D.m) = -(1/(D.m-1)) by rw [← div_neg, neg_sub],
    show 1/(1-D.j) = -(1/(D.j-1)) by rw [← div_neg, neg_sub],
    show 1/(1-D.d) = -(1/(D.d-1)) by rw [← div_neg, neg_sub]] at hh
  rw [show 2/(D.τ+1) = 2*(1/(D.τ+1)) by ring] at hel
  rw [show 2/(1-D.a) = 2*(1/(1-D.a)) by ring, show 2/(1-D.b) = 2*(1/(1-D.b)) by ring]
  linarith only [hh, hel, hz, hy, div_nonneg hrp hd.le]

end Scene.Valid

end
end SPR.N8.Corridor566
