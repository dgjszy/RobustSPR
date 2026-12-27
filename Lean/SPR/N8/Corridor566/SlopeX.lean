import SPR.N8.Corridor566.Slopes

/-!
# Keeping the constant term in the middle slope inequality
-/

namespace SPR.N8.Corridor566

noncomputable section

namespace Scene.Valid

variable {D : Scene} (V : D.Valid)

include V

open Fourth Filter Topology

theorem middle_slope :
    1/(D.h-D.x)+1/(D.l-D.x) <
    2/(D.m-D.x)+2/(D.p-D.x)+1/(D.x-D.s)+1/(D.x-D.r) +
      3*(1-D.E 0/D.E D.x)/D.x-2/(D.x-D.a)-2/(D.x-D.b) := by
  obtain ⟨e, he, hl, _⟩ := V.L_slope D.xp D.xp'
  have hp := D.P_slope (D.bw.trans D.wx) D.xm he
  have ht := D.X_slope
  have hd := (V.sheet D.ix.le le_rfl).1
  obtain ⟨r, hr, _, hrp⟩ := V.even.slope D.xp.le
  have hg : Rate D.x D.E (r/D.E D.x) := by
    unfold Rate
    rwa [mul_div_cancel₀ _ hd.ne']
  have hm : IsLocalMin (fun t => D.P t - D.X t * D.E t) D.x := by
    filter_upwards [lt_mem_nhds D.xp] with t h
    rw [← V.diff, ← V.diff, V.middle]
    exact V.lower _ h.le
  have h₁ := ht.mul hg
  unfold Rate at hp h₁
  have hh := hm.hasDerivAt_eq_zero (hp.sub h₁)
  have hs := V.middle
  rw [V.diff, sub_eq_zero] at hs
  have hw : 0 < D.P D.x := by
    have h₁ := sub_pos.mpr (D.aw.trans D.wx)
    have h₂ := sub_pos.mpr (D.bw.trans D.wx)
    exact mul_pos (sq_pos_of_ne_zero (mul_ne_zero (mul_pos h₁ h₂).ne'
      (sub_neg.mpr D.xm).ne)) (V.radius _ D.xp.le D.xp')
  dsimp only at hh
  rw [← hs, ← mul_sub] at hh
  have h := (mul_eq_zero.mp hh).resolve_left hw.ne'
  have hc : r/D.E D.x ≤ 3*(1-D.E 0/D.E D.x)/D.x := by
    have hx := D.xp
    field_simp
    linarith only [hrp]
  rw [show 1/(D.x-D.h) = -(1/(D.h-D.x)) by rw [← div_neg, neg_sub],
    show 1/(D.x-D.l) = -(1/(D.l-D.x)) by rw [← div_neg, neg_sub],
    show 1/(D.x-D.m) = -(1/(D.m-D.x)) by rw [← div_neg, neg_sub]] at h
  rw [show 2/(D.m-D.x) = 2*(1/(D.m-D.x)) by ring,
    show 2/(D.x-D.a) = 2*(1/(D.x-D.a)) by ring,
    show 2/(D.x-D.b) = 2*(1/(D.x-D.b)) by ring]
  linarith only [hl, hc, h]

end Scene.Valid

end
end SPR.N8.Corridor566
