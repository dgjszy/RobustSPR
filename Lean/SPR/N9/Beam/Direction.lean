import SPR.N9.Beam.PivotCost

/-!
# The 11334455 reading never has positive gain at the central pair
-/

namespace SPR.N9.Beam

noncomputable section


open Normal SplitGain

/-- No value of the positive parameter survives the common two-point cost. -/
theorem View.impossible (P : View) : False := by
  have h₀ := mul_pos (pow_pos P.tp 2) P.qp
  have he : P.Z = 1 - P.t ^ 2 := by linarith only [P.t₂]
  rcases le_or_gt P.lam (7 / 10) with h|h
  · have hs : P.lam ^ 2 ≤ 1 / 2 := by
      linarith only [pow_le_pow_left₀ P.lp.le h 2]
    exact Cap.shortfall P.Zp he P.t1 P.early_cost P.tp P.demand P.one_uplift.le
      P.min_R.le P.Rp P.lp hs h₀.le (Cap.first P.tp)
  rcases le_or_gt P.lam (97 / 100) with h'|h'
  · exact Cap.shortfall P.Zp he P.t1 P.early_cost P.tp P.demand P.one_uplift.le
      (P.mid_R h.le).le P.Rp P.lp (pow_le_pow_left₀ P.lp.le h' 2) h₀.le (Cap.middle P.tp).le
  exact Cap.longfall P.Zp he P.early_cost' P.tp P.demand (P.costly h'.le) P.lp P.lamt P.qp

/-- Normalize the physical coordinates together, retaining the same two upper even pairs. -/
theorem one_side {D : Data} (h : D.Valid) (a : Pin D 1 false) (b : Pin D 1 true)
    (u : Pin D 3 false) (v : Pin D 3 true) (f : Pin D 4 false) (g : Pin D 4 true)
    (p : Pin D 5 false) (q : Pin D 5 true) : gain D f.t g.t ≤ 0 := by
  by_contra! hg
  have hu := (a.right 2 (by decide) (by decide)).trans (u.left 2 (by decide) (by decide))
  obtain ⟨M,he,hm,_⟩ := Units.Change.choose h (sub_pos.mpr hu)
  refine View.impossible
    ⟨⟨M.move D,M.valid _ h,hm,M.pin a,M.pin u,M.pin v,M.pin f,M.pin g,?_,?_⟩,
      M.pin b,M.pin p,M.pin q⟩
  · change u.t / M.h = a.t / M.h + 1
    have hh := M.hp
    field_simp
    linarith only [he]
  · rwa [same]

/-- The opposite reading is an actual `12` diagram, covered by Narrow.one_side. -/
theorem impossible {D : Data} (h : D.Valid) (a : Pin D 1 false) (b : Pin D 1 true)
    (u : Pin D 3 false) (v : Pin D 3 true) (f : Pin D 4 false) (g : Pin D 4 true)
    (p : Pin D 5 false) (q : Pin D 5 true) (w : Pin D 6 false) (z : Pin D 7 true) :
    False := by
  apply (allocate h f g).not_ge
  exact add_nonpos (one_side h a b u v f g p q) (Narrow.one_side h.flip
    (Pin.reverse h (by decide) (by decide) z)
    (Pin.reverse h (by decide) (by decide) w)
    (Pin.reverse h (by decide) (by decide) q)
    (Pin.reverse h (by decide) (by decide) p)
    (Pin.reverse h (by decide) (by decide) g)
    (Pin.reverse h (by decide) (by decide) f))

end
end SPR.N9.Beam

