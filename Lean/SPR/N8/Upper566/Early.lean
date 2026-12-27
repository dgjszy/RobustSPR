import SPR.N8.Upper566.Shape

/-!
# The first-root price on the physical 011234566 chart
-/

namespace SPR.N8.Upper566

noncomputable section

open Polynomial General General.RadiusBound View

namespace Reading.Valid

variable {R : Reading} (V : R.Valid)

include V

/-- Both strict prices hold for the same two contacts and the same width. -/
theorem prices :
    2*(R.r-R.τ) < R.a-R.τ ∧
    (R.a-R.τ)*(R.b-R.τ) < 2*((R.a-R.r)*(R.b-R.r)) ∧
    (R.a-R.τ)*(R.b-R.τ) < 2*((R.a-R.s)*(R.b-R.s)) := by
  obtain ⟨W, hc, hn, hl, hw⟩ := V.cut
  have ha := R.ar.trans (R.re.trans (R.eb.trans R.bf))
  have hg := R.ab.trans R.bg
  have hd := (R.az.trans R.zj).trans_le R.jd
  have hb := (R.bx.trans (R.xz.trans R.zj)).trans_le R.jd
  have h₁ : 0 < R.hi R.a := mul_pos (mul_pos (mul_pos (sub_pos.mpr R.ar) (sub_pos.mpr ha))
    (sub_pos.mpr hg)) (sub_pos.mpr hd)
  have h₂ : R.hi R.b < 0 := mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr (R.re.trans R.eb))
      (sub_pos.mpr R.bf)) (sub_pos.mpr R.bg)) (sub_pos.mpr hb)
  have h₃ : R.hi R.z < 0 := mul_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg
      (sub_neg.mpr (R.re.trans (R.eb.trans (R.bx.trans R.xz))))
      (sub_neg.mpr (R.fi.trans (R.ix.trans R.xz)))) (sub_neg.mpr (R.gn.trans R.nz)))
    (sub_pos.mpr (R.zj.trans_le R.jd))
  let D : Bridge115.Data :=
    ⟨R.τ, R.a, R.b, R.x, R.z, R.tp.le, R.head.trans R.ra, R.ab, R.bx, R.xz,
      R.L.val, R.X, R.width, R.hi, W, pair R.L, quartic _ _ _ _,
      0, le_rfl, zero_lt_one, cubicWidth R,
      quartic _ _ _ _, fun _ ht => R.L.nn ht.le,
      fun t ht => mul_pos R.ep (R.ew.pos _ (R.tp.trans_le ht)), hc, hn, hl,
      V.startSign, h₁, h₂, V.fourthSign, h₃, hw⟩
  have hr : D.X R.r = 0 := by change R.X _ = 0; simp [Frame.X, Lower44.quartic]
  have hs : D.X R.s = 0 := by change R.X _ = 0; simp [Frame.X, Lower44.quartic]
  have he (t : ℝ) (ht : R.τ < t) : D.E D.τ ≤ D.E t :=
    mul_le_mul_of_nonneg_left (R.ew.mono R.tp.le ht.le) R.ep.le
  have hts := R.head.trans (R.ra.trans (R.ab.trans R.bs))
  exact ⟨D.half R.head R.ra hr (he _ R.head),
    D.distances R.head (R.ra.trans (R.ab.trans R.bx)) hr (he _ R.head),
    D.distances hts (R.sd.trans R.dx) hs (he _ hts)⟩

end Reading.Valid

end
end SPR.N8.Upper566
