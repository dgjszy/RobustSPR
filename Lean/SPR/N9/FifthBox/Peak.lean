import SPR.N9.FifthBox.Base

/-!
# Upper bounds for the two alternative estimates of the same slope
-/
namespace SPR.N9.FifthBox
noncomputable section

open SPR.N8.Dyadic
namespace Point
variable {p : Point} {b : Cell}

theorem Fits.peak (r : p.Fits b) : p.J ≤ val b.J := by
  have v₀ : (1-p.a)*(p.gain-p.cost) ≤ (1-p.a)*(val b.gain-val b.cost) :=
    mul_le_mul_of_nonneg_left (sub_le_sub r.gain.le r.cost.le) (sub_nonneg.mpr p.small.le)
  let v := if b.cost ≤ b.gain then unit-b.a else unit-b.A
  have v₁ : (1-p.a)*(val b.gain-val b.cost) ≤ val v*(val b.gain-val b.cost) := by
    unfold v
    split
    · rename_i h
      exact mul_le_mul_of_nonneg_right (Hi.one.sub r.a p.small.le).le (sub_nonneg.mpr (vle.mpr h))
    rename_i h
    exact mul_le_mul_of_nonpos_right (Lo.one.sub r.A p.small.le).le
      (sub_nonpos.mpr (vle.mpr (le_of_not_ge h)))
  apply le_trans _ (vsub_ge (b.base + high v b.gain) (b.debt + down v b.cost))
  rw [vadd,vadd]
  unfold J
  linarith only [r.base_le,v₀,v₁,ceil_prod v b.gain,floor_prod v b.cost]

theorem Tpos (b : Cell) : 0 < b.T :=
  lt_of_lt_of_le (by decide : 0 < unit / 5) (le_max_left _ _)

theorem Fits.least (r : p.Fits b) : Lo b.T (1-p.M) := by
  have he : p.l*p.o < 1/4 := by
    have h := mul_lt_mul_of_pos_right p.room (add_pos p.lp p.op)
    linarith only [sq_nonneg (p.l-p.o),h,p.room]
  have hl : Lo (unit/5) (1-p.M) := by
    have hv : val (unit/5) ≤ 1/5 := by norm_num [val,unit]
    unfold Lo M
    linarith only [he,hv]
  have hu := (hi_scale 16 (r.L.mul r.O)).div (lo_scale 5 Lo.one)
    (by decide : 0 < 5 * unit)
  norm_num at hu
  exact hl.best (Lo.one.sub hu (by unfold M; linarith only [he]))

theorem Fits.second (r : p.Fits b) :
    p.base-p.o+val b.T ≤ val b.J₂ := by
  refine le_trans ?_ (vsub_ge (b.base+b.T) (b.debt+b.o))
  rw [vadd,vadd]
  linarith only [r.base_le,r.o.le]

theorem Fits.thin (r : p.Fits b) : Hi b.S (p.s*p.o/val b.T) :=
  (r.room.mul r.O).div (Lo.self _) (Tpos b)

end Point

end
end SPR.N9.FifthBox
