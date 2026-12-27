import SPR.N9.FifthBox.Lower

/-!
# Signed estimates for the constant and linear terms
-/
namespace SPR.N9.FifthBox
noncomputable section

open SPR.N8.Dyadic
namespace Point
variable {p : Point} {b : Cell}

theorem Fits.radical (r : p.Fits b) :
    Hi b.rad (Real.sqrt (p.o^2+p.o^2+p.l^2*(1+p.o^2+p.o^2))) :=
  ((r.O.square.add r.O.square).add
    (r.L.square.mul ((Hi.one.add r.O.square).add r.O.square))).sqrt

theorem Fits.base_le (r : p.Fits b) : p.base ≤ val b.base - val b.debt := by
  have ht := (r.L.add r.L).le
  have hp := p.op
  have h := mul_le_mul_of_nonneg_right ht (add_nonneg zero_le_one hp.le)
  rw [Cell.base,Cell.debt,vadd,vadd,vadd,vadd,vone]
  rw [vadd] at h
  unfold base
  rcases le_total unit (b.L+b.L) with he|he
  · have ht' := ceil_prod b.O (b.L+b.L-unit)
    rw [vsub he,vadd,vone] at ht'
    rw [Nat.sub_eq_zero_of_le he]
    have hd : val (down b.o 0) = 0 := by simp [down]
    rw [hd]
    have hl := mul_le_mul_of_nonneg_left r.O.le (sub_nonneg.mpr (vle.mpr he))
    rw [vadd,vone] at hl
    linarith only [r.radical.le,ht',h,hl]
  have ht' := floor_prod b.o (unit-(b.L+b.L))
  rw [vsub he,vadd,vone] at ht'
  have hl := mul_le_mul_of_nonneg_left r.o.le (sub_nonneg.mpr (vle.mpr he))
  rw [vadd,vone] at hl
  linarith only [r.radical.le,ht',h,hl,nn (high b.O (b.L+b.L-unit))]

theorem Fits.gain (r : p.Fits b) : Hi b.gain p.gain := by
  have hj : Hi (unit / 4) (p.o*(1-p.o)) := by
    refine ⟨mul_nonneg p.op.le (sub_nonneg.mpr p.ot.le),?_⟩
    have he : val (unit / 4) = 1/4 := by norm_num [val,unit]
    rw [he]
    linarith only [sq_nonneg (1-2*p.o)]
  exact ((Hi.one.add Hi.one).add (r.A.mul r.O)).mul
    (hj.best (r.O.mul (Hi.one.sub r.o p.ot.le)))

theorem Fits.cost (r : p.Fits b) : Lo b.cost p.cost :=
  (r.l.mul ((Lo.one.sub r.O p.ot.le).mul (Lo.one.add (r.a.mul r.o))).square).div
    (Hi.one.sub ((r.a.mul r.o).mul r.l) p.aol.le) (sub_pos.mpr p.aol)

end Point

end
end SPR.N9.FifthBox
