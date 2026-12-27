import SPR.N9.FifthBox.Domain

/-!
# Certifying the lower contact and the common deficit budget
-/
namespace SPR.N9.FifthBox
noncomputable section

open SPR.N8.Dyadic
namespace Point
variable {p : Point} {b : Cell}

theorem Fits.lower (r : p.Fits b) : Lo b.U (max p.U 0) := by
  have h₁ := r.l.square.mul (Lo.one.sub r.O.square (pow_le_one₀ p.op.le p.ot.le))
  have h₂ := r.O.square.mul ((Hi.one.sub r.o p.ot.le).mul (Hi.one.sub r.l p.lt.le))
  have h₃ := ((r.a.mul r.o).mul r.l).mul ((r.l.add r.o).mul (Lo.one.sub r.O p.ot.le))
  have h₄ := (Lo.one.sub r.L p.lt.le).add (r.o.mul (Lo.one.sub (r.A.mul r.L) p.al.le))
  have h := h₁.add (h₃.mul h₄)
  exact ((h.to (le_max_left _ _)).sub h₂
    (le_max_right _ _)).to (by unfold U; simp only [max_def]; split_ifs <;> linarith)

private theorem capped {x y : ℝ} {i j : Nat} (h : Hi i x) (k : Lo j y) (hy : 0 < y) :
    Hi (cap i j) (min 1 (x/y)) := by
  have hp := le_min zero_le_one (div_nonneg h.nn hy.le)
  unfold cap
  split
  · exact Hi.one.to hp (min_le_left _ _)
  rename_i hh
  exact (h.div k (Nat.pos_of_ne_zero fun e => hh (beq_iff_eq.mpr e))).to hp
    (min_le_right _ _)

theorem Fits.fee (r : p.Fits b) (w : p.Valid) : Hi b.F (p.l*p.h) := by
  have hh := hi_scale 4 (r.O.mul r.L.square)
  norm_num at hh
  have hc := capped (Hi.one.sub r.a p.small.le) (Lo.one.sub r.O p.ot.le) (sub_pos.mpr p.ot)
  apply (hh.mul hc).to (mul_nonneg p.lp.le p.hp)
  have := p.op
  rw [mul_min_of_nonneg _ _ (by positivity),mul_one]
  exact le_min w.first w.second

end Point

end
end SPR.N9.FifthBox
