import SPR.N9.FifthCut.Lower

/-!
# The two opposite costs have one interior position in common
-/
namespace SPR.N9.Twelve.Frame.Fifth
noncomputable section

open SPR.N8 Recover115
variable {D : Frame} (F : D.Fifth)

def paid := F.strong*(F.u+F.lost-D.τ)
def endCost (t : ℝ) := F.mild*(D.β-D.i)*(t-D.β)

theorem paid_pos (b : F.Budget) (hs : D.s < F.u) : 0 < F.paid :=
  mul_pos (F.strong_pos hs) (sub_pos.mpr (by linarith only [D.τi,F.iu,b.gain]))

theorem end_pos (hs : D.s < F.u) {t : ℝ} (ht : D.β < t) : 0 < F.endCost t :=
  mul_pos (mul_pos (F.mild_pos hs) (sub_pos.mpr (F.iu.trans (F.uv.trans F.vb))))
    (sub_pos.mpr ht)

theorem ask_lower (b : F.Budget) (hs : D.s < F.u) (hx : F.ξ < D.s)
    {t : ℝ} (ht : D.β < t) :
    F.paid*((F.v-D.i)/(F.v-F.u))*(t-F.v) +
      F.endCost t*((F.v-D.τ)/(D.β-F.v)) < F.ask t := by
  apply add_lt_add
  · apply mul_lt_mul_of_pos_right _ (sub_pos.mpr (F.vb.trans ht))
    rw [paid,mul_right_comm,fifthCost]
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (F.strong_lt hs hx)
      (div_pos (sub_pos.mpr (F.iu.trans F.uv)) (sub_pos.mpr F.uv)))
      (sub_pos.mpr (by linarith only [D.τi,F.iu,b.gain]))
  have hp := mul_pos (mul_pos (sub_pos.mpr F.tv)
    (div_pos (sub_pos.mpr (F.iu.trans (F.uv.trans F.vb))) (sub_pos.mpr F.vb)))
    (sub_pos.mpr ht)
  unfold endCost sixthCost
  convert mul_lt_mul_of_pos_right (F.mild_lt hs) hp using 1 <;> ring

def residue (t : ℝ) := F.paid*(F.u-D.i)*(t-F.u)
def piece (t : ℝ) := F.endCost t*(D.β-D.τ)
def constantPart (t : ℝ) := F.paid*(t-D.β-(F.u-D.i))-F.endCost t

theorem expand (t : ℝ) :
    F.paid*((F.v-D.i)/(F.v-F.u))*(t-F.v) +
      F.endCost t*((F.v-D.τ)/(D.β-F.v)) =
    F.constantPart t + (F.residue t/(F.v-F.u)+F.piece t/(D.β-F.v)+F.paid*(D.β-F.v)) := by
  have hi := sub_pos.mpr F.uv
  have hu := sub_pos.mpr F.vb
  unfold constantPart residue piece
  field_simp
  ring

end
end SPR.N9.Twelve.Frame.Fifth
