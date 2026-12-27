import SPR.N9.Ratio115.Shift

/-!
# A lower bound in the actual head ratio, with no assumption on its size
-/
namespace SPR.N9.Twelve.Frame.Fifth
noncomputable section

open SPR.N8 Ratio115
variable {D : Frame} (F : D.Fifth)

def clip := Real.sqrt 3 / 2 * F.amp * ((D.h-F.v)/(D.h-D.τ))
def liftHead := (F.v-D.α)/(F.v-F.ε)

theorem head_factor : F.head = F.amp*F.liftHead := by
  unfold head amp liftHead
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem clip_pos : 0 < F.clip := mul_pos
  (mul_pos (by positivity) F.amp_pos) (div_pos (sub_pos.mpr F.vh) (sub_pos.mpr D.τh))

theorem gain_low (b : F.Budget) :
    Real.sqrt 3 / 2 * (D.i-D.τ)*((D.τ-D.α)/D.τ) <
    F.liftHead*(F.u+F.lost-D.τ) := by
  have hi := sub_pos.mpr D.τi
  have he := sub_pos.mpr (F.e0.trans F.vp)
  have hv := F.vp
  have hl : 0 < F.liftHead := div_pos (sub_pos.mpr F.av) he
  apply (mul_lt_mul_of_pos_left F.start_step
    (mul_pos (show (0:ℝ) < Real.sqrt 3/2 by positivity) hi)).trans
  have hh := mul_lt_mul_of_pos_left (F.clipped b) hl
  refine lt_of_eq_of_lt ?_ hh
  unfold liftHead
  field_simp

theorem plain_low (b : F.Budget) :
    F.clip * (((D.τ-D.α)/D.τ)*(D.i-D.τ)*(D.h-D.τ)) < F.plain := by
  have hg := mul_lt_mul_of_pos_left (F.gain_low b) (mul_pos F.amp_pos (sub_pos.mpr F.vh))
  have ha := sub_pos.mpr D.τh
  refine lt_of_eq_of_lt ?_ (hg.trans ?_)
  · unfold clip
    field_simp
  have hh : 1 < (F.v-D.i)/(F.v-F.u) := (one_lt_div (sub_pos.mpr F.uv)).mpr
    (sub_lt_sub_left F.iu _)
  have hu : 0 < F.u+F.lost-D.τ := by
    linarith only [D.τi,F.iu,b.gain]
  have hl : 0 < F.liftHead := div_pos (sub_pos.mpr F.av) (sub_pos.mpr (F.e0.trans F.vp))
  rw [plain,F.head_factor]
  convert mul_lt_mul_of_pos_left hh
    (mul_pos (mul_pos F.amp_pos (sub_pos.mpr F.vh)) (mul_pos hl hu)) using 1 <;> ring

end
end SPR.N9.Twelve.Frame.Fifth
