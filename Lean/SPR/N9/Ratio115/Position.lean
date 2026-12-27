import SPR.N9.Ratio115.Cross

/-!
# A single reciprocal coordinate for the two opposing ninth and fifth costs
-/
namespace SPR.N9.Twelve.Frame.Fifth
noncomputable section

open SPR.N8 Budget115 Ratio115
variable {D : Frame} (F : D.Fifth)

def height := (D.β-F.v)/(D.β-D.τ)
def separation := (F.v-D.i)/(D.i-D.τ)
def size := Real.sqrt 3 / 2 * F.amp
def lastRate (q : ℝ) := D.latePenalty*((q-D.β)/(q-D.τ))

theorem height_pos : 0 < F.height := div_pos (sub_pos.mpr F.vb) (sub_pos.mpr D.τβ)
theorem sep_pos : 0 < F.separation :=
  div_pos (sub_pos.mpr (F.iu.trans F.uv)) (sub_pos.mpr D.τi)
theorem size_pos : 0 < F.size := mul_pos (by positivity) F.amp_pos

theorem rate_pos {q : ℝ} (hq : D.β < q) : 0 < lastRate (D := D) q :=
  mul_pos D.penalty_pos (div_pos (sub_pos.mpr hq) (sub_pos.mpr (D.τβ.trans hq)))

theorem first_lower : F.size*F.height < F.clip := by
  apply mul_lt_mul_of_pos_left _ F.size_pos
  rw [height,div_lt_div_iff₀ (sub_pos.mpr D.τβ) (sub_pos.mpr D.τh)]
  linarith only [mul_pos (sub_pos.mpr F.tv) (sub_pos.mpr D.βh)]

theorem mix :
    1 + F.separation/F.height = (F.v-D.τ)/(D.i-D.τ)*((D.β-D.i)/(D.β-F.v)) := by
  have hv := sub_pos.mpr F.vb
  have hb := sub_pos.mpr D.τβ
  have hi := sub_pos.mpr D.τi
  unfold separation height
  field_simp
  ring

theorem last_lower {q : ℝ} (hq : D.β < q) :
    lastRate (D := D) q*(1+F.separation/F.height) < D.latePenalty*F.carry q := by
  have hb := sub_pos.mpr D.τβ
  have hk := sub_pos.mpr D.τk
  have hu := mul_pos (mul_pos (div_pos (sub_pos.mpr F.tv) (sub_pos.mpr D.τi))
    (div_pos hb hk)) (div_pos (sub_pos.mpr hq) (sub_pos.mpr (D.τβ.trans hq)))
  rw [F.mix,carry,lastRate]
  refine lt_of_eq_of_lt ?_ (mul_lt_mul_of_pos_left
    (mul_lt_mul_of_pos_left F.floor_late hu) D.penalty_pos)
  field_simp

end
end SPR.N9.Twelve.Frame.Fifth
