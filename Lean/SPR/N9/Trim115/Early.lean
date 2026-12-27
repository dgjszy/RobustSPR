import SPR.N9.Trim115.Late

/-!
# An affine test with no late root after the third true odd root
-/
namespace SPR.N9.Twelve.Frame.Fifth
noncomputable section

open SPR.N8
variable {D : Frame} (F : D.Fifth)

def fifthCost :=
  F.head*((F.v-D.i)/(F.v-F.u))*(F.u+F.lost-D.τ)

def sixthCost :=
  (F.v-D.τ)*F.base*((D.β-D.i)/(D.β-F.v))

def ask (t : ℝ) := F.fifthCost*(t-F.v) + F.sixthCost*(t-D.β)

theorem fifth_positive (b : F.Budget) : 0 < F.fifthCost := by
  have hu : D.τ < F.u+F.lost := by linarith only [D.τi,F.iu,b.gain]
  have hh : 0 < F.liftHead := div_pos (sub_pos.mpr F.av) (sub_pos.mpr (F.e0.trans F.vp))
  rw [fifthCost,F.head_factor]
  exact mul_pos (mul_pos (mul_pos F.amp_pos hh)
    (div_pos (sub_pos.mpr (F.iu.trans F.uv)) (sub_pos.mpr F.uv))) (sub_pos.mpr hu)

theorem sixth_positive : 0 < F.sixthCost := mul_pos
  (mul_pos (sub_pos.mpr F.tv) F.base_pos)
  (div_pos (sub_pos.mpr (F.iu.trans (F.uv.trans F.vb))) (sub_pos.mpr F.vb))

theorem sixth_reduce : F.sixthCost*(D.h-D.β) < F.reduced := by
  have ht := sub_pos.mpr D.τk
  have hb := sub_pos.mpr D.τβ
  have hu := mul_lt_mul_of_pos_right F.floor_late (div_pos hb ht)
  rw [mul_assoc,div_mul_div_cancel₀ hb.ne'] at hu
  rw [div_self ht.ne',mul_one] at hu
  have he := mul_lt_mul_of_pos_left hu (mul_pos (mul_pos (sub_pos.mpr F.tv)
    F.base_pos) (sub_pos.mpr D.βh))
  unfold sixthCost reduced
  convert he using 1 <;> ring

theorem at_h (h : D.Live) (b : F.Budget) :
    F.ask D.h < D.initial*(D.h-D.τ) := by
  apply lt_trans _ (F.main h b)
  unfold ask
  rw [show F.fifthCost*(D.h-F.v)=F.plain by unfold plain fifthCost; ring]
  exact add_lt_add_right F.sixth_reduce _

theorem at_lower (h : D.Live) (b : F.Budget) {t : ℝ} (ht : D.τ < t) (hh : t < D.h) :
    F.ask t < D.initial*(t-D.τ) := by
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr D.τh).le
  have he := mul_lt_mul_of_pos_right (F.at_h h b) (sub_pos.mpr ht)
  have h₁ := mul_pos (F.fifth_positive b) (mul_pos (sub_pos.mpr F.tv) (sub_pos.mpr hh))
  have h₂ := mul_pos F.sixth_positive (mul_pos (sub_pos.mpr D.τβ) (sub_pos.mpr hh))
  unfold ask at he ⊢
  linarith only [he,h₁,h₂]

end
end SPR.N9.Twelve.Frame.Fifth
