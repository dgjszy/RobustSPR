import SPR.N9.Middle66.Heights

/-!
# Recover the amplitude through the same three roots on opposite sides
-/
namespace SPR.N9.Middle66
noncomputable section

open Polynomial Bands Ratio Normal Quartet Twin66
open SPR.N8.Fourth (Rate)
open SPR.N8.Tail56 (mean)
variable {L : Frame} {I : Plot L} {P : Bridge I} {K : Remainder P}
open Late66 Twin66.Gaps
variable (T : Marked L) (I : Plot L)

theorem estimate {x : ℝ} (hx : L.y < x) : I.err x/L.U x < I.k*(x-L.x) := by
  have h := L.xy.trans hx
  have h₃ := I.R.ky.trans hx
  have h₂ := I.R.jx.trans h
  have h₁ := I.R.iv.trans (L.vx.trans h)
  have hr : (x-I.R.i)*(x-I.R.j)*(x-I.R.k) < L.U x*(x-L.x) := by
    unfold Frame.U
    gcongr
    · exact I.R.ui
    · exact I.R.vj
    · exact I.R.xk
  have he : I.err x = I.k*((x-I.R.i)*(x-I.R.j)*(x-I.R.k)) := I.R.eq _
  rw [div_lt_iff₀ (L.late (L.vy.trans hx)),he]
  linarith only [mul_lt_mul_of_pos_left hr I.R.pos]

theorem tau_cap :
    I.k*(L.u-L.τ)*(L.v-L.τ) < (I.β-L.τ)*(I.W-L.τ)*(L.y-L.τ) := by
  have h₁ := sub_pos.mpr L.τu
  have h₂ := sub_pos.mpr L.τv
  have h₃ := sub_pos.mpr L.τx
  have hi := sub_pos.mpr (L.τu.trans I.R.ui)
  have hj := sub_pos.mpr (L.τv.trans I.R.vj)
  have hr : (L.u-L.τ)*(L.v-L.τ)*(L.x-L.τ) ≤
      (I.R.i-L.τ)*(I.R.j-L.τ)*(I.R.k-L.τ) := by
    gcongr
    · exact I.R.ui.le
    · exact I.R.vj.le
    · exact I.R.xk.le
  have he : L.H.eval L.τ + I.A L.τ =
      I.k*((L.τ-I.R.i)*(L.τ-I.R.j)*(L.τ-I.R.k)) := I.R.eq _
  unfold Plot.A Plot.a Frame.V at he
  apply lt_of_mul_lt_mul_right _ h₃.le
  linarith only [he,L.ht,mul_le_mul_of_nonneg_left hr I.R.pos.le]

theorem m_cap :
    I.b T.m < (T.m-L.x)*(L.y-L.τ)*(I.W-L.τ)*I.g₀ := by
  have hh := L.yh.trans T.hm
  have ha := (at_m T I).trans (estimate I hh)
  refine ha.trans ?_
  rw [Plot.g₀,← mul_div_assoc,lt_div_iff₀ (mul_pos (sub_pos.mpr L.τv) (sub_pos.mpr I.βu))]
  have hp := sub_pos.mpr (L.xy.trans hh)
  linarith only [mul_lt_mul_of_pos_right (tau_cap I) hp,
    mul_pos (mul_pos (mul_pos I.R.pos (sub_pos.mpr L.τv)) (sub_pos.mpr I.τβ)) hp]

end
end SPR.N9.Middle66
