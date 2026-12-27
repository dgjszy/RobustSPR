import SPR.N9.SplitGain.First
import SPR.N9.SplitGain.Third

/-!
# Gain ceiling from the first actual mark, including a possible true coincidence
-/

namespace SPR.N9.SplitGain

noncomputable section

open Polynomial Bands Ratio Normal

namespace Frame

variable (L : Frame)


theorem ax : -L.X.eval L.a = (L.a - L.r) * (L.s - L.a) * (L.h - L.a) * (L.l - L.a) := by
  rw [L.weakX,← neg_sub L.s]
  simp only [neg_mul,mul_neg,neg_neg]

theorem ca : L.C.eval L.a = (L.c - L.a) * (L.d - L.a) * (L.j - L.a) * (L.z - L.a) := by
  rw [L.weakC,← neg_sub L.c,← neg_sub L.z]
  simp only [neg_mul,mul_neg,neg_neg]

theorem ah : L.a < L.h := L.ak.trans L.kh
theorem al : L.a < L.l := L.ah.trans (L.hj.trans L.jl)
theorem aj : L.a < L.j := L.ah.trans L.hj
theorem az : L.a < L.z := L.al.trans L.lz

theorem first_bound :
    L.a * L.C.eval L.a * (L.θ * (L.N - L.a) * (L.W₄ - L.a)) <
      -L.X.eval L.a * (L.κ * (L.k - L.a) * (L.n - L.a)) := by
  have he := L.first.zero true false (by decide) (by decide)
  rw [L.sheet] at he
  have hx : 0 < -L.X.eval L.a := by
    rw [L.ax]
    exact mul_pos (mul_pos (mul_pos (sub_pos.mpr L.ra) (sub_pos.mpr L.as))
      (sub_pos.mpr L.ah)) (sub_pos.mpr L.al)
  have hc : 0 < L.C.eval L.a := by
    rw [L.ca]
    exact mul_pos (mul_pos (mul_pos (sub_pos.mpr L.ac) (sub_pos.mpr L.ad))
      (sub_pos.mpr L.aj)) (sub_pos.mpr L.az)
  have h₁ := mul_lt_mul_of_pos_left L.first_odd (mul_pos L.ap hc)
  have h₂ := mul_lt_mul_of_pos_left L.first_even hx
  have h₃ := mul_pos (mul_pos L.κp (sub_pos.mpr L.ak)) (sub_pos.mpr L.an)
  have h₄ := mul_lt_mul (sub_lt_sub_right L.ρη L.a) (sub_lt_sub_right L.iA L.a).le
    (sub_pos.mpr (L.au.trans L.ui)) (sub_pos.mpr L.aη).le
  apply lt_of_mul_lt_mul_right _ (mul_pos (sub_pos.mpr L.aη) (sub_pos.mpr L.aA)).le
  change L.X.eval L.a * L.F₁.eval L.a + L.a * L.C.eval L.a * L.H.eval L.a = 0 at he
  linarith only [he,h₁,h₂,mul_lt_mul_of_pos_left h₄ (mul_pos hx h₃)]

theorem ceiling :
    L.Y < (L.a - L.r) / L.a * ((L.s - L.a) / (L.c - L.a)) * L.J L.a := by
  have h₁ := L.first_bound
  rw [L.ca,L.ax] at h₁
  refine lt_trans (show L.Y < L.θ / L.κ / L.R L.a from
    div_lt_div_of_pos_left (div_pos L.θp L.κp) (L.R_pos L.ah)
      (L.R_mono (L.au.trans L.uv) L.vh)) ?_
  have ha := L.ap
  have hc := sub_pos.mpr L.ac
  have hd := sub_pos.mpr L.ad
  have hj := sub_pos.mpr L.aj
  have hz := sub_pos.mpr L.az
  have hN := sub_pos.mpr L.aN
  have hn := sub_pos.mpr L.an
  have hw := sub_pos.mpr L.aW₄
  have hl := sub_pos.mpr L.al
  have hk := L.κp
  rw [R,J]
  field_simp
  convert h₁ using 1 <;> ac_rfl

end Frame

end
end SPR.N9.SplitGain

