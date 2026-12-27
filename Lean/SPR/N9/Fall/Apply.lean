import SPR.N9.Fall.Permit

/-!
# From an admissible replacement to a strict upper pair comparison
-/

namespace SPR.N9.Fall

noncomputable section


open Polynomial Bands Normal Ratio

namespace Frame

variable (F : Frame)


theorem relative (h : F.Falls) :
    F.T 0 * F.T F.c * F.T F.d * F.T F.η ≤ F.T F.r * F.T F.s * F.T F.α * F.T F.i := by
  rw [T,T,T,T,T,T,T,T,sub_zero,sub_zero]
  simp only [div_mul_div_comm]
  apply (div_le_div_iff₀
    (mul_pos (mul_pos (mul_pos F.lo.pos (sub_pos.mpr F.cf)) (sub_pos.mpr F.df))
      (sub_pos.mpr F.ηf)) (F.den_pos le_rfl)).mpr
  have hh := (div_le_div_iff₀ (F.den_pos F.fg.le) (F.den_pos le_rfl)).mp h
  exact hh.trans_eq (mul_comm _ _)

variable {F} {e u : ℝ}

theorem Pole.drop (he : F.Pole e) (h : F.Falls) (hu : F.s < u) (hv : u < F.v) :
    (he.make u hu hv).value F.g < (he.make u hu hv).value F.f := by
  have hef := he.le.trans_lt F.rf
  have huf := hv.trans F.vf
  have h₁ : F.T 0 * F.T F.c * F.T F.d * F.T F.η ≤
      F.T e * F.T F.η * (F.T F.s * F.T F.i) := by
    apply (F.relative h).trans
    rw [mul_right_comm (F.T F.r) (F.T F.s),mul_assoc (_ * _)]
    exact mul_le_mul_of_nonneg_right he.price (mul_pos (F.T_pos F.sf) (F.T_pos F.if₀)).le
  have h₂ : F.T 0 * F.T F.c * F.T F.d < F.T F.v * F.T u * F.T e := by
    apply lt_of_mul_lt_mul_right _ (F.T_pos F.ηf).le
    apply h₁.trans_lt
    have ht' := mul_lt_mul (F.T_mono hu huf) (F.T_mono F.iv F.vf).le (F.T_pos F.if₀)
      (F.T_pos huf).le
    convert mul_lt_mul_of_pos_left ht' (mul_pos (F.T_pos hef) (F.T_pos F.ηf)) using 1
    ac_rfl
  simp only [T,sub_zero,div_mul_div_comm] at h₂
  let A := he.make u hu hv
  have hp : 0 < A.P F.f := mul_pos (mul_pos F.lo.pos (sub_pos.mpr F.cf)) (sub_pos.mpr F.df)
  have hn {x : ℝ} (hx : F.v < x) : 0 < (x-F.v)*(x-u)*(x-e) :=
    mul_pos (mul_pos (sub_pos.mpr hx) (sub_pos.mpr (hv.trans hx)))
      (sub_pos.mpr (he.le.trans_lt (F.rv.trans hx)))
  have hm := (div_lt_div_iff₀ hp (hn F.vf)).mp h₂
  apply (div_lt_div_iff₀ (hn (F.vf.trans F.fg)) (hn F.vf)).mpr
  exact hm.trans_eq (mul_comm _ _)

theorem Pole.high (he : F.Pole e) (h : F.Falls) (hu : F.s < u) (hv : u < F.v) :
    (he.make u hu hv).value F.h < (he.make u hu hv).value F.k :=
  (he.make u hu hv).move F.vf F.fg F.fk F.gh F.kh (he.drop h hu hv)


end Frame

end
end SPR.N9.Fall

