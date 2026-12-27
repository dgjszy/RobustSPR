import SPR.N8.Corridor566.Ratios

/-!
# Three normalized readings with the same positive denominator
-/

namespace SPR.N8.Corridor566

noncomputable section

namespace Scene.Valid

variable {D : Scene} (V : D.Valid)

include V

theorem left_eq {t : ℝ} (ht : 0 ≤ t) :
    D.X t * D.f t = D.norm t / D.μ * (D.before t * ((t-D.i)/D.i)) := by
  have hh := D.xp.trans D.xh
  have hy := D.xp.trans D.xY
  have hl := D.xp.trans D.xl
  have ho := D.xp.trans D.xO
  have hi := D.ip
  rw [before, mul_comm ((t-D.r)*(t-D.s)), ← mul_assoc, ← mul_assoc, ← mul_assoc,
    V.coefficient ht]
  unfold X f late z
  rw [show D.r-t = -(t-D.r) by ring, show D.s-t = -(t-D.s) by ring,
    show D.i-t = -(t-D.i) by ring]
  field_simp

omit V in
theorem lower_eq (D : Scene) (t : ℝ) :
    D.T t * D.h₀ t = D.norm t * ((t-D.c)*(t-D.η)*z t D.d*z t D.j*z t D.k*z t D.n) := by
  have hd := D.dp
  have hj := D.jp'
  have hk := D.kp
  have hn := D.np
  unfold T h₀ norm z
  rw [show D.c-t = -(t-D.c) by ring, show D.η-t = -(t-D.η) by ring]
  field_simp

omit V in
theorem upper_eq (D : Scene) (t : ℝ) :
    D.T t * D.H t = D.norm t * ((t-D.c)*(t-D.ξ)*z t D.d*z t D.j*
      (D.A-t)*(D.B-t)*(D.G/(D.g*D.k*D.n))) := by
  have hd := D.dp
  have hj := D.jp'
  have hk := D.kp
  have hn := D.np
  have hg := D.gp
  unfold T H norm z
  rw [show D.c-t = -(t-D.c) by ring, show D.ξ-t = -(t-D.ξ) by ring]
  field_simp

theorem x_balance :
    D.before D.x * ((D.x-D.i)/D.i) =
      D.μ * ((D.x-D.c)*(D.x-D.η)*((D.x-D.d)/D.d)*z D.x D.j*z D.x D.k*z D.x D.n) := by
  have he := V.middle
  rw [S, V.left_eq D.xp.le, lower_eq, show z D.x D.d = -((D.x-D.d)/D.d) by
    unfold z; ring] at he
  apply mul_left_cancel₀ (div_pos (D.norm_pos D.xp.le) D.μp).ne'
  rw [← mul_assoc _ D.μ, div_mul_cancel₀ _ D.μp.ne']
  simpa only [mul_neg, neg_mul, ← sub_eq_add_neg, sub_eq_zero] using he

theorem v_balance :
    D.before D.v * ((D.v-D.i)/D.i) =
      D.μ * ((D.v-D.c)*(D.v-D.ξ)*z D.v D.d*z D.v D.j*
        (D.v-D.A)*(D.B-D.v)*(D.G/(D.g*D.k*D.n))) := by
  have he := V.other
  rw [Q, V.left_eq D.vp.le, upper_eq, show D.A-D.v = -(D.v-D.A) by ring] at he
  apply mul_left_cancel₀ (div_pos (D.norm_pos D.vp.le) D.μp).ne'
  rw [← mul_assoc _ D.μ, div_mul_cancel₀ _ D.μp.ne']
  simpa only [mul_neg, neg_mul, ← sub_eq_add_neg, sub_eq_zero] using he

end Scene.Valid

end
end SPR.N8.Corridor566
