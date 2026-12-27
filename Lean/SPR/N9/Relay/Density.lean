import SPR.N9.Relay.Low

/-!
# Cancellation of all factors at a low argument
-/

namespace SPR.N9.Relay

noncomputable section


open Polynomial Normal Fall Bands Ratio

namespace Rows

variable (T : Rows)


def slopeQ := T.Q.coeff 9*(Relay.W T.u T.v T.p T.q)^2
def line (t : ℝ) := T.Q.eval 0 + t*T.slopeQ
def scale (t : ℝ) := (V (t/T.q) (t/T.p) (t/T.v) (t/T.u))^2

theorem slopeQ_pos : 0 < T.slopeQ := mul_pos T.qtop
  (sq_pos_of_pos (mul_pos (mul_pos (mul_pos T.up T.vp) T.pp) T.qp))

theorem line_pos {t : ℝ} (h : 0 < t) : 0 < T.line t :=
  add_pos T.qzero (mul_pos h T.slopeQ_pos)

theorem scale_pos {t : ℝ} (h : t < T.c) : 0 < T.scale t := by
  have hp {x : ℝ} (k : T.c < x) : 0 < 1-t/x :=
    sub_pos.mpr ((div_lt_one (T.cp.trans k)).mpr (h.trans k))
  exact sq_pos_of_pos (mul_pos (mul_pos (mul_pos (hp (T.F.cv.trans T.vq))
    (hp (T.cj.trans T.jp))) (hp T.F.cv)) (hp T.cu))

theorem Q_eval (t : ℝ) : T.Q.eval t = T.line t * T.scale t := by
  obtain ⟨f,he,hf,ht⟩ := T.right_form
  have hh := (apply_fit T.up T.vp T.pp T.qp he hf ht t).read
  unfold line slopeQ scale
  rwa [← mul_assoc]

def mass := T.F.C.eval 0 * T.F.H'.coeff 4 / T.j
def density (t : ℝ) := T.mass * (T.phi t * T.off t)

theorem mass_pos : 0 < T.mass :=
  div_pos (mul_pos (T.ok.start _) (T.ok.top _ _)) T.jp'

theorem density_pos {t : ℝ} (h : t < T.c) : 0 < T.density t :=
  mul_pos T.mass_pos (mul_pos (T.phi_pos h) (T.off_pos h))

private theorem C_eval (t : ℝ) :
    T.F.C.eval t = T.F.C.eval 0 * V (t/T.c) (t/T.d) (t/T.j) (t/T.z) := by
  have hv : T.F.C = C (T.F.C.coeff 4)*quad T.c T.d T.j T.z := T.weak true
  rw [hv,eval_mul,eval_mul,eval_C,eval_C,quad_zero,quad_eval T.cp T.dp T.jp' T.zp]
  unfold V
  ac_rfl

private theorem H_eval (t : ℝ) :
    T.F.H'.eval t = T.F.H'.coeff 4 * ((T.ξ-t)*(T.A-t)*(T.N-t)*(T.W-t)) := by
  have hh := T.ok.edge_eval true true t
  change T.F.H'.eval t = T.F.H'.coeff 4 * ((t-T.ξ)*(t-T.A)*(t-T.N)*(t-T.W)) at hh
  rw [hh]
  ring

theorem density_eq {t : ℝ} (h : t < T.c) :
    t * T.F.C.eval t * T.F.H'.eval t = t*(T.ξ-t)*T.density t * T.scale t := by
  have hp {x : ℝ} (k : T.c < x) : 0 < 1-t/x :=
    sub_pos.mpr ((div_lt_one (T.cp.trans k)).mpr (h.trans k))
  have hu := hp T.cu
  have hv := hp T.F.cv
  have hq := hp (T.F.cv.trans T.vq)
  have hy := hp (T.cj.trans T.jp)
  have hj := T.jp'
  rw [T.C_eval,T.H_eval]
  have he : T.phi t * T.off t * T.scale t =
      (1-t/T.c)*(1-t/T.d)*(1-t/T.z)*((T.A-t)*(T.j-t)*(T.N-t)*(T.W-t)) := by
    unfold phi off piece
    simp only [div_mul_div_comm]
    have hs := (T.scale_pos h).ne'
    have hw : ((1-t/T.u)^2*(1-t/T.v)*(1-t/T.q)) *
        ((1-t/T.v)*(1-t/T.p)*(1-t/T.p)*(1-t/T.q)) = T.scale t := by
      simp only [scale,V,sq]
      ac_rfl
    rw [hw,div_mul_cancel₀ _ hs]
  have ht : T.density t * T.scale t =
      T.mass*((1-t/T.c)*(1-t/T.d)*(1-t/T.z)*((T.A-t)*(T.j-t)*(T.N-t)*(T.W-t))) := by
    rw [density,mul_assoc,he]
  rw [mul_assoc _ (T.density t),ht]
  unfold mass V
  rw [show 1-t/T.j = (T.j-t)/T.j by field_simp]
  simp only [div_eq_mul_inv]
  ac_rfl

end Rows

end
end SPR.N9.Relay

