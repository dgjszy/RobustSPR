import SPR.N9.Cross.Interpolate

/-!
# Transferring the strict central gain without a reciprocal endpoint assumption
-/

namespace SPR.N9.Cross

noncomputable section

namespace Domain

variable (C : Domain)

theorem far_bound : C.n * (1 + C.t) < (C.n - C.t) * C.B := by
  have h := C.far
  rw [f,lt_div_iff₀ (add_pos C.np (zero_lt_one.trans C.Bp))] at h
  linarith only [h]

theorem tail_bound {T : ℝ} (ht : 0 < T) (hb : T * C.B < 1) :
    T * (C.n * (1 + C.t)) < C.n - C.t := by
  have h := mul_lt_mul_of_pos_left C.far_bound ht
  have k := mul_lt_mul_of_pos_left hb (sub_pos.mpr C.tn)
  linarith only [h,k]

theorem gain {K I T h : ℝ}
    (hi : I - C.n = (C.n + C.s) * C.q)
    (ht : 0 < T) (hb : T * C.B < 1)
    (hc : K - I < h * (1 + T * I)) (hh : h ≤ C.p - C.s) :
    (K - C.n) * (C.n * (1 + C.t)) < (C.n + C.s) * C.den := by
  have hp := C.np
  have hs := C.sp
  have hq := C.qp
  have ht₁ := C.tp
  have hI : 0 < I := by linarith only [hi,hp,mul_pos (add_pos hp hs) hq]
  have hv := C.tail_bound ht hb
  have hw := mul_lt_mul_of_pos_left hv hI
  have hd := mul_le_mul_of_nonneg_right hh (show 0 ≤ 1 + T * I by positivity)
  have hn := mul_lt_mul_of_pos_right (hc.trans_le hd)
    (show 0 < C.n * (1 + C.t) by positivity)
  have hf := mul_lt_mul_of_pos_left hw (sub_pos.mpr (show C.s < C.p from C.cheap))
  have key : I = C.n + (C.n + C.s) * C.q := by linarith only [hi]
  rw [key] at hn hf
  unfold den
  have hr := congrArg (fun z ↦ z * (C.p - C.s)) C.prod
  linarith only [hn,hf,hr]

theorem center {K I T h H : ℝ} (hH : C.n < H)
    (hk : (H - C.n) * (K - C.n) = C.n * (C.n + 1))
    (hi : I - C.n = (C.n + C.s) * C.q)
    (ht : 0 < T) (hb : T * C.B < 1)
    (hc : K - I < h * (1 + T * I)) (hh : h ≤ C.p - C.s) :
    C.Z < H - C.n := by
  have h₁ := C.gain hi ht hb hc hh
  have h₂ := mul_lt_mul_of_pos_left h₁ (sub_pos.mpr hH)
  have h₃ := C.payment
  have hn := C.np
  have hs := C.sp
  have he : 0 < C.den := by
    have h₀ := C.dp
    have hu := C.Up
    have hp := C.Dp
    exact pos_of_mul_pos_left (pos_of_mul_pos_left (C.denominator ▸ mul_pos hn hp)
      hu.le) h₀.le
  apply lt_of_mul_lt_mul_right _ he.le
  apply lt_of_mul_lt_mul_left _ (add_pos hn hs).le
  rw [h₃]
  rw [← mul_assoc,hk,← C.prod] at h₂
  linarith only [h₂]
end Domain

end
end SPR.N9.Cross

