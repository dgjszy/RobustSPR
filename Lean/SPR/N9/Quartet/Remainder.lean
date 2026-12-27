import SPR.N9.Quartet.Bridge

/-!
# A quintic identity for the measured upper corner
-/

namespace SPR.N9.Quartet

noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Five (Form)

structure Remainder {L : Frame} {I : Plot L} (P : Bridge I) where
  C : ℝ → ℝ
  form : Form 5 (-(1 + L.W.coeff 4)) C
  first : ∀ t, I.a t * P.R t + I.b t * I.Y t = L.U t * C t

namespace Bridge

variable {L : Frame} {I : Plot L} (P : Bridge I)

def rem (t : ℝ) := I.a t * P.R t + I.b t * I.Y t

theorem rem_zero {t : ℝ} (ht : t < L.x) (hu : L.U t = 0) : P.rem t = 0 := by
  obtain ⟨f,hf,he⟩ := L.quotient
  have ha := P.primary t
  have hb := P.secondary hf he t
  rw [hu,zero_mul] at ha
  rw [hu,zero_mul,zero_add] at hb
  apply mul_left_cancel₀ (L.leftV ht).ne'
  rw [mul_zero,rem]
  linear_combination I.b t * ha + I.a t * hb

theorem left : I.a L.u * P.R L.u + I.b L.u * I.Y L.u = 0 :=
  P.rem_zero L.ux (by simp [Frame.U])

theorem right : I.a L.v * P.R L.v + I.b L.v * I.Y L.v = 0 :=
  P.rem_zero L.vx (by simp [Frame.U])

theorem remainder : Nonempty (Remainder P) := by
  have h : Form 7 (-(1 + L.W.coeff 4)) P.rem := by
    have hh := (I.af.mul P.form).raise (show 2 + 4 < 7 by decide)
    simpa only [zero_add,mul_one] using! hh.add (I.bf.mul I.yf)
  obtain ⟨C,hc,he⟩ := Form.pair (n := 5) h P.left P.right L.uv
  exact ⟨⟨C,hc,he⟩⟩

end Bridge

namespace Remainder

variable {L : Frame} {I : Plot L} {P : Bridge I} (K : Remainder P)

theorem split (t : ℝ) : L.U t ^ 2 * K.C t =
    (I.A t + I.B t) * I.Y t + I.a t ^ 2 * L.T t := by
  have h := K.first t
  have k := P.primary t
  unfold Plot.A Plot.B
  linear_combination -L.U t * h - I.a t * k

theorem square (t : ℝ) : I.a t ^ 2 * L.Q.eval t =
    L.U t ^ 2 * (I.b t ^ 2 * I.Y t + L.W.eval t * K.C t) := by
  rw [L.gap,I.real,I.difference]
  have h := K.split t
  change I.a t ^ 2 * (L.V t ^ 2 * I.Y t+_) = _
  unfold Plot.A Plot.B at h ⊢
  linear_combination -(I.a t * L.V t - I.b t * L.U t) * h

end Remainder
end
end SPR.N9.Quartet

