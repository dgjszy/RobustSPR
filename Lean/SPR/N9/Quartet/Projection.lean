import SPR.N9.Quartet.Order
import SPR.N8.Five.Parts

/-!
# Two divisions with cancellation of the degree-seven term
-/

namespace SPR.N9.Quartet

noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Five (Form)

namespace Plot

variable {L : Frame} (I : Plot L)

def top (t : ℝ) := L.V t * I.Y t + I.a t * L.T t

theorem af : Form 2 (-1) I.a := by
  have he : I.a = fun t ↦ -1 * ((t - I.β) * (t - I.W)) := by
    funext t
    unfold a
    ring
  rw [he]
  simpa only [mul_one] using ((Form.linear I.β).mul (Form.linear I.W)).times (-1)

theorem bf : Form 2 (-(1 + L.W.coeff 4)) I.b := by
  have he : I.b = fun t ↦ -(1 + L.W.coeff 4) * ((t - I.Ω) * (t - I.Z)) := by
    funext t
    unfold b
    ring
  rw [he]
  simpa only [mul_one] using ((Form.linear I.Ω).mul
    (Form.linear I.Z)).times (-(1 + L.W.coeff 4))

theorem yf : Form 5 1 I.Y := L.coref _

theorem degree : ∃ k, Form 6 k I.top := by
  apply drop
  simpa only [one_mul,mul_one,add_neg_cancel] using! (L.Vf.mul I.yf).add (I.af.mul L.Tf)

theorem cross (t : ℝ) :
    L.V t * I.top t = L.Q.eval t + I.B t * L.T t := by
  rw [L.gap,I.difference,I.real]
  change _ = L.V t ^ 2 * I.Y t + _ + _
  unfold top A
  ring

theorem projection : ∃ k R, Form 4 k R ∧ ∀ t, I.top t = L.U t * R t := by
  obtain ⟨k,hk⟩ := I.degree
  have hz {t : ℝ} (ht : t < L.x) (hu : L.U t = 0) (he : L.Q.eval t = 0) :
      I.top t = 0 := by
    have h := I.cross t
    rw [B,hu,mul_zero,zero_mul,he,add_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (L.leftV ht).ne'
  obtain ⟨R,hr,he⟩ := Form.pair (n := 4) hk
    (hz L.ux (by simp [Frame.U]) (L.a₁.zero _ _ (by decide) (by decide)))
    (hz L.vx (by simp [Frame.U]) (L.a₂.zero _ _ (by decide) (by decide))) L.uv
  exact ⟨k,R,hr,he⟩

end Plot

end
end SPR.N9.Quartet

