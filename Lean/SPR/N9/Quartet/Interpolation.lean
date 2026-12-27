import SPR.N9.Quartet.Support

/-!
# The monic four-point interpolant and its cubic error
-/

namespace SPR.N9.Quartet

noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Five (Form)

structure Interp (L : Frame) where
  a : ℝ → ℝ
  form : Form 2 (-1) a
  u : a L.u * L.V L.u = L.W.eval L.u
  v : a L.v * L.V L.v = L.W.eval L.v

theorem Frame.interp (L : Frame) : Nonempty (Interp L) := by
  let b := L.W.eval L.u / L.V L.u
  let k := (L.W.eval L.v / L.V L.v - b) / (L.v - L.u)
  refine ⟨⟨fun t ↦ (k * (t - L.u) + b) - L.U t,?_,?_,?_⟩⟩
  · have hc : Form 1 0 (fun _ ↦ b) := ⟨C b,by simp,by simp,by simp⟩
    have h := (((Form.linear L.u).times k).add hc).raise (show 1 < 2 by decide)
    simpa only [zero_sub] using h.sub L.Uf
  · simp only [Frame.U,sub_self,zero_mul,mul_zero,zero_add,sub_zero]
    exact div_mul_cancel₀ _ (L.leftV L.ux).ne'
  · simp only [Frame.U,sub_self,mul_zero,sub_zero]
    rw [show k * (L.v - L.u) = _ from div_mul_cancel₀ _ (sub_pos.mpr L.uv).ne',sub_add_cancel]
    exact div_mul_cancel₀ _ (L.leftV L.vx).ne'

namespace Interp

variable {L : Frame} (I : Interp L)

def err (t : ℝ) := L.H.eval t + I.a t * L.V t

theorem rises : ∃ k, Nonempty (Form.Rising I.err k L.u L.v L.x L.y) := by
  have hh : Form 4 0 I.err := by
    simpa only [neg_mul,one_mul,add_neg_cancel] using! L.Hf.add (I.form.mul L.Vf)
  obtain ⟨k,hk⟩ := drop (n := 3) hh
  refine ⟨k,hk.rise L.uv L.vx L.xy ?_ ?_ ?_ ?_⟩
  · simpa only [err,I.u] using L.hu
  · simpa only [err,I.v] using L.hv
  · simpa [err,Frame.V] using L.hx
  · simpa [err,Frame.V] using L.hy

theorem lower : ∃ β W, L.η < β ∧ β < L.u ∧ L.o < W ∧
    ∀ t, I.a t = (t - β) * (W - t) := by
  obtain ⟨k,⟨R⟩⟩ := I.rises
  have ha := R.left L.ηu.le
  have hh := R.right L.yo.le
  have hz : L.H.eval L.η = 0 := L.ok.root true false 0
  have he : L.H.eval L.o = 0 := L.ok.root true false 3
  rw [err,hz,zero_add] at ha
  rw [err,he,zero_add] at hh
  have h₁ := neg_of_mul_neg_left ha (L.leftV (L.ηu.trans L.ux)).le
  have h₂ := pos_of_mul_pos_left (I.u.symm ▸ L.positive L.up :
    0 < I.a L.u * L.V L.u) (L.leftV L.ux).le
  have h₃ := pos_of_mul_pos_left hh (L.rightV L.yo).le
  simpa using parabola I.form zero_lt_one h₁ h₂ h₃ L.ηu (L.uy.trans L.yo).le

end Interp
end
end SPR.N9.Quartet

