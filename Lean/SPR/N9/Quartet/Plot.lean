import SPR.N9.Quartet.Companion

/-!
# Keep the same interpolant in both corner identities
-/

namespace SPR.N9.Quartet

noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Five (Form)

structure Plot (L : Frame) where
  β : ℝ
  W : ℝ
  Ω : ℝ
  Z : ℝ
  g : ℝ
  k : ℝ
  eβ : L.η < β
  βu : β < L.u
  oW : L.o < W
  yΩ : L.y < Ω
  ΩN : Ω < L.N₁
  oZ : L.o₁ < Z
  gp : 0 < g
  real : ∀ t, L.S.eval t = L.V t ^ 2 * L.core g t
  gap : ∀ t, L.W.eval t =
    (t - β) * (W - t) * L.V t - (1 + L.W.coeff 4) * (t - Ω) * (Z - t) * L.U t
  R : Form.Rising (fun t ↦ L.H.eval t + (t - β) * (W - t) * L.V t) k L.u L.v L.x L.y

theorem Frame.plot (L : Frame) : Nonempty (Plot L) := by
  obtain ⟨I⟩ := L.interp
  obtain ⟨β,W,he,hb,hw,hf⟩ := I.lower
  obtain ⟨Ω,Z,hy,hz,ho,hg⟩ := I.upper
  obtain ⟨k,⟨R⟩⟩ := I.rises
  obtain ⟨g,hp,hs⟩ := L.saturated
  refine ⟨⟨β,W,Ω,Z,g,k,he,hb,hw,hy,hz,ho,hp,hs,?_,?_⟩⟩
  · simpa only [hf] using hg
  have h : I.err = (fun t ↦ L.H.eval t + (t-β)*(W-t)*L.V t) := by
    funext t
    rw [Interp.err,hf]
  rwa [←h]

namespace Plot

variable {L : Frame} (I : Plot L)

def a (t : ℝ) := (t - I.β) * (I.W - t)
def b (t : ℝ) := (1 + L.W.coeff 4) * (t - I.Ω) * (I.Z - t)
def Y := L.core I.g
def A (t : ℝ) := I.a t * L.V t
def B (t : ℝ) := I.b t * L.U t
def err (t : ℝ) := L.H.eval t + I.A t

theorem difference (t : ℝ) : L.W.eval t = I.A t - I.B t := I.gap t
theorem err_eq (t : ℝ) : L.H₁.eval t = I.err t - I.B t := by
  rw [L.upperEq,I.difference,err]
  ring

end Plot

end
end SPR.N9.Quartet

