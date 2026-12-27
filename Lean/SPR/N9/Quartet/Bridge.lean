import SPR.N9.Quartet.Projection

/-!
# The same quartic viewed from the two central pairs
-/

namespace SPR.N9.Quartet

noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Five (Form)

structure Bridge {L : Frame} (I : Plot L) where
  R : ℝ → ℝ
  k : ℝ
  form : Form 4 k R
  relation : ∀ t, I.top t = L.U t * R t

theorem Plot.bridge {L : Frame} (I : Plot L) : Nonempty (Bridge I) := by
  obtain ⟨k,R,hf,he⟩ := I.projection
  exact ⟨⟨R,k,hf,he⟩⟩

namespace Bridge

variable {L : Frame} {I : Plot L} (P : Bridge I)

theorem primary (t : ℝ) :
    L.V t * I.Y t + I.a t * L.T t = L.U t * P.R t := P.relation t

theorem one (t : ℝ) :
    L.V t * (L.U t * P.R t) = L.S.eval t + I.A t * L.T t := by
  rw [←P.primary,I.real]
  change _ = L.V t ^ 2 * I.Y t + _
  unfold Plot.A
  ring

theorem two (t : ℝ) :
    L.V t * (L.U t * P.R t) = L.Q.eval t + I.B t * L.T t := by
  rw [←P.relation, I.cross]

theorem secondary {f : ℝ → ℝ} (hf : Continuous f)
    (he : ∀ t, L.Q.eval t = L.U t ^ 2 * f t) :
    ∀ t, L.V t * P.R t = L.U t * f t + I.b t * L.T t := by
  have h₁ := L.Vf.continuous.mul P.form.continuous
  have h₂ := (L.Uf.continuous.mul hf).add (I.bf.continuous.mul L.Tf.continuous)
  apply SPR.N8.Five.Data.cancel h₁ h₂ (a := L.v)
  apply SPR.N8.Five.Data.cancel ((continuous_id'.sub continuous_const).mul h₁)
    ((continuous_id'.sub continuous_const).mul h₂) (a := L.u)
  intro t
  have h := P.two t
  rw [he,Plot.B,Frame.U] at h
  simp only [Pi.mul_apply,Pi.sub_apply,Pi.add_apply,Frame.U]
  linear_combination h

end Bridge
end
end SPR.N9.Quartet

