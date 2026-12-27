import SPR.N9.Middle66.Scaled

/-!
# The common positive multiplier on the two shifted readings
-/
namespace SPR.N9.Middle66
noncomputable section

open Polynomial Bands Ratio Normal Quartet Twin66
open SPR.N8.Fourth (Rate)
open SPR.N8.Tail56 (mean)
variable {L : Frame} {I : Plot L} {P : Bridge I} {K : Remainder P}
open Late66 Twin66.Gaps
variable (T : Marked L) (I : Plot L)

variable {G : Gaps}

theorem clear {z k : ℝ} (hk : 0 < k) (ht : turn G < 1)
    (he : z*((turn G-G.H)*(1/G.ℓ-turn G)) <
      (G.H+G.A)^2*((turn G-G.X)*(turn G-G.Y))^2*(G.V+turn G+k)*(1/G.w)^2) :
    reading G z k < middle G k := by
  have h₁ := G.hp
  have h₂ := G.vp
  have h₃ := G.Ap
  have h₄ := G.dp
  have h₅ := G.wp
  have h₆ := G.lp
  have h₇ := G.bp
  have h₈ := sub_pos.mpr G.h1
  have h₉ := sub_pos.mpr (high G)
  have ha := sub_pos.mpr ((mul_lt_of_lt_one_right h₆ ht).trans G.l1)
  unfold reading middle
  field_simp at he ⊢
  rw [mul_comm G.ℓ] at ha
  rw [lt_div_iff₀ ha,mul_right_comm]
  exact he

theorem payment :
    normalized T I < middle (T.distances I) I.g := by
  rw [form]
  obtain ⟨S⟩ := T.source I
  have h := height_small T I
  have ht : turn (T.distances I) < 1 := by
    unfold turn
    linarith only [h,Short66.largeY S]
  exact clear I.gp ht (move T I h (T.budget I))

end
end SPR.N9.Middle66
