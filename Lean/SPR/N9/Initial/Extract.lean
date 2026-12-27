import SPR.N9.Initial.Front
import SPR.N9.Slant.Negative

/-!
# Extracting a single residual with its original initial chord
-/

namespace SPR.N9.Initial

noncomputable section

open Polynomial Bands Ratio
open SPR.N9.Spur (Source)

variable (B : Source true) (b : Shift.Pin B.D 2 true)

open SPR.N8
open SPR.N8.Twin (Pair quad)
open SPR.N8.Five (Layout)

variable {L : Pair} {δ : ℝ}


open Origin

theorem translated (hm : L.m < 0) (hd : 0 < δ)
    (ha : Read B L δ B.a) (hb : Read B L δ b.t) :
    B.layout.a + (b.t - B.ε) < B.layout.v ∧
    B.layout.τ * B.layout.y < B.layout.a * (b.t - B.ε) ∧
    L.val (b.t - B.ε) * (B.layout.y - (b.t - B.ε)) <
      L.val B.layout.a * (B.layout.y - B.layout.a) := by
  have h := raw B b hm hd ha hb
  apply read B.layout.τp B.layout.τa (sub_lt_sub_right (ab B b) _) (sub_lt_sub_right (bi B b) _)
    (sub_lt_sub_right (iv B) _) B.layout.vy hm
  · simp only [Source.layout,moved_step,moved_zero]
    exact h.1
  · simp only [Source.layout,moved_step,moved_zero]
    exact h.2

include b in
theorem extract :
    ∃ F : Spur.Data, Nonempty (Front F) ∧ Spaced.Late F := by
  obtain ⟨F,hf,_,he,_,_,_,hs,_,hl⟩ := Spaced.late B
  have hm := (Slant.negative hl).2
  obtain ⟨ht,hp,hw⟩ := translated B b hm F.dp (read_at B hf he hs B.early) (read_at B hf he hs b)
  rw [← hf] at ht hp hw
  refine ⟨F,⟨⟨b.t - B.ε,?_,?_,ht,hp,hw⟩⟩,hl⟩
  · change F.toLayout.a < b.t - B.ε
    rw [hf]
    exact sub_lt_sub_right (ab B b) _
  · change b.t - B.ε < F.toLayout.c
    rw [hf]
    exact sub_lt_sub_right (bc B b) _

end
end SPR.N9.Initial

