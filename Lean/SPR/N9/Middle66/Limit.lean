import SPR.N9.Middle66.Scale

/-!
# Only the common cubic loss and the width ratio remain
-/
namespace SPR.N9.Middle66
noncomputable section

open Polynomial Bands Ratio Normal Quartet Twin66
open SPR.N8.Fourth (Rate)
open SPR.N8.Tail56 (mean)
variable {L : Frame} {I : Plot L} {P : Bridge I} {K : Remainder P}
open Late66 Twin66.Gaps
variable (T : Marked L) (I : Plot L)

def reserve (G : Gaps) :=
  (1-G.H)/(1-G.ℓ*turn G) * (1+G.δ/2) *
    (1+G.e/G.H)^2 * (turn G-G.X)^2 * (9*G.δ/2)

theorem amplitude (G : Gaps) : G.b*(G.H+G.A)/(G.A*(G.H+G.d)) ≤ 1+G.e/G.H := by
  have hp := G.hp
  have ha := G.Ap
  have hd := G.dp
  have hh : G.b*(G.H+G.A)/(G.A*(G.H+G.d)) ≤ (G.H+G.b)/(G.H+G.d) := by
    field_simp
    linarith only [mul_lt_mul_of_pos_left G.bA hp]
  refine hh.trans ?_
  unfold Gaps.e
  field_simp
  linarith only [mul_pos G.ep hd,show G.e*G.d = (G.b-G.d)*G.d from rfl]

theorem ratio (G : Gaps) {k : ℝ} (hk : 0 < k) :
    G.V*(G.V+turn G+k)/((G.V+G.H)*(G.V+k)) ≤ 1+G.δ/2 := by
  have hv := G.vp
  have hh := G.hp
  have hd : 0 < G.δ := sub_pos.mpr ((div_lt_one hh).mpr G.yh)
  rw [turn_eq]
  field_simp
  linarith only [mul_pos hh hk,mul_pos (mul_pos hh hk) hd,mul_pos (mul_pos hv hk) hd,
    mul_pos (mul_pos hv hv) hd]

theorem at_turn (G : Gaps) :
    (turn G-G.Y)^2/(G.H*(turn G-G.H)) = 9*G.δ/2 := by
  have hh := G.hp
  have h := sub_pos.mpr (high G)
  rw [Gaps.δ]
  field_simp
  unfold turn
  ring

theorem charged :
    normalized T I < reserve (T.distances I) := by
  let G := T.distances I
  obtain ⟨S⟩ := T.source I
  have ht : turn G < 1 := by
    unfold turn
    linarith only [height_small T I,Short66.largeY S]
  have hh := sub_pos.mpr ((mul_lt_of_lt_one_right G.lp ht).trans G.l1)
  have hl := sub_pos.mpr G.h1
  have hg := I.gp
  have hv := G.vp
  have hp := G.hp
  have hb := G.bp
  have ha := G.Ap
  have hd := G.dp
  have he := G.ep
  have hm : 0 < G.δ := sub_pos.mpr ((div_lt_one hp).mpr G.yh)
  have hf := G.hp.trans (high G)
  apply (payment T I).trans_le
  change middle G I.g ≤ reserve G
  rw [middle,at_turn,reserve]
  gcongr
  · exact ratio G I.gp
  · exact amplitude G

end
end SPR.N9.Middle66
