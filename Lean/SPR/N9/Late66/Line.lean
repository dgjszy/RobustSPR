import SPR.N9.Late66.Inequality

/-!
# Moving the projected slope from v to p
-/
namespace SPR.N9.Late66
noncomputable section

open Polynomial Bands Ratio Normal Quartet Twin66
open SPR.N8.Fourth (Rate)
open SPR.N8.Tail56 (mean)
variable {L : Frame} {I : Plot L} {P : Bridge I} {K : Remainder P}

variable (T : Marked L) (I : Plot L)

open Twin66.Gaps

theorem gap_t {G : Gaps} (S : Source G) : G.q+t G < S.κ := by
  unfold t
  linarith only [S.price₁,Short66.cp S,G.iw]

theorem t_small {G : Gaps} (S : Source G) : G.q+t G < 1 :=
  (gap_t S).trans (S.kl.trans G.l1)

theorem step :
    let G := T.distances I
    r (G.q+t G) < I.slope L.p := by
  obtain ⟨S⟩ := T.source I
  let G := T.distances I
  have h : G.q+t G < I.slope L.v := by
    unfold t
    change (T.distances I).q+((T.distances I).g+_) < _
    rw [T.g_eq]
    simp only [G,Marked.distances]
    linarith only [I.entry]
  have hp : 0 < I.slope L.p := pos_of_mul_pos_right
    ((mul_pos (sub_pos.mpr L.vl) I.low).trans (I.increase le_rfl L.vp L.pl))
    (sub_nonneg.mpr L.pl.le)
  have hh := I.step le_rfl L.vp L.pl I.low
  rw [T.unit,one_mul] at hh
  change r (G.q+t G) < _
  rw [r,div_lt_iff₀ (sub_pos.mpr (t_small S))]
  linarith only [mul_lt_mul_of_pos_right h (add_pos one_pos hp),hh]

end
end SPR.N9.Late66
