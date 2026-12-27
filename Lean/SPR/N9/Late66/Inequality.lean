import SPR.N9.Late66.Numbers

/-!
# One signed inequality for the two actual terms of the last contact
-/
namespace SPR.N9.Late66
noncomputable section

open Polynomial Bands Ratio Normal Quartet Twin66
open SPR.N8.Fourth (Rate)
open SPR.N8.Tail56 (mean)
variable {L : Frame} {I : Plot L} {P : Bridge I} {K : Remainder P}

open Twin66.Gaps

variable (T : Marked L) (K : Remainder P)

theorem save_time (I : Plot L) : 8*time (T.distances I)/5 < front I := by
  let G := T.distances I
  have h := height_small T I
  have he : 2*G.e < G.Y := small (T.coeffs I)
  have hs : 8/5 < 2-G.e := by linarith only [he,G.yh,h]
  exact lt_trans (by linarith only [mul_lt_mul_of_pos_right hs (time_pos G)] :
    8*time G/5 < (2-G.e)*time G) (growth T I)

theorem signed (F : Shape K) :
    gamma (T.distances I) (I.slope L.p) <
      K.amount*(star (T.distances I) (clean I)-mean L.W L.p/L.p) := by
  have ha : gamma (T.distances I) (I.slope L.p) < base I-cap L := by
    unfold gamma
    rw [base_at T]
    linarith only [cap_at T I,save_time T I]
  have hb : cap L-back F < star (T.distances I) (clean I)-mean L.W L.p/L.p := by
    unfold star
    linarith only [cap_at T I,save_time T I,back_low F]
  linarith only [pin F,ha,mul_lt_mul_of_pos_left hb K.amount_pos]

theorem contact :
    let G := T.distances I
    ((G.a-G.R)*(1-G.q))^2*gamma G (I.slope L.p) < multiplier T K*xi G (clean I) := by
  obtain ⟨F⟩ := K.shape
  let G := T.distances I
  have hp : 0 < (G.a-G.R)*(1-G.q) :=
    mul_pos (sub_pos.mpr Ra) (sub_pos.mpr G.q1)
  have hh := mul_lt_mul_of_pos_right (signed T K F) (sq_pos_of_pos hp)
  rw [mul_right_comm K.amount, payment T I K] at hh
  dsimp only
  rw [xi,dot_eq]
  linarith only [hh]

end
end SPR.N9.Late66
