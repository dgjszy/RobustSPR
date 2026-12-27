import SPR.N8.Twin.Displacement
import SPR.N8.Twin.Allowance

/-!
# The separation obtained from the first three pairs

The distance conclusion uses no information about the last rows.
For the stronger conclusion a late centre is retained.
-/

namespace SPR.N8.Twin

open Polynomial

noncomputable section

open Chord Middle

namespace Data

variable {S Q : ℝ[X]} (P : Data S Q)

def Δ := P.x-P.u+(P.x-P.v)
def allowance := (P.k-P.b)*(P.k-P.u)*(P.W-(P.k-P.c))^2/(P.k-P.a)^4

theorem offset : P.u - P.c + (P.k - P.c) + (P.c - P.b) = P.H - P.c := by unfold H; ring

/-- In particular one can take m = l before reading the other corner. -/
def budget {m : ℝ} (hm : P.Late m) : Budget where
  A := P.c-P.a
  T := P.c-P.b
  U := P.u-P.c
  V := P.v-P.c
  K := P.k-P.c
  W := P.W
  h := P.h-P.c
  E := P.move m
  tp := sub_pos.mpr P.bc
  ta := sub_lt_sub_left P.ab _
  up := sub_pos.mpr P.cu
  uv := sub_lt_sub_right P.uv _
  vk := sub_lt_sub_right P.vk _
  ep := le_max_left _ _
  area := P.distance
  mass := P.total
  height := by rw [P.offset]; exact sub_lt_sub_right P.height _
  room := by rw [P.offset,sub_add_sub_cancel,sub_add_sub_cancel]; exact P.room
  boost := by
    rw [P.offset,sub_add_sub_cancel,sub_add_sub_cancel,sub_sub_sub_cancel_right]
    exact P.boost
  basic := by
    rw [sub_add_sub_cancel,sub_add_sub_cancel,sub_sub_sub_cancel_left,show
      P.v-P.c+(P.k-P.c)+2*(P.c-P.b) = P.v+P.k-2*P.b by ring]
    exact P.basic
  extra := by
    intro he
    rw [P.offset,sub_add_sub_cancel,sub_add_sub_cancel,sub_add_sub_cancel,
      sub_sub_sub_cancel_left]
    have ht := P.charge hm he
    exact ⟨ht.1,P.augmented he ht.2⟩

theorem price {m : ℝ} (hm : P.Late m) :
    P.move m + P.allowance * (5 * (P.k - P.a) + P.W) / 2 ≤ (P.u - P.a) - (2 * P.k - P.u - P.v) := by
  have h := (P.budget hm).allowance
  dsimp only [Budget.cost,budget] at h
  rw [sub_add_sub_cancel,sub_sub_sub_cancel_right,
    show P.c-P.a+(P.k-P.c) = P.k-P.a by ring] at h
  unfold allowance
  linarith only [h]

theorem free : P.Late P.l :=
  ⟨P.dh'.le,by linarith only [P.yh,P.hl,P.height]⟩

theorem separation : P.Δ < P.u - P.a := by
  have h := (P.budget P.free).slack
  dsimp only [budget] at h
  unfold Δ
  linarith only [h,P.xk]

theorem delta_pos : 0 < P.Δ := add_pos (sub_pos.mpr (P.uv.trans P.vx)) (sub_pos.mpr P.vx)

end Data

end
end SPR.N8.Twin
