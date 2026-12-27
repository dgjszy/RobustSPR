import SPR.N8.Radius.Decode

/-!
# The constant coefficient is the only possible exception
-/

namespace SPR.N8.Radius

open Polynomial

noncomputable section

open TailPeak TailPeak.Point Slope.Test

variable (P : Point)

variable {P} (B : Budget P)

include B

theorem smallIndex (i : Fin 5) (hi : i ≠ 0) (hb : 0 < P.bend (4 - i.val)) :
    Bound P i 4 := by
  have he := P.cap_pos hb (index i)
  have hp : 4 < 4*P.A := by linarith only [P.Ap]
  have he' : 0 ≤ 4*P.e := by linarith only [P.ep]
  have hl : 0 ≤ 4*P.ℓ := by linarith only [P.ℓp]
  suffices Bound P i (↑(4:ℕ)) by simpa using this
  fin_cases i <;> norm_num at he <;> norm_num at hi
  · exact read P (by decide) 4 (payment3 hp.le (a:=4*P.A) he'
      (by linarith only [he]) hl (slopePos hp) (quota P B))
  · exact read P (by decide) 4 (payment2 hp.le he' (by linarith only [he]) hl)
  all_goals linarith only [P.ep,he]

theorem largeIndex (h : 5 ≤ 4 * P.A ∨ P.ℓ ≤ 1) : Bound P 0 5 := by
  have hp : 4 < 4*P.A := by linarith only [P.Ap]
  have he : 0 ≤ 4*P.e := by linarith only [P.ep]
  have he' : 4*P.e < 12 := by linarith only [B.small]
  have hl : 0 ≤ 4*P.ℓ := by linarith only [P.ℓp]
  suffices Bound P 0 (↑(5:ℕ)) by simpa using this
  apply read P (by decide)
  rcases h with h|h
  · exact payment4 h he he' hl (slopePos hp) (quota P B)
  · exact early hp.le he he' hl (by linarith only [h])

end
end SPR.N8.Radius
