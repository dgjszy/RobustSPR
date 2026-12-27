import SPR.N8.Triple.Leading
import SPR.N8.Tail56.High

/-!
# The coefficient of degree five in the first projection
-/

namespace SPR.N8.Triple

open Polynomial

noncomputable section

open Five Five.Interp Five.Coordinates Middle Tail56

variable {B : Data} {I : Interp B} {P : Project I} (R : Coordinates P)

open Leading

theorem amplitude :
    B.γ * I.ω = B.u + B.v + R.f + R.g + R.k + R.n - (B.x + B.y + 2 * B.τ + 2 * B.L.m) := by
  have hv := ((line B.x).mul (line B.y)).mul ((square B.τ).mul (pair B.L))
  have ht := Leading.lift (((Form.linear I.β).mul B.Tform).times (B.γ*I.ω))
  have hu := ((line B.u).mul (line B.v)).mul
    ((((line R.f).mul (line R.g)).mul (line R.k)).mul (line R.n))
  have he := Leading.eq (hv.add ht) hu (fun t => by
    have h := P.one t
    rw [R.eq] at h
    exact h)
  linarith only [he.2]

end
end SPR.N8.Triple
