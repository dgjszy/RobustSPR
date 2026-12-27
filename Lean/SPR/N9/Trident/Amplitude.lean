import SPR.N9.Spur.Positions
import SPR.N9.Spur.Nodes
import SPR.N8.Triple.Leading

/-!
# The unchanged fifth coefficient in the first projection
-/

namespace SPR.N9.Trident

noncomputable section

open Polynomial SPR.N8 SPR.N9.Spur
open SPR.N8.Five (Layout Form)
open SPR.N8.Twin (Pair quad)


open Spur.Coordinates

variable {B : Data} {I : Interp B} {P : Project I} (R : Coordinates P)

open Triple (Leading)
open Triple.Leading

theorem amplitude :
    B.γ * I.ω = B.u + B.v + R.f + R.g + R.k + R.n - (B.x + B.y + 2 * B.τ + 2 * B.L.m) := by
  have hv := ((line B.x).mul (line B.y)).mul ((square B.τ).mul (pair B.L))
  have ht := Leading.lift (((Form.linear I.β).mul B.Tform).times (B.γ * I.ω))
  have hu := ((line B.u).mul (line B.v)).mul
    ((((line R.f).mul (line R.g)).mul (line R.k)).mul (line R.n))
  have he := Leading.eq (hv.add ht) hu (fun t => by
    have h := P.one t
    rw [R.eq] at h
    exact h)
  linarith only [he.2]

theorem gross : B.γ * I.ω ≤ 3 * B.v - 2 * B.L.m + R.k + R.n - B.x - B.y := by
  linarith only [amplitude R,B.uv,R.ft,R.gv,B.τp]


end
end SPR.N9.Trident

