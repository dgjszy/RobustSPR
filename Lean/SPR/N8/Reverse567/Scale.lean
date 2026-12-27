import SPR.N8.Reverse567.Allocation
import SPR.N8.Reverse567.Front

/-!
# Transfer to the dimensionless three-row problem
-/

namespace SPR.N8.Reverse567

open Polynomial

noncomputable section

namespace Frame

variable {B : Frame} (H : B.Data)

include H

set_option maxHeartbeats 700000 in
-- All six homogeneous inequalities are rescaled in this construction.
/-- All distances have the same scale. No lower bound on c−r is required. -/
theorem Data.normal (hh : B.price B.s < B.G) (hu : 1 < B.U B.u) :
    ∃ A : Front, A.Valid := by
  let d := B.c-B.r
  have hd : 0 < d := sub_pos.mpr B.rc
  let A : Front :=
    { R := (B.r-B.z)/d
      P := (B.a-B.r)/d
      L := (B.s-B.c)/d
      J := (B.i-B.s)/d
      F := (B.s-B.π)/d
      f := (B.s-B.ξ)/d
      y := (B.η-B.a)/d
      q := (B.ρ-B.a)/d
      μ := B.μ
      rp := div_pos (sub_pos.mpr B.zr) hd
      pp := div_pos (sub_pos.mpr B.ra) hd
      pe := (div_lt_one hd).mpr (sub_lt_sub_right B.ac _)
      lp := div_pos (sub_pos.mpr B.cs) hd
      jp := div_pos (sub_pos.mpr B.si) hd
      fp := div_pos (sub_pos.mpr B.πs) hd
      ff := div_lt_div_of_pos_right (sub_lt_sub_left B.ξπ _) hd
      fl := div_lt_div_of_pos_right (sub_lt_sub_left H.strict_cπ _) hd
      qp := div_pos (sub_pos.mpr B.aρ) hd
      qy := div_lt_div_of_pos_right (sub_lt_sub_right B.ρη _) hd
      qe := by
        field_simp
        unfold d
        linarith only [H.strict_ρc]
      yt := by
        field_simp
        unfold d
        linarith only [B.ηξ]
      mp := B.mu0
      mu := B.mu1
      cap := by
        field_simp
        unfold d
        linarith only [upperU hu] }
  refine ⟨A,?_,?_,?_,?_,?_,?_⟩
  · dsimp only [A,Front.C]
    field_simp
    linarith only [H.sum]
  · dsimp only [A,Front.B,Front.S,Front.K,Front.T]
    field_simp
    unfold d
    linarith only [H.allocate]
  · dsimp only [A,Front.C,Front.B,Front.S,Front.K,Front.T]
    intro hc
    field_simp at hc ⊢
    unfold d
    linarith only [H.allocate' (by linarith only [hc])]
  · dsimp only [A,Front.C,Front.B,Front.S,Front.K,Front.T,Front.V]
    field_simp
    unfold d
    linarith only [H.zBound hh]
  · dsimp only [A,Front.C,Front.B,Front.S,Front.K,Front.T,Front.e]
    field_simp
    unfold d
    linarith only [H.aBound hh]
  · dsimp only [A,Front.B,Front.S,Front.t]
    intro hl
    field_simp at hl ⊢
    unfold d at hl ⊢
    linarith only [H.bBound hh hu hl]

end Frame

end
end SPR.N8.Reverse567
