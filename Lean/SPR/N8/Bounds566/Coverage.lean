import SPR.N8.Bounds566.Pass
import SPR.N8.Bounds566.Tree

/-!
# No actual profile is lost at a cut or at an iteration
-/

namespace SPR.N8.Bounds566

noncomputable section

open Dyadic Projection566

variable {A : Profile} {b : Cell}

namespace Fits

private theorem split0 (h : Fits A b) :
    Fits A { b with P := mid b.p b.P } ∨ Fits A { b with p := mid b.p b.P } := by
  rcases le_total A.p (Dyadic.val (mid b.p b.P)) with he | he
  · exact Or.inl { h with P := ⟨A.pp.le, he⟩ }
  · exact Or.inr { h with p := he }

private theorem split1 (h : Fits A b) :
    Fits A { b with E := mid b.e b.E } ∨ Fits A { b with e := mid b.e b.E } := by
  rcases le_total A.e (Dyadic.val (mid b.e b.E)) with he | he
  · exact Or.inl { h with E := ⟨A.ep.le, he⟩ }
  · exact Or.inr { h with e := he }

private theorem split2 (h : Fits A b) :
    Fits A { b with U := mid b.u b.U } ∨ Fits A { b with u := mid b.u b.U } := by
  rcases le_total A.u (Dyadic.val (mid b.u b.U)) with he | he
  · exact Or.inl { h with U := ⟨A.up.le, he⟩ }
  · exact Or.inr { h with u := he }

private theorem split3 (h : Fits A b) :
    Fits A { b with S := mid b.s b.S } ∨ Fits A { b with s := mid b.s b.S } := by
  rcases le_total A.σ (Dyadic.val (mid b.s b.S)) with he | he
  · exact Or.inl { h with S := ⟨A.σp.le, he⟩ }
  · exact Or.inr { h with s := he }

private theorem split4 (h : Fits A b) :
    Fits A { b with X := mid b.x b.X } ∨ Fits A { b with x := mid b.x b.X } := by
  rcases le_total A.X (Dyadic.val (mid b.x b.X)) with he | he
  · exact Or.inl { h with X := ⟨A.Xp.le, he⟩ }
  · exact Or.inr { h with x := he }

private theorem split5 (h : Fits A b) :
    Fits A { b with I := mid b.i b.I } ∨ Fits A { b with i := mid b.i b.I } := by
  rcases le_total A.I (Dyadic.val (mid b.i b.I)) with he | he
  · exact Or.inl { h with I := ⟨A.Ip.le, he⟩ }
  · exact Or.inr { h with i := he }

private theorem split6 (h : Fits A b) :
    Fits A { b with M := mid b.m b.M } ∨ Fits A { b with m := mid b.m b.M } := by
  rcases le_total A.M (Dyadic.val (mid b.m b.M)) with he | he
  · exact Or.inl { h with M := ⟨A.Mp.le, he⟩ }
  · exact Or.inr { h with m := he }

/-- Either closed child can receive a profile lying at a midpoint. -/
theorem cut (h : Fits A b) (j : ℕ) : Fits A (b.left j) ∨ Fits A (b.right j) := by
  rcases j with _ | _ | _ | _ | _ | _ | j
  · exact split0 h
  · exact split1 h
  · exact split2 h
  · exact split3 h
  · exact split4 h
  · exact split5 h
  · exact split6 h

end Fits

/-- This invariant specializes the integer certificate to the bounds
arising from one and the same configuration. -/
theorem invariant (A : Profile) : Invariant (Fits A) where
  alive h := h.alive
  step h := h.step
  cut h := h.cut

theorem impossible_of_checked (he : Checked initial) (A : Profile) : False :=
  he (Fits A) (invariant A) (start A)

end
end SPR.N8.Bounds566
