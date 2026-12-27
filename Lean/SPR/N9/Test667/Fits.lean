import SPR.N9.Test667.Tree
import SPR.N9.Scale667.Gains
import SPR.N8.Dyadic.Scalar

/-!
# Closed boxes, including both copies of every bisecting surface
-/
namespace SPR.N9.Test667
noncomputable section

open SPR.N8.Dyadic LastSeven
variable {D : Panel} {c : Cell}

structure Fits (D : Panel) (c : Cell) : Prop where
  t : Lo c.t D.d
  T : Hi c.T D.d
  i : Lo c.i D.s
  I : Hi c.I D.s
  e : Lo c.e D.U
  E : Hi c.E D.U
  a : Lo c.a D.A
  A : Hi c.A D.A
  b : Lo c.b D.B
  B : Hi c.B D.B
  hi : c.I ≤ unit

theorem start (D : Panel) : Fits D Cell.root := by
  refine ⟨Lo.zero D.dp.le,Hi.one.to D.dp.le D.du.le,Lo.zero D.sp.le,
    Hi.one.to D.sp.le D.su.le,Lo.zero D.Up.le,⟨D.Up.le,?_⟩,Lo.zero D.Ap.le,⟨D.Ap.le,?_⟩,
    Lo.zero D.Bp.le,⟨D.Bp.le,?_⟩,le_rfl⟩
  · simp only [Cell.root,vmul,vone,Nat.cast_ofNat,mul_one]
    linarith only [D.capB,D.Bp]
  · simp only [Cell.root,vmul,vone,Nat.cast_ofNat,mul_one]
    exact D.capA.le
  simp only [Cell.root,vmul,vone,Nat.cast_ofNat,mul_one]
  linarith only [D.capB,D.Up]

namespace Fits

theorem cut (h : Fits D c) (j : Nat) : Fits D (c.low j) ∨ Fits D (c.highHalf j) := by
  match j with
  | 0 =>
    rcases le_total D.d (val (Cell.mid c.t c.T)) with hv|hv
    · exact Or.inl {h with T := ⟨D.dp.le,hv⟩}
    exact Or.inr {h with t := hv}
  | 1 =>
    rcases le_total D.s (val (Cell.mid c.i c.I)) with hv|hv
    · have ha := h.i.ok h.I
      have hb := h.hi
      have hk : Cell.mid c.i c.I ≤ unit := by unfold Cell.mid; omega
      exact Or.inl {h with I := ⟨D.sp.le,hv⟩, hi := hk}
    exact Or.inr {h with i := hv}
  | 2 =>
    rcases le_total D.U (val (Cell.mid c.e c.E)) with hv|hv
    · exact Or.inl {h with E := ⟨D.Up.le,hv⟩}
    exact Or.inr {h with e := hv}
  | 3 =>
    rcases le_total D.A (val (Cell.mid c.a c.A)) with hv|hv
    · exact Or.inl {h with A := ⟨D.Ap.le,hv⟩}
    exact Or.inr {h with a := hv}
  | _+4 =>
    rcases le_total D.B (val (Cell.mid c.b c.B)) with hv|hv
    · exact Or.inl {h with B := ⟨D.Bp.le,hv⟩}
    exact Or.inr {h with b := hv}
end Fits

end
end SPR.N9.Test667
