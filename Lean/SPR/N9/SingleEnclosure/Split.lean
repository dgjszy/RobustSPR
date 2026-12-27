import SPR.N9.SingleEnclosure.Bounds

/-!
# Inclusion of every split point and the initial order checks
-/

noncomputable section
namespace SPR.N9.SingleEnclosure
open Dyadic SingleCalc SingleScale
open WindowProof (fit)

variable {c : Tile} {t : Layout} {v : State}

theorem branch (f : Box c t) (i : ℕ) :
    Box (c.child i false) t ∨ Box (c.child i true) t := by
  unfold Tile.child
  by_cases h1 : (i == 1) = true
  · simp only [if_pos h1, WindowCalc.Tile.cut, Bool.false_eq_true, ↓reduceIte]
    rcases le_total t.p (val ((c.p + c.P) / 2)) with h|h
    · exact Or.inl { f with P := h }
    exact Or.inr { f with p := h }
  simp only [if_neg h1]
  by_cases h2 : (i == 2) = true
  · simp only [if_pos h2, WindowCalc.Tile.cut, Bool.false_eq_true, ↓reduceIte]
    rcases le_total t.η (val ((c.e + c.E) / 2)) with h|h
    · exact Or.inl { f with E := h }
    exact Or.inr { f with e := h }
  simp only [if_neg h2]
  by_cases h3 : (i == 3) = true
  · simp only [if_pos h3, WindowCalc.Tile.cut, Bool.false_eq_true, ↓reduceIte]
    rcases le_total t.o (val ((c.u + c.U) / 2)) with h|h
    · exact Or.inl { f with U := h }
    exact Or.inr { f with u := h }
  simp only [if_neg h3]
  by_cases h4 : (i == 4) = true
  · simp only [if_pos h4, WindowCalc.Tile.cut, Bool.false_eq_true, ↓reduceIte]
    rcases le_total t.σ (val ((c.s + c.S) / 2)) with h|h
    · exact Or.inl { f with S := h }
    exact Or.inr { f with s := h }
  simp only [if_neg h4]
  by_cases h5 : (i == 5) = true
  · simp only [if_pos h5, WindowCalc.Tile.cut, Bool.false_eq_true, ↓reduceIte]
    rcases le_total t.X (val ((c.x + c.X) / 2)) with h|h
    · exact Or.inl { f with X := h }
    exact Or.inr { f with x := h }
  simp only [if_neg h5]
  by_cases h6 : (i == 6) = true
  · simp only [if_pos h6, WindowCalc.Tile.cut, Bool.false_eq_true, ↓reduceIte]
    rcases le_total t.I (val ((c.i + c.I) / 2)) with h|h
    · have hh := Dyadic.le.mp (f.i.trans f.I)
      have he : (c.i + c.I) / 2 ≤ c.I := by omega
      exact Or.inl { f with I := h, Iu := (Dyadic.le.mpr he).trans f.Iu }
    exact Or.inr { f with i := h }
  simp only [if_neg h6]
  simp only [WindowCalc.Tile.cut, Bool.false_eq_true, ↓reduceIte]
  rcases le_total t.M (val ((c.m + c.M) / 2)) with h|h
  · exact Or.inl { f with M := h }
  exact Or.inr { f with m := h }

theorem below {x : ℝ} {a : ℕ} (h : val a ≤ x) (hu : x < 1) :
    Nat.blt a scale = true :=
  Nat.blt_eq.mpr (Dyadic.lt.mp ((h.trans_lt hu).trans_eq unit.symm))

theorem positive' {x : ℝ} {a : ℕ} (h : 0 < x) (hu : x ≤ val a) :
    Nat.blt 0 a = true :=
  Nat.blt_eq.mpr (positive.mp (h.trans_le hu))

theorem order (h : Laws t) (f : Fits v t) : ordered v = true := by
  simp only [ordered,Bool.and_eq_true,and_assoc]
  exact ⟨fit f.p f.P,fit f.e f.E,fit f.u f.U,fit f.s f.S,
    fit f.i f.I,fit f.m f.M,fit f.q f.Q,below f.z t.Z1,below f.x t.X1,
    below f.e t.ew,below f.p t.p1,below f.i t.I1,below f.m t.M1,below f.s h.σ1,
    positive' t.sigp f.S,positive' t.Ip f.I,positive' t.pp f.P,positive' t.Xp f.X,
    positive' t.Mp f.M,positive' t.qp f.Q,positive' t.op f.U,positive' t.ep f.E⟩

end SPR.N9.SingleEnclosure
end
