import SPR.N9.WindowCalc.Trace
import SPR.N9.LowWindow.Physical

/-!
# The real domain of a subdivision

The five intervals have strict lower and weak upper faces. A root on
a split lies in the left child, with no restriction on the box widths.
-/

noncomputable section
namespace SPR.N9.WindowProof
open WindowCalc Dyadic
open LowWindow (Laws)

/-- Only upper constraints needed by the arithmetic are stored. -/
structure Fits (c : Tile) (v : LowWindow.Chart) : Prop where
  p : val c.p < v.P
  P : v.P ≤ val c.P
  r : val c.r < v.R
  R : v.R ≤ val c.R
  e : val c.e < v.e
  E : v.e ≤ val c.E
  x : val c.x < v.x
  X : v.x ≤ val c.X
  y : val c.y < v.y
  Y : v.y ≤ val c.Y
  Pu : val c.P ≤ 1
  Xu : val c.X ≤ 1

variable {c : Tile} {v : LowWindow.Chart}

theorem origin (h : Laws v) : Fits start v := by
  have hr : v.R ≤ 1 / 2 := by linarith only [v.RP, v.total]
  constructor <;> simp only [start,unit,zero]
  · exact v.Pp
  · exact v.Pu.le
  · exact v.Rp
  · convert hr using 1
    norm_num [val,scale]
  · exact v.ep
  · exact v.eu.le
  · exact v.xp
  · exact v.xu.le
  · exact v.yp
  · convert h.high.extent.le using 1
    norm_num [val,scale]
  all_goals exact le_rfl

theorem branch (f : Fits c v) (i : ℕ) :
    Fits (c.child i false) v ∨ Fits (c.child i true) v := by
  unfold Tile.child
  by_cases h₁ : (i == 1) = true
  · simp only [if_pos h₁, Tile.cut, Bool.false_eq_true, ↓reduceIte]
    rcases le_or_gt v.P (val ((c.p + c.P) / 2)) with h|h
    · have hh := Dyadic.lt.mp (f.p.trans_le f.P)
      have he : (c.p + c.P) / 2 ≤ c.P := by omega
      exact Or.inl { f with P := h, Pu := (Dyadic.le.mpr he).trans f.Pu }
    exact Or.inr { f with p := h }
  simp only [if_neg h₁]
  by_cases h₂ : (i == 2) = true
  · simp only [if_pos h₂, Tile.cut, Bool.false_eq_true, ↓reduceIte]
    rcases le_or_gt v.R (val ((c.r + c.R) / 2)) with h|h
    · exact Or.inl { f with R := h }
    exact Or.inr { f with r := h }
  simp only [if_neg h₂]
  by_cases h₃ : (i == 3) = true
  · simp only [if_pos h₃, Tile.cut, Bool.false_eq_true, ↓reduceIte]
    rcases le_or_gt v.e (val ((c.e + c.E) / 2)) with h|h
    · exact Or.inl { f with E := h }
    exact Or.inr { f with e := h }
  simp only [if_neg h₃]
  by_cases h₄ : (i == 4) = true
  · simp only [if_pos h₄, Tile.cut, Bool.false_eq_true, ↓reduceIte]
    rcases le_or_gt v.x (val ((c.x + c.X) / 2)) with h|h
    · have hh := Dyadic.lt.mp (f.x.trans_le f.X)
      have he : (c.x + c.X) / 2 ≤ c.X := by omega
      exact Or.inl { f with X := h, Xu := (Dyadic.le.mpr he).trans f.Xu }
    exact Or.inr { f with x := h }
  simp only [if_neg h₄, Tile.cut, Bool.false_eq_true, ↓reduceIte]
  rcases le_or_gt v.y (val ((c.y + c.Y) / 2)) with h|h
  · exact Or.inl { f with Y := h }
  exact Or.inr { f with y := h }

theorem Fits.ordered (f : Fits c v) : c.ordered = true := by
  simp only [Tile.ordered,Bool.and_eq_true,Nat.blt_eq]
  exact ⟨⟨Dyadic.lt.mp (f.r.trans_le f.R),Dyadic.lt.mp (f.p.trans_le f.P)⟩,
    Dyadic.lt.mp (f.e.trans_le f.E)⟩

/-- Extract a possible leaf if all visited real points pass the necessary test. -/
theorem obstruct {t : Tile} (b : Blocked t) (f : Fits t v)
    (pass : ∀ a, Fits a v → possible a = true) : False := by
  induction b with
  | leaf h => exact Bool.false_ne_true (h.symm.trans (pass _ f))
  | branch i _ _ hl hr => exact (branch f i).elim hl hr

end SPR.N9.WindowProof
end
