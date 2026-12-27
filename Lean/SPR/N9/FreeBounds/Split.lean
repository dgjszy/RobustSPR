import SPR.N9.FreeBounds.State

/-!
# The initial enclosure and every cut are closed
-/

noncomputable section
namespace SPR.N9.FreeBounds
open Dyadic FreeCalc FreeUnit WindowProof
open SingleCalc (pre post sqD sqU rootD rootU)
open SingleEnclosure (left right hi_left hi_right strict strict' below_one nonempty subp positive_one sqL sqH)
open WindowCalc (cap)

variable {c : Tile} {t : FreeUnit.Chart} {v : State}

theorem halve {a b : ℕ} {x : ℝ} (ha : val a ≤ x) (hb : x ≤ val b) (h : val b ≤ 1) :
    val ((a + b) / 2) ≤ 1 := by
  have he := Dyadic.le.mp (ha.trans hb)
  exact (Dyadic.le.mpr (show (a + b) / 2 ≤ b by omega)).trans h

theorem branch (f : Box c t) (i : ℕ) :
    Box (c.child i false) t ∨ Box (c.child i true) t := by
  unfold Tile.child
  by_cases h1 : (i == 1) = true
  · simp only [if_pos h1, WindowCalc.Tile.cut, Bool.false_eq_true, ↓reduceIte]
    rcases le_total t.Q (val ((c.q + c.Q) / 2)) with h | h
    · exact Or.inl { f with Q := h }
    exact Or.inr { f with q := h }
  simp only [if_neg h1]
  by_cases h2 : (i == 2) = true
  · simp only [if_pos h2, WindowCalc.Tile.cut, Bool.false_eq_true, ↓reduceIte]
    rcases le_total t.T (val ((c.t + c.T) / 2)) with h | h
    · exact Or.inl { f with T := h, Tu := halve f.t0 f.T f.Tu }
    exact Or.inr { f with t0 := h }
  simp only [if_neg h2]
  by_cases h3 : (i == 3) = true
  · simp only [if_pos h3, WindowCalc.Tile.cut, Bool.false_eq_true, ↓reduceIte]
    rcases le_total t.m (val ((c.m + c.M) / 2)) with h | h
    · exact Or.inl { f with M := h, Mu := halve f.m f.M f.Mu }
    exact Or.inr { f with m := h }
  simp only [if_neg h3]
  by_cases h4 : (i == 4) = true
  · simp only [if_pos h4, WindowCalc.Tile.cut, Bool.false_eq_true, ↓reduceIte]
    rcases le_total t.S (val ((c.s + c.S) / 2)) with h | h
    · exact Or.inl { f with S := h, Su := halve f.s f.S f.Su }
    exact Or.inr { f with s := h }
  simp only [if_neg h4]
  by_cases h5 : (i == 5) = true
  · simp only [if_pos h5, WindowCalc.Tile.cut, Bool.false_eq_true, ↓reduceIte]
    rcases le_total t.D (val ((c.d + c.D) / 2)) with h | h
    · exact Or.inl { f with D := h, Du := halve f.d f.D f.Du }
    exact Or.inr { f with d := h }
  simp only [if_neg h5]
  by_cases h6 : (i == 6) = true
  · simp only [if_pos h6, WindowCalc.Tile.cut, Bool.false_eq_true, ↓reduceIte]
    rcases le_total t.ξ (val ((c.x + c.X) / 2)) with h | h
    · exact Or.inl { f with X := h, Xu := halve f.x f.X f.Xu }
    exact Or.inr { f with x := h }
  simp only [if_neg h6]
  simp only [WindowCalc.Tile.cut, Bool.false_eq_true, ↓reduceIte]
  rcases le_total t.b (val ((c.b + c.B) / 2)) with h | h
  · exact Or.inl { f with B := h, Bu := halve f.b f.B f.Bu }
  exact Or.inr { f with b := h }

theorem order (h : Fits v t) : ordered v = true := by
  have hb : t.b < 1 := by linarith only [t.mb,t.Co,t.mp]
  have hx := t.ξπ.trans (t.πi.trans t.io)
  simp only [ordered,Bool.and_eq_true,and_assoc]
  exact ⟨nonempty (t.Qp.trans_le h.Q),nonempty (t.sp.trans_le h.S),
    nonempty (t.tp.trans_le h.T),nonempty (t.mp.trans_le h.M),
    nonempty (t.ξp.trans_le h.X),nonempty (t.bp.trans_le h.B),nonempty (t.Dp.trans_le h.D),
    below_one (h.t0.trans_lt t.to_one),below_one (h.m.trans_lt t.mo),
    below_one (h.s.trans_lt t.so),below_one (h.d.trans_lt t.Do),below_one (h.x.trans_lt hx),
    below_one (h.b.trans_lt hb),strict h.a (t.head.le.trans (by rw [three_eq]; linarith only [t.w_limit]))⟩


end SPR.N9.FreeBounds
end
