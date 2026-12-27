import SPR.N8.Obstruction.SameBox

/-!
# One cubic pair for the two infinity cases

For 01123446 take the original order. For 02234556 reverse the positive
grid and exchange the roles of the axes. The reversed evaluation is
multiplied by the seventh power. No denominator is rescaled separately.
The second width is allowed a genuine fourth degree in either direction.
-/

namespace SPR.N8.Infinity

open Polynomial SPR.General SPR.General.RadiusBound View

noncomputable section

/-- First cubic reference. -/
def G (b : ℝ[X]) (d : Bool) :=
  if d then -((oddAxis b).reflect 3) else evenAxis b

/-- Second cubic reference. -/
def B (b : ℝ[X]) (d : Bool) :=
  if d then -((evenAxis b).reflect 3) else oddAxis b

/-- First pair of actual endpoints, with opposite selectors under reversal. -/
def A (K : Box 8) (d j : Bool) :=
  if d then -((oddEnd K (!j)).reflect 3) else evenEnd K j

/-- Second pair of actual endpoints, including the frequency factor in direct order. -/
def T (K : Box 8) (d i : Bool) :=
  if d then -((evenEnd K (!i)).reflect 4) else X * oddEnd K i

/-- The same reference and the same two pairs of endpoints give four spectra. -/
def sheet (K : Box 8) (b : ℝ[X]) (d j i : Bool) :=
  G b d * A K d j + B b d * T K d i

/-- Exact first width in either order. -/
def Δ (K : Box 8) (d : Bool) : ℝ[X] :=
  if d then (oddWidth K).reflect 3 else evenWidth K

/-- Second width. Its degree-four coefficient is the old constant width
in reverse order. -/
def secondWidth (K : Box 8) (d : Bool) : ℝ[X] :=
  if d then (evenWidth K).reflect 4 else X * oddWidth K

variable {K : Box 8} {b : ℝ[X]} {p q : ℕ}

theorem gaps (K : Box 8) (d : Bool) :
    A K d true - A K d false = Δ K d ∧
    T K d true - T K d false = secondWidth K d := by
  cases d
  · change _ ∧ X * oddEnd K true - X * oddEnd K false = X * oddWidth K
    rw [← mul_sub,oddEnd_gap]
    exact ⟨evenEnd_gap K,rfl⟩
  · simp only [A,Δ,T,secondWidth,↓reduceIte,Bool.not_true,Bool.not_false,neg_sub_neg,
      ← reflect_sub,evenEnd_gap,oddEnd_gap,and_true]

/-- Coefficient nonnegativity and different degree budgets survive the exchange. -/
theorem widths (K : Box 8) (d : Bool) :
    (Δ K d).natDegree ≤ 3 ∧ (secondWidth K d).natDegree ≤ 4 ∧
      ∀ j, 0 ≤ (Δ K d).coeff j ∧ 0 ≤ (secondWidth K d).coeff j := by
  cases d
  · refine ⟨evenWidth_degree K,natDegree_mul_le.trans
      (Nat.add_le_add natDegree_X.le (oddWidth_degree K)),?_⟩
    intro j
    refine ⟨(width_coeff_nonneg K _).1,?_⟩
    change 0 ≤ (X * oddWidth K).coeff j
    cases j with
    | zero => simp
    | succ j => rw [coeff_X_mul]; exact (width_coeff_nonneg K _).2
  · refine ⟨natDegree_reflect_le.trans (max_le le_rfl (oddWidth_degree K)),
      natDegree_reflect_le.trans (max_le le_rfl ((evenWidth_degree K).trans (by decide))),?_⟩
    intro j
    simp only [Δ,secondWidth,↓reduceIte,coeff_reflect]
    exact ⟨(width_coeff_nonneg K _).2,(width_coeff_nonneg K _).1⟩

/-- In the full-width reduction the fourth coefficient is strictly positive. -/
theorem second_top (hw : ∀ j, K.lower j < K.upper j) (d : Bool) :
    0 < (secondWidth K d).coeff 4 := by
  cases d
  · change 0 < (X * oddWidth K).coeff (3+1)
    rw [coeff_X_mul]
    norm_num [oddWidth,coeff_add,coeff_C_mul,coeff_X_pow]
    exact sub_pos.mpr (hw 7)
  · change 0 < ((evenWidth K).reflect 4).coeff 4
    rw [coeff_reflect,revAt_le le_rfl,Nat.sub_self]
    simpa [evenWidth,width] using hw 0

theorem cubics (hb : b.natDegree = 7) (d : Bool) :
    (G b d).natDegree ≤ 3 ∧ (B b d).natDegree ≤ 3 := by
  have he : (evenAxis b).natDegree ≤ 3 := evenAxis_degree_le hb.le
  have ho : (oddAxis b).natDegree ≤ 3 := oddAxis_degree_le hb.le
  cases d
  · exact ⟨he,ho⟩
  · simpa only [G, B, od, ↓reduceIte] using And.intro (od_degree true ho) (od_degree true he)

theorem degree (K : Box 8) (hb : b.natDegree = 7) (d j i : Bool) :
    (sheet K b d j i).natDegree ≤ 7 := by
  have ha : (A K d j).natDegree ≤ 4 := by
    cases d
    · exact (end_degree K _).1
    · simpa only [A, od, ↓reduceIte] using
        (od_degree true (end_degree K (!j)).2).trans (by decide : 3 ≤ 4)
  have ht : (T K d i).natDegree ≤ 4 := by
    cases d
    · exact natDegree_mul_le.trans (Nat.add_le_add natDegree_X.le (end_degree K i).2)
    · simp only [T,↓reduceIte,natDegree_neg]
      exact natDegree_reflect_le.trans (max_le le_rfl (end_degree K _).1)
  exact (natDegree_add_le ..).trans (max_le
    (natDegree_mul_le.trans (Nat.add_le_add (cubics hb d).1 ha))
    (natDegree_mul_le.trans (Nat.add_le_add (cubics hb d).2 ht)))

theorem direct (K : Box 8) (b : ℝ[X]) (j i : Bool) :
    sheet K b false j i = View.spectrum K b false j i := by
  have hs : swap false i = i := by cases i <;> rfl
  simp only [sheet,G,B,A,T,View.spectrum,ev,od,E,H,hs,Bool.false_eq_true,↓reduceIte]
  ring

/-- The endpoint exchange uses the seventh power because the weak degree is seven. -/
theorem reversed (K : Box 8) (hb : b.natDegree = 7) (j i : Bool) {x : ℝ} (hx : 0 < x) :
    (sheet K b true j i).eval x⁻¹ = x⁻¹^7 * (View.spectrum K b false (!i) (!j)).eval x := by
  rw [← direct]
  have he : (evenAxis b).natDegree ≤ 3 := evenAxis_degree_le hb.le
  have ho : (oddAxis b).natDegree ≤ 3 := oddAxis_degree_le hb.le
  simp only [sheet,G,B,A,T,Bool.false_eq_true,↓reduceIte,eval_add,eval_mul,eval_X,eval_neg,
    reflected he hx,reflected ho hx,reflected (end_degree K _).1 hx,
    reflected (end_degree K _).2 hx]
  field_simp
  ring

end
end SPR.N8.Infinity
