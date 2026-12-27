import SPR.N8.Infinity.Heights

/-!
# Cubic signs at the eight infinity contacts

Both parity selectors can be recovered from ordinary coefficients zero
and one in the full-width finite system. At a physical contact the weak
numerator therefore has two strict signs. Reversal exchanges and negates
the two cubics, exactly cancelling the corresponding selector changes.
-/

namespace SPR.N8.Infinity

open Polynomial SPR.General SPR.General.RadiusBound View

noncomputable section

variable {K : Box 8} {b : ℝ[X]} {p q : ℕ} (S : FiniteSystem K b .infinity p q)

private theorem selectors (hw : ∀ j, K.lower j < K.upper j) {e o f g : Bool}
    (h : parityCorner K e o = parityCorner K f g) : e = f ∧ o = g := by
  have hc (j : Fin 8) := congrArg (fun a : ℝ[X] ↦ a.coeff j.val) h
  constructor
  · have h₀ := hc 0
    dsimp only at h₀
    rw [parityCorner_coeff,parityCorner_coeff] at h₀
    cases e <;> cases f
    · rfl
    · exact ((hw 0).ne h₀).elim
    · exact ((hw 0).ne' h₀).elim
    · rfl
  · have h₁ := hc 1
    dsimp only at h₁
    rw [parityCorner_coeff,parityCorner_coeff] at h₁
    cases o <;> cases g
    · rfl
    · exact ((hw 1).ne h₁).elim
    · exact ((hw 1).ne' h₁).elim
    · rfl

include S in
private theorem physical {e o : Bool} {x : ℝ} (hx : 0 < x)
    (hz : (spectrum K b false e o).eval x = 0) :
    Signed e ((evenAxis b).eval x) ∧ Signed o ((oddAxis b).eval x) := by
  have hsq := Real.sq_sqrt hx.le
  have hp := Real.sqrt_pos.mpr hx
  have hc : Segment.pairing (parityCorner K e o) b (Real.sqrt x) = 0 := by
    rw [pairing_axes,hsq,evenAxis_parityCorner,oddAxis_parityCorner]
    have h : spectrum K b false e o =
        evenAxis b * evenEnd K e + X * oddAxis b * oddEnd K o := by cases o <;> rfl
    rw [h,eval_add,eval_mul,eval_mul,eval_mul,eval_X] at hz
    exact hz
  have hd := seven S
  have hb : b ≠ 0 := by intro h; simp [h] at hd
  have ha := parityCorner_mem K e o
  obtain ⟨he,ho⟩ := weak_contact_axis_values_ne_zero S.bands.stable ha hb
    (by omega) (by omega) S.weak ⟨0,rfl,S.full 0⟩ ⟨1,rfl,S.full 1⟩ hp.ne' hc
  have h := eq_contactVertex_of_active_axes S.bands.stable ha S.weak hp.ne' hc he ho
  obtain ⟨hf,hg⟩ := selectors S.full
    (h.trans (contactVertex_eq_parityCorner K b hp he ho))
  rw [← hsq]
  exact ⟨Signed.of_decide he hf.symm,Signed.of_decide ho hg.symm⟩

private theorem turn {u : Bool} {x y : ℝ} (hx : 0 < x) (hy : Signed (!u) y) :
    Signed u (-(x*y)) := by
  have h := Signed.pos_mul hx hy
  cases u
  · exact neg_pos.mpr h
  · exact neg_neg_of_pos h

include S in
/-- Even extra contacts in either orientation force the same strict signs. -/
theorem atContact {d j i : Bool} {x : ℝ} (hx : 0 < x)
    (hz : (sheet K b d j i).eval x = 0) :
    Signed j ((G b d).eval x) ∧ Signed i ((B b d).eval x) := by
  cases d
  · rw [direct] at hz
    exact physical S hx hz
  · have hi := inv_pos.mpr hx
    have hh := reversed K (seven S) j i hi
    rw [inv_inv,hz] at hh
    have hm := physical S hi ((mul_eq_zero.mp hh.symm).resolve_left (pow_pos hx 7).ne')
    have he : (evenAxis b).natDegree ≤ 3 := evenAxis_degree_le (seven S).le
    have ho : (oddAxis b).natDegree ≤ 3 := oddAxis_degree_le (seven S).le
    rw [← inv_inv x]
    simp only [G,B,↓reduceIte,eval_neg,reflected he hi,reflected ho hi]
    exact ⟨turn (pow_pos (inv_pos.mpr hi) _) hm.2,turn (pow_pos (inv_pos.mpr hi) _) hm.1⟩

include S in
/-- At either weak root both choices of each true endpoint give strict positivity. -/
theorem strictAtRoot (d j i : Bool) {x : ℝ} (hx : 0 < x)
    (h : (G b d).eval x = 0 ∨ (B b d).eval x = 0) :
    0 < (sheet K b d j i).eval x := by
  refine lt_of_le_of_ne (nonneg S d j i x hx.le) ?_
  intro hz
  obtain ⟨hu,hv⟩ := atContact S hx hz.symm
  exact h.elim hu.ne_zero hv.ne_zero

/-- Strict signs of the actual weak cubics at all eight ordered positions. -/
theorem axisSigns (r : Fin 8) :
    Signed (first r) ((G b (turnGrid p)).eval (point S r)) ∧
    Signed (second r) ((B b (turnGrid p)).eval (point S r)) :=
  atContact S (point_pos S r) (zero S r)

/-- Signs of the selected quartic at every reading. -/
theorem quarticSigns (r : Fin 8) :
    Signed ((r.val % 2 == 1) != first r)
      ((T K (turnGrid p) (second r)).eval (point S r)) := by
  rw [(readings S r).2]
  exact (signs S r).mul (axisSigns S r).1

/-- A zero of the indicated cubic strictly between two physical readings. -/
def between (P : ℝ[X]) (i j : Fin 8) : Prop :=
  ∃ x ∈ Set.Ioo (point S i) (point S j), P.eval x = 0

/-- Three disjoint open intervals for each cubic. The two last intervals
coincide, so the relative order of the final pair remains a separate issue. -/
theorem cubicRoots :
    let U := G b (turnGrid p)
    let V := B b (turnGrid p)
    between S U 0 1 ∧ between S U 3 4 ∧ between S U 6 7 ∧
    between S V 2 3 ∧ between S V 4 5 ∧ between S V 6 7 := by
  have hu (i j : Fin 8) (h : i < j) (hs : first i ≠ first j) :
      between S (G b (turnGrid p)) i j :=
    exists_root_between (ordered S h) ((axisSigns S i).1.change (axisSigns S j).1 hs)
  have hv (i j : Fin 8) (h : i < j) (hs : second i ≠ second j) :
      between S (B b (turnGrid p)) i j :=
    exists_root_between (ordered S h) ((axisSigns S i).2.change (axisSigns S j).2 hs)
  exact ⟨hu 0 1 (by decide) (by decide), hu 3 4 (by decide) (by decide),
    hu 6 7 (by decide) (by decide), hv 2 3 (by decide) (by decide),
    hv 4 5 (by decide) (by decide), hv 6 7 (by decide) (by decide)⟩

end
end SPR.N8.Infinity
