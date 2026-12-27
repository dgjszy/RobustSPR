import SPR.N9.TripleLine.Read
import SPR.N9.FourValues.Diagonal
import SPR.N9.SixValues.Rows

/-!
# A single pair of normalized columns on the upper triple

The selected positions are the two sides of cell two and the actual
contact of cell six, at either height. The weak blocks are shared by
all rows of the first-loss chart.
-/
namespace SPR.N9.SixValues.Rows
noncomputable section
open Polynomial SPR.General.RadiusBound Shift FourValues TripleLine

variable {D : Data} (R : Rows D)

def triple : Fin 3 → ℝ := ![R.a.t,R.b.t,R.m.t]

theorem ordered : StrictMono R.triple := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  fin_cases i
  · exact R.ab
  · exact R.bw.trans (R.wv.trans (R.vx.trans R.xm))

theorem on_upper (i : Fin 3) :
    0 < R.triple i ∧ (D.Q true true).eval (R.triple i) = 0 ∧
    (D.P true).eval (R.triple i) ≠ 0 ∧ (D.A false true).eval (R.triple i) ≠ 0 := by
  have aux {r : ℕ} {p : Bool} (a : Pin D r p) (e : choice false r = true)
      (o : choice true r = true) :
      0 < a.t ∧ (D.Q true true).eval a.t = 0 ∧
      (D.P true).eval a.t ≠ 0 ∧ (D.A false true).eval a.t ≠ 0 :=
    ⟨a.pos,a.zero _ _ e o,(a.sign true).ne,a.ne R.ok _ _ e⟩
  fin_cases i
  · exact aux R.second rfl rfl
  · exact aux R.third rfl rfl
  · simp only [triple,m]
    cases R.middle with
    | inl a => exact aux a (by decide) (by decide)
    | inr a => exact aux a (by decide) (by decide)

theorem upper_divides :
    square R.triple ∣ D.P true * D.A true true + D.P false * D.A false true := by
  obtain ⟨q,hq,_⟩ := Ratio.Sheet.divide (m := 2) (R.ok.sheet true true)
    R.ordered.injective (fun i => (R.on_upper i).1) (fun i => (R.on_upper i).2.1)
  rw [add_comm]
  exact ⟨q,hq⟩

theorem triple_avoids (j : Fin 4) :
    (nodeProduct R.triple).eval (roots D j) ≠ 0 := by
  rw [eval_nodeProduct]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  apply sub_ne_zero.mpr
  intro he
  apply (R.on_upper i).2.2.1
  rw [← he]
  exact R.ok.hi_roots j

abbrev Lines := Column (D.P true) (D.P false) R.triple

theorem lines : Nonempty R.Lines := by
  have hx : D.P true = Polynomial.C ((D.P true).coeff 4) * nodeProduct (roots D) :=
    Shift.factor R.ok.hi_order.injective R.ok.hi R.ok.hi_roots
  exact column hx R.ok.lead R.ok.lo R.ok.hi_order.injective
    (weights R.ok R.pos) R.triple_avoids

theorem determined (M : R.Lines) :
    TripleLine.Basis R.triple (D.A true true) (D.A false true)
      M.P M.B M.topRight M.bottomRight :=
  M.canonical R.ok.hi R.ok.lo R.ordered.injective
    (fun i => (R.on_upper i).2.2.1) (fun i => (R.on_upper i).2.2.2) R.upper_divides

end
end SPR.N9.SixValues.Rows
