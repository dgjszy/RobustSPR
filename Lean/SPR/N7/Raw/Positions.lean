import SPR.N7.Raw.Charts
import SPR.N7.Raw.Word

/-!
# Reading the first six seventh-order contacts on two root charts

The first two contacts use the same even edge as the following two.
The fifth and sixth share their odd edge with the central pair.
These equalities are exact even when the leading interval moves.
-/

namespace SPR.N7.Raw

open General General.Regular

noncomputable section

variable (D : Diagram 7)


/-- The inequalities and physical zeros common to both last cells. -/
structure Positions : Prop where
  ra : (refRoots D).even 0 < D.t 0
  af : D.t 0 < (roots D true true).even 0
  fb : (roots D true true).even 0 < D.t 1
  bc : D.t 1 < (refRoots D).odd 0
  cu : (refRoots D).odd 0 < D.t 2
  uf : D.t 2 < (roots D true true).even 1
  fv : (roots D true true).even 1 < D.t 3
  vr : D.t 3 < (refRoots D).even 1
  ui : D.t 2 < (roots D true true).odd 0
  iv : (roots D true true).odd 0 < D.t 3
  re : (refRoots D).even 1 < D.t 4
  ek : D.t 4 < (roots D true true).odd 1
  kf : (roots D true true).odd 1 < D.t 5
  fc : D.t 5 < (refRoots D).odd 1
  La : (D.spec true false).eval (D.t 0) = 0
  Lb : (D.spec true false).eval (D.t 1) = 0
  Qu : (D.spec true true).eval (D.t 2) = 0
  Qv : (D.spec true true).eval (D.t 3) = 0
  Me : (D.spec false true).eval (D.t 4) = 0
  Mf : (D.spec false true).eval (D.t 5) = 0

theorem positions (W : Word D) : Positions D := by
  have ha : D.rows.source 0 = vertex D.K true false := first_unchanged D (.inl W.a)
  have hb : D.rows.source 1 = vertex D.K true false := first_unchanged D (.inl W.b)
  have hu : D.rows.source 2 = vertex D.K true true := by rw [D.selected, W.u]; rfl
  have hv : D.rows.source 3 = vertex D.K true true := by rw [D.selected, W.v]; rfl
  have he : D.rows.source 4 = vertex D.K false true := by rw [D.selected, W.e]; rfl
  have hf : D.rows.source 5 = vertex D.K false true := by rw [D.selected, W.f]; rfl
  have A := source D 0 ha (physical_down D 0 W.a (by decide))
  have B := source D 1 hb (physical_up D 1 W.b (by decide))
  have U := source D 2 hu (physical_down D 2 W.u (by decide))
  have V := source D 3 hv (physical_up D 3 W.v (by decide))
  have E := source D 4 he (physical_down D 4 W.e (by decide))
  have H := source D 5 hf (physical_up D 5 W.f (by decide))
  have af := (A.even 0).2 (by decide)
  have fb := (B.even 0).1 (by decide)
  have ek := (E.odd 1).2 (by decide)
  have kf := (H.odd 1).1 (by decide)
  rw [even_same D true false true] at af fb
  rw [odd_same D true false true] at ek kf
  exact ⟨((reference D 0 W.a).even 0).1 (by decide), af, fb,
    ((reference D 1 W.b).odd 0).2 (by decide), ((reference D 2 W.u).odd 0).1 (by decide),
    (U.even 1).2 (by decide), (V.even 1).1 (by decide),
    ((reference D 3 W.v).even 1).2 (by decide), (U.odd 0).2 (by decide),
    (V.odd 0).1 (by decide), ((reference D 4 W.e).even 1).1 (by decide), ek, kf,
    ((reference D 5 W.f).odd 1).2 (by decide),
    D.spec_hit 0 ha, D.spec_hit 1 hb, D.spec_hit 2 hu, D.spec_hit 3 hv,
    D.spec_hit 4 he, D.spec_hit 5 hf⟩

/-- In the balanced word, the second low odd root lies strictly in
the same late reference cell as the last two contacts. -/
theorem balanced_tail (W : Word D) (h : D.cell 7 = 4) :
    (refRoots D).odd 1 < (roots D false false).odd 1 ∧
    (roots D false false).odd 1 < (refRoots D).even 2 := by
  have hg : D.rows.source 6 = vertex D.K false false := by rw [D.selected, W.g]; rfl
  have hl : D.rows.source 7 = vertex D.K false false := by rw [D.selected, h]; rfl
  have G := source D 6 hg (physical_down D 6 W.g (by decide))
  have H := source D 7 hl (physical_up D 7 h (by decide))
  exact ⟨(((reference D 6 W.g).odd 1).1 (by decide)).trans ((G.odd 1).2 (by decide)),
    ((H.odd 1).1 (by decide)).trans (((reference D 7 h).even 2).2 (by decide))⟩

/-- In the other word the last contact returns to the first source. -/
theorem late_tail (h : D.cell 7 = 5) :
    (roots D true true).even 2 < D.t 7 ∧ D.t 7 < (refRoots D).odd 2 ∧
    (D.spec true false).eval (D.t 7) = 0 := by
  have hw := first_unchanged D (i := 7) (.inr h)
  have H := source D 7 hw (physical_up D 7 h (by decide))
  have hz := (H.even 2).1 (by decide)
  rw [even_same D true false true] at hz
  exact ⟨hz, ((reference D 7 h).odd 2).2 (by decide), D.spec_hit 7 hw⟩

end
end SPR.N7.Raw
