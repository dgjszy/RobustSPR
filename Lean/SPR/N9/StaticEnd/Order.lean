import SPR.N9.StaticEnd.Nine
import SPR.N9.FreePin.Layout
import SPR.N9.Pole44.Chart

/-!
# Recovering the ordered nine marks from either static layout

Neighbouring cells are separated by a weak root. A lower and an
upper mark in the same cell are separated by a true root selected
by that cell.
-/
namespace SPR.N9.StaticEnd
noncomputable section
open Shift Bands
variable {D : Data}

theorem separated {i j : ℕ} {u v : Bool} (a : Pin D i u) (b : Pin D j v)
    (hi : 2 ≤ j) (ho : i < j) (hj : j ≤ 8) : a.t < b.t :=
  (a.right j ho hj).trans (b.left j hi le_rfl)

theorem same {i : ℕ} (a : Pin D i false) (b : Pin D i true) (e : Bool) (k : Fin 4)
    (h : level e k = i) (hi : 1 ≤ i) : a.t < b.t := by
  apply (a.before e (choice e i) k rfl _).trans (b.after e (choice e i) k rfl _)
  all_goals simp only [h, Bool.false_eq_true, ↓reduceIte]; omega

def exactNine (D : Data) (t : Fin 9 → ℝ) :=
  StrictMono t ∧ ∀ k : Fin 9, Mark D (decide (k.val % 2 = 0)) (t k)

theorem nine_of_marks {a b c d e f g h i : ℝ}
    (ha : Mark D true a) (hb : Mark D false b) (hc : Mark D true c)
    (hd : Mark D false d) (he : Mark D true e) (hf : Mark D false f)
    (hg : Mark D true g) (hh : Mark D false h) (hi : Mark D true i)
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e)
    (hef : e < f) (hfg : f < g) (hgh : g < h) (hhi : h < i) :
    exactNine D ![a,b,c,d,e,f,g,h,i] := by
  constructor
  · apply Fin.strictMono_iff_lt_succ.mpr
    intro j
    fin_cases j
    · exact hab
    · exact hbc
    · exact hcd
    · exact hde
    · exact hef
    · exact hfg
    · exact hgh
    · exact hhi
  intro j
  fin_cases j
  · exact ha
  · exact hb
  · exact hc
  · exact hd
  · exact he
  · exact hf
  · exact hg
  · exact hh
  · exact hi

def singleNodes (C : Pole44.Chart) : Fin 9 → ℝ :=
  ![C.one.t,C.two.t,C.twoH.t,C.three.t,C.four.t,C.five.t,C.fiveH.t,C.penult.t,C.sevenH.t]

theorem single_at (C : Pole44.Chart) (hs : C.row = 6) :
    exactNine C.D (singleNodes C) := by
  refine nine_of_marks (source C.one (by decide) (by decide))
    (source C.two (by decide) (by decide)) (source C.twoH (by decide) (by decide))
    (source C.three (by decide) (by decide)) (source C.four (by decide) (by decide))
    (source C.five (by decide) (by decide)) (source C.fiveH (by decide) (by decide))
    (source C.penult (by omega) C.rowMax) (source C.sevenH (by decide) (by decide))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact separated C.one C.two (by decide) (by decide) (by decide)
  · exact same C.two C.twoH true 0 rfl (by decide)
  · exact separated C.twoH C.three (by decide) (by decide) (by decide)
  · exact separated C.three C.four (by decide) (by decide) (by decide)
  · exact separated C.four C.five (by decide) (by decide) (by decide)
  · exact same C.five C.fiveH false 2 rfl (by decide)
  · exact separated C.fiveH C.penult (by omega) (by omega) (by omega)
  · exact separated C.penult C.sevenH (by decide) (by omega) (by decide)

theorem single (C : Pole44.Chart) (hs : C.row = 6) : Nine C.D :=
  ⟨singleNodes C,single_at C hs⟩

def freeNodes (M : FreePin.Layout) : Fin 9 → ℝ :=
  ![M.first.t,M.low.t,M.high.t,M.four.t,M.fourH.t,M.five.t,M.six.t,M.seven.t,M.sevenH.t]

theorem free_at (M : FreePin.Layout) : exactNine M.D (freeNodes M) := by
  refine nine_of_marks (source M.first (by decide) (by decide))
    (source M.low (by decide) (by decide)) (source M.high (by decide) (by decide))
    (source M.four (by decide) (by decide)) (source M.fourH (by decide) (by decide))
    (source M.five (by decide) (by decide)) (source M.six (by decide) (by decide))
    (source M.seven (by decide) (by decide)) (source M.sevenH (by decide) (by decide))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact separated M.first M.low (by decide) (by decide) (by decide)
  · exact same M.low M.high true 0 rfl (by decide)
  · exact separated M.high M.four (by decide) (by decide) (by decide)
  · exact same M.four M.fourH true 1 rfl (by decide)
  · exact separated M.fourH M.five (by decide) (by decide) (by decide)
  · exact separated M.five M.six (by decide) (by decide) (by decide)
  · exact separated M.six M.seven (by decide) (by decide) (by decide)
  · exact same M.seven M.sevenH false 3 rfl (by decide)

theorem free (M : FreePin.Layout) : Nine M.D := ⟨freeNodes M,free_at M⟩

end
end SPR.N9.StaticEnd
