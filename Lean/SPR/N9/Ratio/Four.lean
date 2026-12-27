import SPR.N9.Ratio.Physical

/-!
# Growth of a corner with four distinct contacts

A single inequality applies in the original box for both orientations.
Neither endpoint of the weak reference has to be normalized.
-/

namespace SPR.N9.Ratio

open Polynomial SPR.General SPR.General.Loss Bands

variable {K : Box 9} {b : ℝ[X]} {a c f g x y : ℝ}

theorem four_cuts (h : Reference K b) (u v : Bool)
    (ha : 0 < a) (hac : a < c) (hcf : c < f) (hfg : f < g)
    (za : (face K b false u v).eval a = 0) (zc : (face K b false u v).eval c = 0)
    (zf : (face K b false u v).eval f = 0) (zg : (face K b false u v).eval g = 0)
    (hx : 0 < x) (hxy : x < y) (px : 0 < (face K b false u v).eval x)
    (py : 0 < (face K b false u v).eval y) :
    let L := 2 * (step x y a + step x y c + step x y f + step x y g)
    L ≤ growth x y (face K b false u v) ∧
      growth x y (face K b false u v) ≤ L + step x y 0 := by
  have hr := quartet hac hcf hfg
  have hp (i : Fin 4) : 0 < ![a,c,f,g] i :=
    ha.trans_le (hr.monotone (Fin.zero_le i))
  have hz (i : Fin 4) : (face K b false u v).eval (![a,c,f,g] i) = 0 := by
    fin_cases i
    · exact za
    · exact zc
    · exact zf
    · exact zg
  have ht := saturated (full_sheet h u v) hr.injective hp hz hx hxy px py
  rw [Fin.sum_univ_four] at ht
  exact ht

end SPR.N9.Ratio

