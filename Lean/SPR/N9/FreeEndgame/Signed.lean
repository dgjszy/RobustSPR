import SPR.N9.FreeEndgame.Roof

/-!
# Retaining a negative contribution while extending the line to the height bound
-/

noncomputable section
namespace SPR.N9.FreeEndgame
open Dyadic FreeCalc FreeUnit WindowProof
open SingleCalc (pre post sqD sqU rootD rootU)
open SingleEnclosure (left right hi_left hi_right strict strict' below_one nonempty subp positive_one sqL sqH)
open WindowCalc (cap)
open FreeBounds
variable {v : State} {t : FreeUnit.Chart} {f : FreeCalc.Range} {p : Gaps} {a : Axes}
variable {l : Lines}

variable {m n H U : ℕ}

theorem signed_line {x y : ℝ} (h : Fits v t) (u : Second p t)
    (hh : t.L ≤ val H) (hu : y ≤ val U) (he : x ≤ val m - val n) :
    y + x * (t.L - t.S) ≤ val (U + mulU m (H - p.s) - mulD n (scale - v.S)) := by
  have hl := (t.so.trans t.lo).le
  have hp := prod_upper (le_refl (val m)) (diff_upper hh u.s) (sub_nonneg.mpr hl)
  have hn := (prod_lower (le_refl (val n)) (diff_lower unit.le h.S t.so.le)).trans
    (mul_le_mul_of_nonneg_left (sub_le_sub t.lo.le (le_refl t.S)) (nn n))
  refine le_trans ?_ (diff_upper (addU hu hp) hn)
  linarith only [mul_le_mul_of_nonneg_right he (sub_nonneg.mpr hl)]

theorem scaled_line (h : Fits v t) (u : Second p t)
    (hh : t.L ≤ val H) (he : t.adjusted ≤ val m - val n) :
    t.line ≤ val (v.S + mulU m (H - p.s) - mulD n (scale - v.S)) :=
  signed_line h u hh h.S he

theorem divided_line (h : Fits v t) (u : Second p t) (hh : t.L ≤ val H)
    (he : t.adjusted ≤ val m - val n) (hp : 0 < val p.s) :
    1 + t.adjusted / t.S * (t.L - t.S) ≤
      val (scale + mulU (divU m p.s) (H - p.s) - mulD (divD n v.S) (scale - v.S)) := by
  refine signed_line h u hh unit.ge ?_
  refine (div_le_div_of_nonneg_right he t.sp.le).trans ?_
  rw [sub_div]
  exact sub_le_sub (ratio_upper le_rfl u.s hp) (ratio_lower le_rfl h.S t.sp)


end SPR.N9.FreeEndgame
end
