import SPR.N9.FreeRates.Fifth
import SPR.N9.FreeCalc.Slope

/-!
# Use the same smaller b on both sides of the angle fraction
-/

noncomputable section
namespace SPR.N9.FreeGradient
open Dyadic FreeCalc FreeUnit WindowProof
open SingleCalc (pre post sqD sqU rootD rootU)
open SingleEnclosure (left right hi_left hi_right strict strict' below_one nonempty subp positive_one sqL sqH)
open WindowCalc (cap)
open FreeBounds
variable {v : State} {t : FreeUnit.Chart} {f : FreeCalc.Range} {p : Gaps} {a : Axes}
open FreeCells
variable {j : Head} {y : Prices}
open FreeRates
variable {z : Slope}

def angle (v : State) (f : FreeCalc.Range) (a : Axes) :=
  let skew := divU (mulU f.M f.D) (scale - f.D)
  if Nat.blt f.D scale then
    divD v.b (mulU (scale + mulU a.T (v.b + skew)) (scale + mulU v.S skew))
  else 0

theorem angle_mono (h : Fits v t) :
    val v.b / ((1 + t.T * (val v.b + t.skew)) * (1 + t.S * t.skew)) ≤ t.ell := by
  have hp := nn v.b
  have ht := t.tp
  have hs := t.skew_pos
  have hu := t.sp
  have hb := t.bp
  rw [t.ell_eq,div_le_div_iff₀ (by positivity) (by positivity)]
  have hh := mul_le_mul_of_nonneg_right h.b
    (show 0 ≤ (1 + t.T * t.skew) * (1 + t.S * t.skew) by positivity)
  linarith only [hh]

theorem angle_floor (h : Fits v t) (r : First f t) (b : Third a t) :
    val (angle v f a) ≤ t.ell := by
  unfold angle
  dsimp only
  split
  · rename_i hd
    have hu := subp (Dyadic.lt.mpr (Nat.blt_eq.mp hd))
    have hs := t.skew_eq.trans_le (ratio_upper (prod_upper r.M r.D t.Dp.le)
      (diff_lower unit.le r.D t.Do.le) hu)
    have hl := addU unit.ge (prod_upper b.T (addU (le_refl (val v.b)) hs)
      (add_nonneg (nn _) t.skew_pos.le))
    have hr := addU unit.ge (prod_upper h.S hs t.skew_pos.le)
    have hp := add_pos one_pos (mul_pos t.sp t.skew_pos)
    exact (ratio_lower le_rfl (prod_upper hl hr hp.le)
      (mul_pos (add_pos one_pos (mul_pos t.tp (add_pos_of_nonneg_of_pos
        (nn _) t.skew_pos))) hp)).trans (angle_mono h)
  · exact zero.le.trans t.ell_pos.le


end SPR.N9.FreeGradient
end
