import SPR.N9.FreeGradient.Sixth
import SPR.N9.FreeCalc.Budget

/-!
# A cap and an affine distance from the same pair of terminal positions
-/

noncomputable section
namespace SPR.N9.FreeFees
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
open FreeGradient
variable {H : ℕ} {c : Budget}

def upperJ (a : Axes) (p : Gaps) :=
  lo (lo scale ((5 * scale + 6 * a.T) / 11 + 1)) (cap a.T p.s)

theorem cap_upper (b : Third a t) (u : Second p t) :
    t.cap ≤ val (upperJ a p) := by
  have hp := t.cap_le.trans t.Po.le
  refine upper_lo (upper_lo (hp.trans_eq unit.symm) ?_)
    (t.cap_le.trans (capped t.Po.le b.T u.s t.sp t.tp.le))
  refine le_trans (min_le_right _ _) (le_trans ?_ (cutU 11 _ (by decide)))
  rw [sum,times,times,unit]
  norm_num only [Nat.cast_ofNat]
  linarith only [b.T]

theorem J_upper (b : Third a t) (u : Second p t) :
    t.J ≤ val (upperJ a p) := t.J_cap.le.trans (cap_upper b u)

def dist (v : State) (f : FreeCalc.Range) (a : Axes) :=
  lo (FreeCalc.span v.S f.t) (FreeCalc.span v.S a.T)

theorem span_at {i : ℕ} (h : Fits v t) (hi : val i ≤ 1) :
    val (FreeCalc.span v.S i) ≤ 1 - val i + val i * (1 - t.S) / t.S :=
  addL (diff_lower unit.le le_rfl hi)
    (ratio_lower (prod_lower le_rfl (diff_lower unit.le h.S t.so.le)) h.S t.sp)

theorem span_min (h : Fits v t) (r : First f t) (b : Third a t) :
    val (dist v f a) ≤ t.span := by
  rw [t.span_eq_T]
  rcases le_total 0 ((1 - t.S) / t.S - 1) with hh|hh
  · refine (SingleEnclosure.left _ _).trans ((span_at h (r.t0.trans t.to_one.le)).trans ?_)
    have he := mul_le_mul_of_nonneg_left r.t0 hh
    rw [mul_div_assoc,mul_div_assoc]
    linarith only [he]
  · refine (right _ _).trans ((span_at h b.Tu).trans ?_)
    have he := mul_le_mul_of_nonpos_left b.T hh
    rw [mul_div_assoc,mul_div_assoc]
    linarith only [he]


end SPR.N9.FreeFees
end
