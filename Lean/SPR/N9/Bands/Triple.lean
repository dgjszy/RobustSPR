import SPR.N9.Bands.Direction
import SPR.N9.Bands.EdgeSigns
import SPR.N9.Bands.Count

/-!
# A reversed pair costs two extra roots inside its band

The first and last signs are those of the true roots. Both intermediate
signs are evaluated with the same physical comparison polynomial.
-/

namespace SPR.N9

open Polynomial SPR.General SPR.General.Loss

noncomputable section

variable {K : Box 9} {b : ℝ[X]} {d : Pattern}

namespace Bands

def lo (hs : K.Stable) (odd : Bool) (k : Fin 4) := root hs odd (early k) k
def hi (hs : K.Stable) (odd : Bool) (k : Fin 4) := root hs odd (!early k) k

theorem lo_pos (hs : K.Stable) (odd : Bool) (k : Fin 4) : 0 < lo hs odd k :=
  root_pos _ _ _ _

theorem lt_hi (h : Reference K b) (odd : Bool) (k : Fin 4) :
    lo h.stable odd k < hi h.stable odd k := band_order h.stable h odd k

theorem hi_lt_lo (hs : K.Stable) (odd : Bool) {i j : Fin 4} (h : i < j) :
    hi hs odd i < lo hs odd j := separate hs odd _ _ h

end Bands

open Bands

namespace Realization

variable (R : Realization K b d)

/-- On a side comparison only reversals with the given opposite label count. -/
theorem side_band (odd v : Bool) (k : Fin 4) :
    Count (side K b odd v) (lo R.ref.stable odd k) (hi R.ref.stable odd k)
      (1 + 2 * (d.extraBand odd v k).toNat) := by
  have hl := side_root R.ref odd v (early k) k
  have hr := side_root R.ref odd v (!early k) k
  cases he : d.extraBand odd v k
  · exact Count.one (lt_hi R.ref odd k) hl hr
  · rw [Pattern.extraBand,Pattern.reversal,Bool.and_eq_true,beq_iff_eq,
      Bool.and_eq_true] at he
    obtain ⟨rfl,hf,hb⟩ := he
    obtain ⟨i,hᵢ⟩ := Hit.obtain_hit hf
    obtain ⟨j,hⱼ⟩ := Hit.obtain_hit hb
    apply Count.three (hᵢ.first R) (hᵢ.order hⱼ R) (hⱼ.last R) hl _ _ hr
    · rw [Bool.not_not]
      exact hᵢ.side_read R
    · exact hⱼ.side_read R

/-- On L every reversed pair counts. -/
theorem joint_band (odd : Bool) (k : Fin 4) :
    Count (joint K b) (lo R.ref.stable odd k) (hi R.ref.stable odd k)
      (1 + 2 * (d.reversal odd k).toNat) := by
  have hl := joint_first R.ref odd k
  cases he : d.reversal odd k
  · apply Count.one (lt_hi R.ref odd k) hl
    simpa using! joint_last R.ref odd k
  · rw [Pattern.reversal,Bool.and_eq_true] at he
    obtain ⟨i,hᵢ⟩ := Hit.obtain_hit he.1
    obtain ⟨j,hⱼ⟩ := Hit.obtain_hit he.2
    apply Count.three (hᵢ.first R) (hᵢ.order hⱼ R) (hⱼ.last R) hl
    · simpa using hᵢ.joint_read R
    · simpa using hⱼ.joint_read R
    · simpa using joint_last R.ref odd k

end Realization
end
end SPR.N9

