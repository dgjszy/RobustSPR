import SPR.N9.FreeCells.Fourth
import SPR.N9.FreeCalc.Prices

/-!
# Keeping the same length when charging the later mass
-/

noncomputable section
namespace SPR.N9.FreeRates
open Dyadic FreeCalc FreeUnit WindowProof
open SingleCalc (pre post sqD sqU rootD rootU)
open SingleEnclosure (left right hi_left hi_right strict strict' below_one nonempty subp positive_one sqL sqH)
open WindowCalc (cap)
open FreeBounds
variable {v : State} {t : FreeUnit.Chart} {f : FreeCalc.Range} {p : Gaps} {a : Axes}
open FreeCells
variable {j : Head} {y : Prices}

theorem length_pos (t : FreeUnit.Chart) : 0 < t.length := add_pos (add_pos one_pos t.Ap) t.ξp

/-- The sign of the coefficient of the length can change. The independent
room estimate controls it on the side where shortening would be unsafe. -/
theorem mix_length {c r : ℝ} (hc : 0 ≤ c) (hu : c ≤ t.length) (hr : r ≤ t.r₁) :
    c + t.E * (1 + r) ≤ (t.S * c + t.E) * t.mass := by
  have hh := mul_le_mul_of_nonneg_left (add_le_add_right hr 1) t.Ep.le
  rcases le_total (t.S * t.mass) 1 with hm|hm
  · linarith only [t.mass_mix,hh,mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hm)]
  · linarith only [mul_le_mul_of_nonneg_left hm hc,hh,
      mul_le_mul_of_nonneg_left t.mass_room t.Ep.le]

theorem mix_right {c : ℕ} (h : Fits v t) (r : First f t) (b : Third a t)
    (hc : val c ≤ t.length) :
    val (mix c f.E a.rlo v.S) ≤ t.mass := by
  have hh := mix_length (nn c) hc b.rlo
  have hm := (add_le_add_right b.rlo 1).trans t.mass_room
  have he := mul_nonneg (sub_nonneg.mpr r.E) (sub_nonneg.mpr hm)
  apply down t.mass_pos.le
  have ht := addL (le_refl (val c))
    (prod_lower (le_refl (val f.E)) (addL unit.le (le_refl (val a.rlo))))
  have hd := addU (prod_upper h.S le_rfl (nn c)) (le_refl (val f.E))
  refine ht.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hd t.mass_pos.le))
  linarith only [hh,he]

theorem stopE (h : Fits v t) (r : First f t) (u : Second p t) :
    t.E / t.S ≤ val (stop f.E p.s v.Q) := by
  have hh : t.E / t.S ≤ t.Q := by
    rw [div_le_iff₀ t.sp,← t.TQ,mul_comm t.Q]
    exact mul_le_mul_of_nonneg_right t.ts.le t.Qp.le
  exact safe (hh.trans h.Q) ((div_mul_cancel₀ _ t.sp.ne').trans_le r.E) u.s
    (div_pos t.Ep t.sp).le

theorem mix_scaled {c : ℕ} (h : Fits v t) (r : First f t) (u : Second p t) (b : Third a t)
    (hc : val c ≤ t.length) :
    val (divD (c + mulD f.e (scale + a.rlo)) (c + stop f.E p.s v.Q)) ≤ t.S * t.mass := by
  have hp := mul_pos t.sp t.mass_pos
  apply down hp.le
  have hh := mix_length (nn c) hc b.rlo
  have hd := addU (le_refl (val c)) (stopE h r u)
  refine (addL (le_refl (val c)) (prod_lower r.e
    (addL unit.le (le_refl (val a.rlo))))).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_left hd hp.le))
  rw [mul_comm t.S t.mass,mul_assoc t.mass,mul_add t.S,mul_div_cancel₀ _ t.sp.ne',mul_comm t.mass]
  exact hh


end SPR.N9.FreeRates
end
