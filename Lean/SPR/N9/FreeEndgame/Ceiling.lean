import SPR.N9.FreeEndgame.Roof

/-!
# A safe upper bound on the retained share even when the denominator vanishes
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

variable {F B L W : ℕ}

theorem cap_of_limit (hw : t.w ≤ val W)
    (hh : (1 + t.gain) * val F + (1 + t.gain * (1 - t.w)) * val B < val L) :
    t.r ≤ val (cap (L - (F + B)) (L - mulU W B)) := by
  have hp := sub_pos.mpr t.ro
  have h₁ := mul_nonneg t.gain_pos.le (nn F)
  have h₂ := mul_nonneg (mul_pos t.gain_pos (sub_pos.mpr t.wo)).le (nn B)
  have hs : val F + val B ≤ val L := by linarith only [hh,h₁,h₂]
  have he := mul_lt_mul_of_pos_left hh hp
  rw [t.gain_eq] at he
  have hb : val F + (1 - t.r * t.w) * val B < (1 - t.r) * val L := by
    refine lt_of_eq_of_lt ?_ he
    field_simp
    ring
  apply guarded t.ro.le
  rw [Dyadic.sub,Dyadic.sub,sum,max_eq_right (sub_nonneg.mpr hs),
    mul_max_of_nonneg _ _ t.rp.le,mul_zero]
  apply max_le (sub_nonneg.mpr hs)
  have hc := mul_le_mul_of_nonneg_left (prod_upper hw le_rfl (nn B)) t.rp.le
  linarith only [hb,hc]

theorem first_charge {x : ℕ} (h : val x ≤ t.floor) (r : First f t) :
    val (mulD x (scale - f.W)) ≤ t.floor * (1 - t.w) :=
  prod_lower h (diff_lower unit.le r.W t.wo.le)

theorem limit_use (hw : t.w ≤ val W)
    (hf : val F ≤ t.floor * (1 - t.w))
    (hb : val B ≤ t.reduced * t.bonus * (1 - t.m * t.R))
    (hl : t.burden < val L) :
    t.r ≤ val (cap (L - (F + B)) (L - mulU W B)) := by
  have hh := add_le_add (mul_le_mul_of_nonneg_left hf (add_pos one_pos t.gain_pos).le)
    (mul_le_mul_of_nonneg_left hb t.charge_pos.le)
  apply cap_of_limit hw
  refine hh.trans_lt (lt_of_eq_of_lt ?_ hl)
  rw [FreeUnit.Chart.burden,FreeUnit.Chart.paid]
  ring


end SPR.N9.FreeEndgame
end
