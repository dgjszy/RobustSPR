import SPR.N9.FreeBounds.Second
import SPR.N9.FreeCalc.Axes

/-!
# An upper enclosure for the charge and a lower enclosure for its reciprocal
-/

noncomputable section
namespace SPR.N9.FreeCells
open Dyadic FreeCalc FreeUnit WindowProof
open SingleCalc (pre post sqD sqU rootD rootU)
open SingleEnclosure (left right hi_left hi_right strict strict' below_one nonempty subp positive_one sqL sqH)
open WindowCalc (cap)
open FreeBounds
variable {v : State} {t : FreeUnit.Chart} {f : FreeCalc.Range} {p : Gaps} {a : Axes}

theorem plus_pos (x : ℕ) : 0 < val (scale + x) := by
  rw [sum,unit]
  exact add_pos_of_pos_of_nonneg one_pos (nn _)

theorem xi_lt (t : FreeUnit.Chart) : t.ξ < t.k :=
  t.ξπ.trans (t.πi.trans (t.io.trans t.ko))

theorem nk_upper (r : First f t) : t.n - t.k ≤ val (mulU (scale - f.m) f.E) := by
  have he : t.n - t.k = (1 - t.m) * t.E := by
    rw [t.n_eq,t.k_eq,sub_mul,t.mE]
    ring
  exact he.trans_le (prod_upper (diff_upper unit.ge r.m) r.E t.Ep.le)

theorem charge_lower (v : State) (r : First f t) (u : Second p t) :
    val (axes v f p).ch ≤ 1 / t.ch := by
  have hp := one_pos.trans t.ch_gt
  have hk : 0 < val f.k := plus_pos _
  have hs := add_pos one_pos (div_pos (sub_pos.mpr t.kn) t.kp)
  change val (if p.kd f == 0 then 0 else
    divD scale (scale + divU p.h f.k + mulU (divU p.h (p.kd f))
      (scale + divU (mulU (scale - f.m) f.E) f.k))) ≤ _
  split
  · rw [zero]
    exact (one_div_pos.mpr hp).le
  rename_i hu
  have hd := positive.mpr (Nat.pos_of_ne_zero (by simpa using hu : p.kd f ≠ 0))
  exact ratio_lower unit.le (addU (addU unit.ge (ratio_upper u.h r.k hk))
    (prod_upper (ratio_upper u.h (diff_lower r.k u.X (xi_lt t).le) hd)
      (addU unit.ge (ratio_upper (nk_upper r) r.k hk)) hs.le)) hp


end SPR.N9.FreeCells
end
