import SPR.N9.FreeCells.Motion
import SPR.N9.FreeCells.Charge

/-!
# Displacement evaluated at the upper endpoint of the shared distance
-/

noncomputable section
namespace SPR.N9.FreeCells
open Dyadic FreeCalc FreeUnit WindowProof
open SingleCalc (pre post sqD sqU rootD rootU)
open SingleEnclosure (left right hi_left hi_right strict strict' below_one nonempty subp positive_one sqL sqH)
open WindowCalc (cap)
open FreeBounds
variable {v : State} {t : FreeUnit.Chart} {f : FreeCalc.Range} {p : Gaps} {a : Axes}

theorem move_rad (h : Fits v t) (r : First f t) (u : Second p t) :
    t.ω ^ 2 ≤ val (divU (post p.kap p.h (f.K - v.x))
      (f.n + mulD p.kap (scale + divD f.k (f.N - v.x)))) := by
  have hn := sub_pos.mpr ((xi_lt t).trans t.kn)
  have hu := addL unit.le (ratio_lower r.k (diff_upper r.N h.x) hn)
  have hd := addL r.n (prod_lower (le_refl (val p.kap)) hu)
  have hp : 0 < val (f.n + mulD p.kap (scale + divD f.k (f.N - v.x))) := by
    rw [sum]
    exact add_pos_of_pos_of_nonneg (plus_pos _) (nn _)
  refine le_trans ((le_div_iff₀ (hp.trans_le hd)).mpr (move_incr u.kap))
    (ratio_upper ?_ hd hp)
  exact prod_upper (prod_upper le_rfl u.h t.Hp.le) (diff_upper r.K h.x)
    (sub_nonneg.mpr (xi_lt t).le)

theorem move_simple (u : Second p t) : t.ω ≤ val (divU p.X (scale + p.X)) := by
  have hh := (le_div_iff₀ (add_pos one_pos t.ξp)).mpr t.ω_cap.le
  refine (hh.trans (upfrac u.X t.ξp.le one_pos)).trans (ratio_upper le_rfl ?_ (plus_pos _))
  rw [sum,unit]

theorem move_upper (h : Fits v t) (r : First f t) (u : Second p t) :
    t.ω ≤ val (axes v f p).omega :=
  upper_lo (move_simple u) (upper_lo ((Real.le_sqrt_of_sq_le (move_rad h r u)).trans
    (SingleEnclosure.rootH le_rfl)) (move_cap u.kap))


end SPR.N9.FreeCells
end
