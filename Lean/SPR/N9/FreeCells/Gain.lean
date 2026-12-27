import SPR.N9.FreeCells.Shift

/-!
# Three gain comparisons and the uniform constant
-/

noncomputable section
namespace SPR.N9.FreeCells
open Dyadic FreeCalc FreeUnit WindowProof
open SingleCalc (pre post sqD sqU rootD rootU)
open SingleEnclosure (left right hi_left hi_right strict strict' below_one nonempty subp positive_one sqL sqH)
open WindowCalc (cap)
open FreeBounds
variable {v : State} {t : FreeUnit.Chart} {f : FreeCalc.Range} {p : Gaps} {a : Axes}

theorem gainL (h : Fits v t) (b : Third a t) :
    val (divD (scale + mulD a.omega v.x) (scale + a.omega)) ≤ t.α := by
  have hp := nn a.omega
  have hh := t.ξπ.trans (t.πi.trans t.io)
  have hw := b.omega
  refine (ratio_lower (addL unit.le (prod_lower (le_refl (val a.omega)) h.x))
    (addU unit.ge le_rfl) (add_pos_of_pos_of_nonneg one_pos hp)).trans
    (le_trans ?_ t.gain_odd.le)
  rw [div_le_div_iff₀ (add_pos_of_pos_of_nonneg one_pos hp) (add_pos one_pos t.ωp)]
  linarith only [mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr hh.le)]

theorem gainR {j : Head} (h : Fits v t) (r : First f t) (b : Third a t) (d : Shift j t) :
    val (divD (scale + divD (v.x - (j.etaU + a.omega)) f.I) (scale + a.omega)) ≤ t.α := by
  have hh := sub_clamp t.pp.le h.x (addU d.etaU b.omega)
    (by linarith only [t.odd_eq] : t.ξ - (t.η + t.ω) ≤ t.p₀)
  exact (ratio_lower (addL unit.le (ratio_lower hh r.I t.ip))
    (addU unit.ge b.omega) (add_pos one_pos t.ωp)).trans t.gain_gap.le

theorem gainN (h : Fits v t) (r : First f t) (b : Third a t) :
    val (divD (mulD f.k f.n) (post (scale + v.Q) f.I (scale + a.omega))) ≤ t.α := by
  have hp := add_pos one_pos t.ωp
  have hh := prod_upper (prod_upper (t.q_eq.trans_le (addU unit.ge h.Q)) r.I t.ip.le)
    (addU unit.ge b.omega) hp.le
  refine (ratio_lower (prod_lower r.k r.n) hh (mul_pos (mul_pos t.qp t.ip) hp)).trans ?_
  rw [← div_div]
  exact t.gain_late.le

theorem gain0 (t : FreeUnit.Chart) : val alpha0 ≤ t.α :=
  (by norm_num [val,scale,alpha0] : val alpha0 ≤ 866 / 1000).trans t.gain_const.le

set_option maxRecDepth 4000 in
theorem gain_lower (h : Fits v t) (r : First f t) (u : Second p t) (b : Third a t) :
    val (FreeCalc.head v f p a).alpha ≤ t.α := by
  have hh := lower_hi (lower_hi (gain0 t) (gainL h b))
    (lower_hi (gainR h r b (shifted h r u b)) (gainN h r b))
  exact hh

end SPR.N9.FreeCells
end
