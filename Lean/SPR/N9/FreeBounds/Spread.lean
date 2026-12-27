import SPR.N9.FreeBounds.Third
import SPR.N9.FreeBounds.Mono

/-!
# After directed rounding the coefficient denominator is still strictly positive
-/

noncomputable section
namespace SPR.N9.FreeBounds
open Dyadic FreeCalc FreeUnit WindowProof
open SingleCalc (pre post sqD sqU rootD rootU)
open SingleEnclosure (left right hi_left hi_right strict strict' below_one nonempty subp positive_one sqL sqH)
open WindowCalc (cap)

variable {v : State} {t : FreeUnit.Chart} {f : FreeCalc.Range}

theorem square_pos {a : ℕ} (h : 1 / 4 ≤ val a) : 0 < val (sqD a) := by
  have hd : val (scale / 4) ≤ val a := (by norm_num [val,scale] : val (scale / 4) = 1 / 4).le.trans h
  have he := Dyadic.le.mp hd
  have hs : 0 < (scale / 4) * (scale / 4) / scale := by decide
  exact positive.mpr (hs.trans_le (Nat.div_le_div_right (Nat.mul_le_mul he he)))

theorem spread_pos (v : State) (r : First f t) : 0 < val (gaps v f).ds := by
  have hp := square_pos (third_quarter v r)
  exact hp.trans_le (Dyadic.le.mpr ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))

theorem coeff_up (h : Fits v t) (r : First f t) :
    t.coeff ≤ val (divU (scale + v.Q + (gaps v f).AA + v.x) (gaps v f).ds) := by
  have hm := coeff_anti ((by norm_num : (0:ℝ)<1 / 4).trans_le (third_quarter v r))
    (lower_third h r) (nn _) h.x t.qp.le (t.q_eq.trans_le (addU unit.ge h.Q))
  refine hm.trans (ratio_upper ?_ ?_ (spread_pos v r))
  · exact addU (addU le_rfl le_rfl) le_rfl
  · exact addL (addL (sqL le_rfl) (prod_lower le_rfl le_rfl)) (sqL le_rfl)

theorem spread_upper (h : Fits v t) (r : First f t) :
    1 + t.H * t.coeff ≤ val (gaps v f).spread := by
  have hp : 0 < t.coeff := div_pos (add_pos (add_pos t.qp t.Ap) t.ξp) t.Pₐp
  exact addU unit.ge (prod_upper (h_upper h r) (coeff_up h r) hp.le)

theorem lower_s (h : Fits v t) (r : First f t) :
    val (gaps v f).s ≤ t.S := by
  have hp : 0 < t.coeff := div_pos (add_pos (add_pos t.qp t.Ap) t.ξp) t.Pₐp
  have hb := prod_upper r.M (spread_upper h r) (add_pos one_pos (mul_pos t.Hp hp)).le
  refine lower_hi (lower_hi h.s (r.t0.trans t.ts.le)) ?_
  have he := lower_of_pair (diff_lower unit.le r.D t.Do.le) hb
    (mul_pos t.mp (add_pos one_pos (mul_pos t.Hp hp))).le
  exact he.trans ((div_le_iff₀ (add_pos (sub_pos.mpr t.Do)
    (mul_pos t.mp (add_pos one_pos (mul_pos t.Hp hp))))).mpr t.S_min.le)


end SPR.N9.FreeBounds
end
