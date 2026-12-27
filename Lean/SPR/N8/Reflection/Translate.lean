import SPR.N8.Reflection.Source
import SPR.N8.Reflection.Low

/-!
# Moving the origin to the first true upper even root

No change to the underlying box or to the contact measures is required.
Taylor translation is applied only to the two low spectra, the cubic
and the ordinary even width. All evaluations are pulled back explicitly.
-/

namespace SPR.N8.Witness.OneEnd

open Polynomial SPR.General SPR.General.RadiusBound View Third

noncomputable section

variable {K : Box 8} {W : Witness K} (R : W.OneEnd false)

/-- The price comparison uses the actual other even endpoint. -/
theorem high_eval (t : ℝ) :
    (R.lowSheet true).eval t + R.polar.eval t * (evenWidth K).eval t =
      (R.sheet false).eval t := by
  simp only [lowSheet,eval_sheet,eval_sub,eval_mul,eval_polar,← evenEnd_gap,oddTerm,
    E,ev,od,Bool.false_eq_true,↓reduceIte,triple]
  ring

/-- The product at a weak odd root has the required zero in the new chart. -/
theorem low_common (o : Bool) (j : Fin 6) (hj : j.val % 2 = 0) :
    let l := W.band false 0 true
    let a := W.band false 2 true
    let b := W.band false 4 true
    let c := W.band false 6 true
    let t := R.root j
    (taylor l (R.lowSheet o)).eval (t-l) =
      (t-l) * (taylor l R.polar).eval (t-l) * ((a-l-(t-l))*(b-l-(t-l))*(c-l-(t-l))) := by
  dsimp only
  have hp := E_zero W.stable false true
  have hn : E K false true ≠ 0 := by intro hz; simp [hz] at hp
  have ht := ((W.even_four false true).top hp (W.band_pos _ _ _)).2.symm.trans
    (evenEnd_top K true)
  rw [taylor_eval,taylor_eval,sub_add_cancel,lowSheet,eval_sub,eval_mul,eval_mul,eval_mul,
    R.odd_zero j hj,zero_mul,mul_zero,zero_sub,(W.even_four false true).factor hn,ht]
  ring

/-- The six relevant positions, already read in physical squared frequency. -/
theorem translated {a b c f s z : ℝ} (i : Fin W.chart.rows)
    (ha : W.band false 0 true < a) (hau : a < R.root 0) (hub : R.root 0 < b)
    (hbA : b < W.band false 2 true) (hAc : W.band false 2 true < c) (hcp : c < R.root 1)
    (hqf : R.root 3 < f) (hfU : f < W.band false 4 true) (hUs : W.band false 4 true < s)
    (hs : s < R.root 4) (hz : R.root 5 < z)
    (za : (R.lowSheet false).eval a = 0) (zb : (R.lowSheet true).eval b = 0)
    (zc : (R.lowSheet true).eval c = 0) (zf : (R.lowSheet false).eval f = 0)
    (zs : (R.lowSheet false).eval s = 0) (zz : (R.sheet false).eval z = 0) : False := by
  let l := W.band false 0 true
  have hl : 0 < l := W.band_pos _ _ _
  have hC : R.root 4 ≤ W.band false 6 true := (W.weak_bracket 6 true _).2 (R.level 4)
  have hd : (taylor l (evenWidth K)).natDegree ≤ 3 := by
    rw [natDegree_taylor]
    exact evenWidth_degree _
  have hc := taylor_nonneg hl.le (p := evenWidth K) (fun k ↦ (width_coeff_nonneg K k).1)
  have hm (o : Bool) : (taylor l (R.lowSheet o)).Monic := by
    rw [Monic,leadingCoeff_taylor]
    exact (R.low_monic o).1
  have hg (o : Bool) : (taylor l (R.lowSheet o)).natDegree = 7 := by
    rw [natDegree_taylor]
    exact (R.low_monic o).2
  have h0 (o : Bool) : 0 < (taylor l (R.lowSheet o)).eval 0 := by
    rw [taylor_eval,zero_add]
    exact R.low_first o i (ha.trans hau)
  have hn (o : Bool) (t : ℝ) (ht : 0 ≤ t) : 0 ≤ (taylor l (R.lowSheet o)).eval t := by
    rw [taylor_eval]
    exact R.low_nonneg o (add_pos_of_nonneg_of_pos ht hl)
  have hs' := hs.trans (R.mono (show (4 : Fin 6) < 5 by decide))
  refine Reflection.of_contacts (P₀ := taylor l R.polar) hd hc
    (sub_pos.mpr ha) (sub_lt_sub_right hau l) (sub_lt_sub_right hub l)
    (sub_lt_sub_right hbA l) (sub_lt_sub_right hAc l) (sub_lt_sub_right hcp l)
    (sub_lt_sub_right (R.mono (show (1 : Fin 6) < 2 by decide)) l)
    (sub_lt_sub_right (R.mono (show (2 : Fin 6) < 3 by decide)) l)
    (sub_lt_sub_right hqf l) (sub_lt_sub_right hfU l) (sub_lt_sub_right hUs l)
    (sub_lt_sub_right hs' l) (sub_lt_sub_right (hs.trans_le hC) l)
    (sub_lt_sub_right hz l) ?_ (hm false) (hg _) (h0 _) (hm true) (hg _) (h0 _)
    (hn _) (hn _) ?_ ?_ ?_ ?_ ?_ (R.low_common false 0 rfl) (R.low_common true 0 rfl)
    (R.low_common false 2 rfl) (R.low_common true 2 rfl) ?_ ?_
  · intro t
    rw [taylor_eval,eval_polar]
    ring
  · rw [taylor_eval,sub_add_cancel]
    exact za
  · rw [taylor_eval,sub_add_cancel]
    exact zf
  · rw [taylor_eval,sub_add_cancel]
    exact zs
  · rw [taylor_eval,sub_add_cancel]
    exact zb
  · rw [taylor_eval,sub_add_cancel]
    exact zc
  · intro t ht
    rw [taylor_eval,taylor_eval,taylor_eval,R.high_eval]
    exact (R.properties false).nonneg _ (add_pos ht hl)
  · rw [taylor_eval,taylor_eval,taylor_eval,sub_add_cancel,R.high_eval]
    exact zz

end
end SPR.N8.Witness.OneEnd
