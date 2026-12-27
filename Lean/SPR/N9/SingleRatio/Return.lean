import SPR.N9.SingleRatio.Margins

/-!
# Use the bound on the total cost to tighten four coordinates
-/

noncomputable section
namespace SPR.N9.SingleRatio
open SingleScale SingleCalc Dyadic WindowProof SingleBill
variable {t : Layout} {x T m a p z c P Q G cost : ℕ}

theorem cost_le (t : Layout) : unitCost t ≤ t.xFee := by
  rw [Layout.xFee,Layout.paid,le_div_iff₀ (sub_pos.mpr t.XV)]
  exact mul_le_mul_of_nonneg_left (sub_le_sub (t.VT.trans t.TI).le le_rfl)
    (mul_pos t.premium_pos t.weight_pos).le

theorem return_I (u : Budget t) (hx : val x ≤ t.X) (ht : t.T ≤ val T)
    (hm : t.μ ≤ val m) (hp : val p ≤ unitCost t) (hz : val z ≤ t.Z) :
    t.I ≤ val (x + WindowCalc.cap (mulU (T - x) m) (mulD p z)) := by
  rw [sum,← sub_le_iff_le_add']
  apply guarded ((sub_le_self _ (nn x)).trans t.I1.le)
  have hc := (mul_le_mul_of_nonneg_right (cost_le t) t.Zp.le).trans u.late_only.le
  have hi := u.late
  change unitCost t * (t.I - t.X) * t.Z < t.μ * (t.D - t.X) at hi
  have hh := mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hx)
  have hu := (t.DV.trans t.VT).le.trans ht
  refine (mul_le_mul_of_nonneg_left (prod_lower hp hz)
    (sub_nonneg.mpr (hx.trans t.XI.le))).trans ?_
  refine le_trans ?_ (prod_upper (diff_upper hu le_rfl) hm t.mp.le)
  linarith only [hi,hh]

theorem return_M (u : Budget t) (ha : val a ≤ t.xFee) (hm : t.μ ≤ val m) :
    t.M ≤ val (WindowCalc.cap m a) := by
  apply guarded t.M1.le
  refine (mul_le_mul t.MZ.le ha (nn a) t.Zp.le).trans ?_
  rw [mul_comm]
  exact u.late_only.le.trans hm

theorem exchange (t : Layout) : t.μ * t.c = t.s * t.p * t.q := by
  have ha := t.ap
  have he := t.ep
  have hc := t.cp
  unfold Layout.μ Layout.p Layout.q
  field_simp

theorem return_q (hc : val c ≤ t.c) (hf : val cost ≤ t.μ) (hg : t.s ≤ val G)
    (hp : t.p ≤ val P) : val (divD (mulD c cost) (mulU G P)) ≤ t.q := by
  refine down t.qp.le ((prod_lower hc hf).trans ?_)
  rw [mul_comm t.c,exchange,mul_comm _ t.q]
  exact mul_le_mul_of_nonneg_left (prod_upper hg hp t.pp.le) t.qp.le

theorem return_p (hc : val c ≤ t.c) (hf : val cost ≤ t.μ) (hg : t.s ≤ val G)
    (hq : t.q ≤ val Q) : val (divD (mulD c cost) (mulU G Q)) ≤ t.p := by
  refine down t.pp.le ((prod_lower hc hf).trans ?_)
  rw [mul_comm t.c,exchange,mul_comm t.s,mul_assoc]
  exact mul_le_mul_of_nonneg_left (prod_upper hg hq t.qp.le) t.pp.le

end SPR.N9.SingleRatio
end
