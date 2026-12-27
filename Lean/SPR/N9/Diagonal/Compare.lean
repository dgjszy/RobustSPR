import SPR.N9.Diagonal.Factors

/-!
# Reading the two spectra at the last weak root and the actual high contact
-/

namespace SPR.N9.Diagonal.Layout

open Polynomial Bands Ratio Normal

noncomputable section

variable (L : Layout)


theorem lower_pos : 0 < L.F₀.eval L.z := by
  unfold F₀
  rw [L.valid.edge_eval]
  have ha := sub_pos.mpr (L.α₀u.trans (L.uv.trans (L.vw.trans L.wz)))
  have hb := sub_pos.mpr (L.β₀v.trans (L.vw.trans L.wz))
  have hc := sub_pos.mpr (L.γ₀y.trans L.yz)
  have hd := sub_pos.mpr (L.ζ₀q.trans L.qz)
  exact mul_pos (L.valid.top _ _) (mul_pos (mul_pos (mul_pos ha hb) hc) hd)

theorem first_read :
    L.B / (L.D.P false).coeff 4 * L.net L.z = L.F.eval L.z / L.z^4 := by
  have hh : (L.D.P true).eval L.z = 0 := L.valid.weak true 8 (by decide) (by decide) (by decide)
  rw [L.read_net,Data.Q,eval_add,eval_mul,eval_mul,eval_mul,hh,mul_zero,zero_mul,add_zero]
  exact mul_div_mul_left _ _ (L.weak_pos le_rfl).ne'

theorem last_read (t : Pin L.D 8 false) :
    L.B / (L.D.P false).coeff 4 * L.net t.t = L.E.eval t.t / t.t^4 := by
  have ht : L.z < t.t := t.left 8 (by decide) (by decide)
  have h := t.zero false false (by decide) (by decide)
  have hu : (L.D.Q true false).eval t.t = (L.D.P false).eval t.t * L.E.eval t.t := by
    simp only [Data.Q,E,Data.W,eval_mul,eval_add,eval_sub] at h ⊢
    linarith only [h]
  rw [L.read_net,hu]
  exact mul_div_mul_left _ _ (L.weak_pos ht.le).ne'

theorem width_bound {x : ℝ} (hx : L.z < x) : L.E.eval x / x^4 ≤ L.E.eval L.z / L.z^4 := by
  have hd : L.E.natDegree ≤ 4 :=
    (natDegree_sub_le _ _).trans (max_le (L.valid.edge false true) (L.valid.edge false false))
  have hp := L.pos_z
  have hy := hp.trans hx
  apply (div_le_div_iff₀ (pow_pos hy 4) (pow_pos hp 4)).mpr
  rw [eval_eq_sum_range,eval_eq_sum_range,Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  rw [mul_assoc,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (L.valid.widths false i)
  have hi' : i ≤ 4 := (Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hd
  conv_lhs => rhs; rw [← Nat.add_sub_of_le hi',pow_add]
  conv_rhs => rhs; rw [← Nat.add_sub_of_le hi',pow_add]
  rw [← mul_assoc,← mul_assoc,mul_comm (x^i)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hx.le _) (by positivity)

theorem impossible (t : Pin L.D 8 false) : False := by
  have ht : L.z < t.t := t.left 8 (by decide) (by decide)
  have h := mul_lt_mul_of_pos_left (L.net_lt t) (div_pos L.Bp (L.valid.lead false))
  rw [L.first_read,L.last_read] at h
  have hn : L.E.eval L.z < L.F.eval L.z := by
    rw [E,Data.W,eval_sub]
    exact sub_lt_self _ L.lower_pos
  exact (h.trans_le (L.width_bound ht)).not_ge
    (div_le_div_of_nonneg_right hn.le (pow_pos L.pos_z _).le)

end
end SPR.N9.Diagonal.Layout

