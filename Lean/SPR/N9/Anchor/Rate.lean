import SPR.N9.Anchor.Square
import SPR.N8.Fourth.Contact

/-!
# The sole derivative identity, at the third physical node
-/

namespace SPR.N9.Anchor

noncomputable section

open Polynomial Bands Ratio Normal

namespace Frame

variable (L : Frame)

open SPR.N8.Fourth Filter Topology

private theorem P_rate :
    Rate L.b (fun t ↦ L.P.eval t)
      (1 / (L.b - L.r) + 1 / (L.b - L.s) + 1 / (L.b - L.h) + 1 / (L.b - L.l)) := by
  have he (t : ℝ) : L.P.eval t = L.P.coeff 4 * ((L.r - t) * (L.s - t) * (L.h - t) * (L.l - t)) := by
    rw [L.valid.weak_eval]
    change _*((t - L.r) * (t - L.s) * (t - L.h) * (t - L.l)) = _
    ring
  simp_rw [he]
  simpa only [zero_add] using (Rate.constant (L.P.coeff 4)).mul
    ((((Rate.linear L.rb.ne').mul (Rate.linear L.bs.ne)).mul (Rate.linear L.bh.ne)).mul
      (Rate.linear L.bl.ne))

private theorem Q_rate :
    ∃ k : ℝ, 0 ≤ k ∧ Rate L.b (fun t ↦ L.Q.eval t)
      (k + 2 * (1 / (L.b - L.u) + 1 / (L.b - L.v) + 1 / (L.b - L.p) + 1 / (L.b - L.q))) := by
  obtain ⟨c,d,hc,_,he⟩ := L.square
  have hp := L.Qbp
  rw [he] at hp
  have h := pos_of_mul_pos_left hp (sq_nonneg _)
  have hc' : Rate L.b (fun t ↦ c * t + d) (c / (c * L.b + d)) := by
    unfold Rate
    rw [mul_div_cancel₀ _ h.ne']
    simpa only [mul_one] using ((hasDerivAt_id' L.b).const_mul c).add_const d
  refine ⟨_,div_nonneg hc h.le,?_⟩
  simp_rw [he]
  exact hc'.mul ((((Rate.linear L.bu.ne).mul (Rate.linear L.bv.ne)).mul
    (Rate.linear L.bp.ne)).mul (Rate.linear L.bq.ne)).square

theorem relative :
    2 * (1 / (L.b - L.u) + 1 / (L.b - L.v) + 1 / (L.b - L.p) + 1 / (L.b - L.q)) ≤
      1 / (L.b - L.r) + 1 / (L.b - L.s) + 1 / (L.b - L.h) + 1 / (L.b - L.l) +
        L.E.derivative.eval L.b / L.E.eval L.b := by
  obtain ⟨k,hk,hq⟩ := L.Q_rate
  have hw : Rate L.b (fun t ↦ L.E.eval t) (L.E.derivative.eval L.b / L.E.eval L.b) := by
    unfold Rate
    rw [mul_div_cancel₀ _ L.Eb.ne']
    exact L.E.hasDerivAt _
  have hz : L.Q.eval L.b + L.P.eval L.b * L.E.eval L.b = 0 := by rw [L.Qb]; ring
  have hm : IsLocalMin (fun t ↦ L.Q.eval t + L.P.eval t * L.E.eval t) L.b := by
    filter_upwards [lt_mem_nhds L.mid.pos] with t ht
    rw [hz]
    convert (L.valid.sheet true true).nonneg t (le_of_lt ht) using 1
    simp only [Q,P,E,Data.Q,Data.W,eval_add,eval_mul,eval_sub]
    ring
  exact le_trans (le_add_of_nonneg_left hk) (hq.equal (L.P_rate.mul hw) hm hz L.Qbp).le

end Frame

end
end SPR.N9.Anchor

