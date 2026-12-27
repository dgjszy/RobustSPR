import SPR.N8.Recovery.Start

/-!
# A run starting in the first phase cell retains its constant

If the constant vanished then the linear coefficient of the even
axis would be strictly negative. The first positive cell could not
contain any fixed sufficiently small positive test point. Its right
endpoint would thus tend to zero, contradicting divided contact.
-/

namespace SPR.N8.Shift.Run

open Polynomial Filter SPR.General SPR.General.RadiusBound
open scoped Topology

noncomputable section

variable {K : Box 8} (u : Run K)

theorem before_first (h : u.digit 0 = 0) (n : ℕ) {x : ℝ}
    (hx : 0 < x) (hl : x ≤ u.point n 0) :
    0 < (evenAxis (u.s n).weak).eval x := by
  let W := (u.s n).witness
  have hm := (u.live n).all_mem 0
  have hw := (W.rows.physical _ hm).1
  have hg : 2 ≤ (u.s n).weak.natDegree := by
    rcases (weakReference_properties W.stable W.cert).2.1 with hh | hh <;>
      change 2 ≤ (numeratorPoly W.cert.weak).natDegree <;> omega
  have hc := (W.rows.phase_cells W.stable W.failed W.cert W.phase hm).1
  have hc' : phaseCell (W.phase.angle (W.rows.frequency 0)) = 0 :=
    ((u.live n).cells ⟨0,by decide⟩).trans h
  rw [hc'] at hc
  have hu : W.phase.angle (W.rows.frequency 0) < Real.pi/2 := by simpa using hc.2
  have hd : 0 < W.phase.core.natDegree := by
    have he := W.phase.core_degree
    change 2 ≤ (numeratorPoly W.cert.weak).natDegree at hg
    split at he <;> omega
  have hb : Real.sqrt x ≤ W.rows.frequency 0 := (Real.sqrt_le_iff).mpr ⟨hw.le,hl⟩
  have hsq := Real.sqrt_pos.mpr hx
  have hv : 0 ≤ W.phase.angle (Real.sqrt x) :=
    (mul_nonneg (Nat.cast_nonneg _) Real.pi_div_two_pos.le).trans
      (W.phase.angle_bounds hg hsq).1.le
  have ha := (W.phase.angle_strictMono hd).monotone hb
  have hr := (axis_values_of_phase hsq (W.phase.value _)).1
  rw [Real.sq_sqrt hx.le] at hr
  change 0 < (evenAxis (numeratorPoly W.cert.weak)).eval x
  rw [hr]
  exact mul_pos (W.phase.amplitude_pos hsq) (Real.cos_pos_of_mem_Ioo
    ⟨(neg_neg_of_pos Real.pi_div_two_pos).trans_le hv,ha.trans_lt hu⟩)

private theorem negative_near_zero (hz : u.P.eval 0 = 0) :
    ∀ᶠ x in 𝓝[>] (0 : ℝ), u.P.eval x < 0 := by
  have hn : u.P.divX.eval 0 < 0 := by
    rw [← coeff_zero_eq_eval_zero,coeff_divX,P,coeff_evenAxis]
    simpa [mul_comm] using u.first_coeffs.2.1
  have ht := u.P.divX.continuous.continuousWithinAt (x := 0) (s := Set.Ioi 0)
  filter_upwards [ht.eventually (gt_mem_nhds hn),self_mem_nhdsWithin] with x hx hp
  have he := congrArg (Polynomial.eval x) (X_mul_divX_add u.P)
  rw [eval_add,eval_mul,eval_X,eval_C,coeff_zero_eq_eval_zero,hz,add_zero] at he
  exact he ▸ mul_neg_of_pos_of_neg (show 0 < x from hp) (show u.P.divX.eval x < 0 from hx)

/-- Retention of the constant is independent of retention of the top degree. -/
theorem constant_pos (h : u.digit 0 = 0) : 0 < u.P.eval 0 := by
  by_contra! hh
  have hz := le_antisymm hh u.even_constant
  have hx : Tendsto (fun i ↦ u.point i 0) atTop (𝓝 0) := by
    refine tendsto_order.mpr ⟨fun a ha ↦ Eventually.of_forall
      (fun i ↦ ha.trans (u.point_pos i 0)),fun a ha ↦ ?_⟩
    obtain ⟨x,hn,hx,hxa⟩ := ((u.negative_near_zero hz).and
      ((show ∀ᶠ y in 𝓝[>] (0 : ℝ), 0 < y from self_mem_nhdsWithin).and
        (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ha)
        : ∀ᶠ y in 𝓝[>] (0 : ℝ), y < a))).exists
    have ht := u.tend_even (x := fun _ ↦ x) tendsto_const_nhds
    filter_upwards [ht.eventually (gt_mem_nhds hn)] with i hi
    exact lt_trans (lt_of_not_ge fun hl ↦ (u.before_first h i hx hl).not_gt hi) hxa
  have he : u.sideE 0 = false := by rw [sideE,h]; rfl
  exact (u.first_zero he hx).2.not_ge hh

end
end SPR.N8.Shift.Run
