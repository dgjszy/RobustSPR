import SPR.N9.Limit.Inner

/-!
# No positive contact at a zero of either limiting weak axis
-/

namespace SPR.N9.Limit

noncomputable section

open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound Bands Transport
open Set Filter
open scoped Topology

variable {K : Box 9} {b : ℝ[X]} {d : Pattern}

private theorem simple {n : ℕ} {J : Box n} (h : Reference J b) {x : ℝ} (hx : 0 < x) :
    ((evenAxis b).eval x = 0 → (evenAxis b).derivative.eval x ≠ 0) ∧
    ((oddAxis b).eval x = 0 → (oddAxis b).derivative.eval x ≠ 0) := by
  obtain ⟨e,f,he,hb,hf⟩ := h.factor
  have hd : 1 ≤ f.natDegree := by
    have ha := h.min_degree
    rw [hb] at ha
    have hh := ha.trans natDegree_mul_le
    rw [natDegree_X_pow] at hh
    omega
  have hu (hr : (evenAxis f).eval x = 0) : (evenAxis f).derivative.eval x ≠ 0 := by
    intro hh
    simpa [hh] using residue_odd_even_neg hf hd hx hr
  have hv (hr : (oddAxis f).eval x = 0) : (oddAxis f).derivative.eval x ≠ 0 := by
    intro hh
    simpa [hh] using residue_even_odd_pos hf hd hx hr
  rcases (show e = 0 ∨ e = 1 by omega) with rfl|rfl
  · simpa [hb] using And.intro hu hv
  rw [hb,pow_one,evenAxis_X_mul,oddAxis_X_mul]
  refine ⟨?_,hu⟩
  intro hr
  rw [eval_mul,eval_neg,eval_X] at hr
  have hz := (mul_eq_zero.mp hr).resolve_left (neg_ne_zero.mpr hx.ne')
  simp only [derivative_mul,derivative_neg,derivative_X,eval_add,eval_mul,eval_neg,
    eval_one,eval_X,hz,mul_zero,zero_add]
  exact mul_ne_zero (neg_ne_zero.mpr hx.ne') (hv hz)

private theorem contact_ne {p q F H : ℝ[X]} {x : ℝ} (hx : 0 < x)
    (hs : p.eval x = 0 → p.derivative.eval x ≠ 0)
    (hf : ∀ t, 0 ≤ t → 0 ≤ (q + p * F).eval t)
    (hh : ∀ t, 0 ≤ t → 0 ≤ (q + p * H).eval t)
    (hz : (q + p * F).eval x = 0 ∨ (q + p * H).eval x = 0)
    (he : F.eval x < H.eval x) : p.eval x ≠ 0 := by
  intro hp
  simp only [eval_add,eval_mul,hp,zero_mul,add_zero,or_self] at hz
  have h (r : ℝ[X]) (hr : ∀ t, 0 ≤ t → 0 ≤ (q + p * r).eval t) :
      q.derivative.eval x + p.derivative.eval x * r.eval x = 0 := by
    have hm : IsLocalMin (fun t ↦ (q + p * r).eval t) x := by
      filter_upwards [Ioi_mem_nhds hx] with t ht
      rw [eval_add,eval_mul,hz,hp,zero_mul,add_zero]
      exact hr t (le_of_lt ht)
    have hi := hm.hasDerivAt_eq_zero ((q + p * r).hasDerivAt x)
    simpa [derivative_mul,hp] using hi
  apply mul_ne_zero (hs hp) (sub_ne_zero.mpr he.ne)
  linarith only [h F hf,h H hh]

namespace Run

variable (u : Run K b)

theorem axis_ne {x : ℝ} (hx : 0 < x) {e o : Bool} (hz : (u.S e o).eval x = 0) :
    (evenAxis u.weak).eval x ≠ 0 ∧ (oddAxis u.weak).eval x ≠ 0 := by
  have hs := simple u.ref hx
  constructor
  · have h (v : Bool) : X * oddAxis u.weak * u.A true o + evenAxis u.weak * u.A false v =
        u.S v o := add_comm _ _
    refine contact_ne (q := X * oddAxis u.weak * u.A true o) hx hs.1 ?_ ?_ ?_
      (u.margin false hx.le)
    · rw [h]; exact u.nonneg_S _ _
    · rw [h]; exact u.nonneg_S _ _
    rw [h,h]
    cases e <;> simp [hz]
  have h (v : Bool) : evenAxis u.weak * u.A false e + oddAxis u.weak * (X * u.A true v) =
      u.S e v := by unfold S spectrum; ring
  have hm : (X * u.A true false).eval x < (X * u.A true true).eval x := by
    rw [eval_mul,eval_mul,eval_X]
    exact mul_lt_mul_of_pos_left (u.margin true hx.le) hx
  refine contact_ne (q := evenAxis u.weak * u.A false e) hx hs.2 ?_ ?_ ?_ hm
  · rw [h]; exact u.nonneg_S _ _
  · rw [h]; exact u.nonneg_S _ _
  rw [h,h]
  cases o <;> simp [hz]

end Run

end
end SPR.N9.Limit

