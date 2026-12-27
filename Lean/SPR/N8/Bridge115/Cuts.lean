import SPR.N8.Five.Roots

/-!
# Cancelling two repeated zeros of a continuous identity
-/

namespace SPR.N8.Bridge115

noncomputable section

open Polynomial Five

open Filter Topology

/-- Remove the common factor even at its own zeros. -/
theorem cancel {f g : ℝ → ℝ} {x y : ℝ} (hf : Continuous f) (hg : Continuous g)
    (e : ∀ t, (t - x) * (t - y) * f t = (t - x) * (t - y) * g t) : f = g := by
  funext t
  have h : f =ᶠ[𝓝[>] t] g := by
    have ne (a : ℝ) : ∀ᶠ s in 𝓝[>] t, s ≠ a := by
      rcases lt_or_ge t a with h | h
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h)] with s hs
        exact ne_of_lt hs
      · filter_upwards [self_mem_nhdsWithin] with s hs
        exact ne_of_gt (h.trans_lt hs)
    filter_upwards [ne x, ne y] with s hs ht
    exact mul_left_cancel₀ (mul_ne_zero (sub_ne_zero.mpr hs) (sub_ne_zero.mpr ht)) (e s)
  exact tendsto_nhds_unique_of_eventuallyEq
    (hf.continuousWithinAt (s := Set.Ioi t)) (hg.continuousWithinAt (s := Set.Ioi t)) h

/-- Division by both lower contact factors, with a continuous cofactor. -/
theorem divide {n : ℕ} {c x y : ℝ} {F E R : ℝ → ℝ}
    (h : Form (n + 2) c F) (hc : Continuous E) (hr : Continuous R)
    (hx : E x ≠ 0) (hy : E y ≠ 0) (hxy : x < y)
    (he : ∀ t, E t * F t = (t - x) * (t - y) * R t) :
    ∃ G, Form n c G ∧ (∀ t, F t = (t - x) * (t - y) * G t) ∧ ∀ t, E t * G t = R t := by
  have fx : F x = 0 := (mul_eq_zero.mp (by simpa using he x : E x * F x = 0)).resolve_left hx
  have fy : F y = 0 := (mul_eq_zero.mp (by simpa using he y : E y * F y = 0)).resolve_left hy
  obtain ⟨G, hg, eg⟩ := h.pair fx fy hxy
  refine ⟨G, hg, eg, congrFun (cancel (hc.mul hg.continuous) hr (x := x) (y := y) ?_)⟩
  intro t
  change _ * _ * (E t * G t) = _
  rw [← he, eg]
  ring

/-- A quadratic with opposite sign at the middle of three ordered points
has positive curvature and is strictly positive to the left. -/
theorem bend {F : ℝ → ℝ} {c x y z : ℝ} (h : Form 2 c F) (hxy : x < y) (hyz : y < z)
    (hx : 0 ≤ F x) (hy : F y ≤ 0) (hz : 0 < F z) :
    0 < c ∧ ∀ t, t < x → 0 < F t := by
  obtain ⟨P, hd, rfl, he⟩ := h
  have line (a b d : ℝ) :
      (d - b) * F a + (b - a) * F d - (d - a) * F b =
        P.coeff 2 * ((b - a) * (d - b) * (d - a)) := by
    simp only [he, eval_eq_sum_range' (show P.natDegree < 3 by omega), Finset.sum_range_succ]
    ring
  have hc : 0 < P.coeff 2 := by
    have hh := line x y z
    exact pos_of_mul_pos_left (hh ▸ (show 0 < (z - y) * F x + (y - x) * F z - (z - x) * F y from
      sub_pos.mpr ((mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr (hxy.trans hyz)).le hy).trans_lt
        (add_pos_of_nonneg_of_pos (mul_nonneg (sub_pos.mpr hyz).le hx)
          (mul_pos (sub_pos.mpr hxy) hz))))) (by
            exact (mul_pos (mul_pos (sub_pos.mpr hxy) (sub_pos.mpr hyz))
              (sub_pos.mpr (hxy.trans hyz))).le)
  refine ⟨hc, fun t ht => ?_⟩
  apply pos_of_mul_pos_right _ (sub_pos.mpr hxy).le
  linarith only [line t x y, mul_pos hc (mul_pos (mul_pos (sub_pos.mpr ht)
    (sub_pos.mpr hxy)) (sub_pos.mpr (ht.trans hxy))),
    mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr ht).le hy,
    mul_nonneg (sub_pos.mpr (ht.trans hxy)).le hx]

end
end SPR.N8.Bridge115
