import SPR.N9.Pencil.Attain

/-!
# The true two free rows after all five high factors cancel
-/

namespace SPR.N9.Pencil

noncomputable section

open Split Bands Polynomial
variable {M : Face}

namespace Middle
variable (M : Face) {t : ℝ}

/-- The third positive-side location uses the upper even edge. -/
def third (t : ℝ) : Prop :=
  cost M * left M t * ((E M).i - t) * (k M - t) <
    (t - w M 1) * (w M 3 - t) * (w M 5 - t) *
      (t - (E M).ρ) * (t - (E M).π) * ((E M).γ - t)

/-- The fourth location uses the lower even edge, whose first root is zero. -/
def fourth (t : ℝ) : Prop :=
  cost M * (t - w M 2) * (w M 4 - t) * (t - (H M).ρ) *
      (k M - t) * ((E M).δ - t) * (E M).μ <
    (t - w M 1) * (t - w M 3) * (w M 5 - t) *
      (E M).κ * ((E M).k - t) * ((E M).n - t)

theorem remove_upper (hl : (E M).π < t) (hr : t < (E M).i)
    (ha : w M 2 < t) (hb : t < w M 4) (he : (M.D.Q true true).eval t = 0) :
    third M t := by
  have h := pay M hl hr ha hb he
  unfold third
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr (ltδ M hr)).le
  apply lt_of_mul_lt_mul_right _ (E M).μp.le
  refine h.trans_eq ?_
  rw [right,edge_eval]
  change _ * ((E M).μ * ((t-(E M).ρ)*(t-(E M).π)*(t-(E M).γ)*(t-(E M).δ))) = _
  rw [← neg_sub (E M).γ t,← neg_sub (E M).δ t]
  simp only [mul_neg,neg_mul,neg_neg]
  generalize t-w M 1 = a, w M 3-t = c, w M 5-t = e,
    t-(E M).ρ = r, t-(E M).π = p, (E M).γ-t = y, (E M).δ-t = z
  ring

theorem remove_lower (hl : (E M).π < t) (hr : t < (E M).i)
    (ha : w M 2 < t) (hb : t < w M 4) (he : (M.D.Q false true).eval t = 0) :
    fourth M t := by
  have h := pay M hl hr ha hb he
  have ht := (((E M).a0.trans_lt (E M).ar).trans (E M).rs).trans hl
  unfold fourth
  apply lt_of_mul_lt_mul_right _ (mul_pos ht (sub_pos.mpr hr)).le
  refine lt_of_eq_of_lt ?_ (h.trans_eq ?_)
  · unfold left
    generalize t-w M 2 = b, w M 4-t = d, t-(H M).ρ = r,
      k M-t = j, (E M).i-t = g, (E M).δ-t = z
    ring
  rw [right,edge_eval,M.z0,sub_zero]
  change (t-w M 1) * (w M 3-t) * (w M 5-t) *
    ((E M).κ * (t * (t-(E M).i)*(t-(E M).k)*(t-(E M).n))) = _
  rw [← neg_sub t (w M 3),← neg_sub (E M).i t,← neg_sub (E M).k t,← neg_sub (E M).n t]
  simp only [mul_neg,neg_mul,neg_neg]
  generalize t-w M 1 = a, t-w M 3 = c, w M 5-t = e,
    (E M).i-t = p, (E M).k-t = y, (E M).n-t = z
  ring

theorem both : 0 < inverseMax M ∧ inverseMax M * (17/12) < cost M ∧
    third M (M.t 2) ∧ fourth M (M.t 3) := by
  obtain ⟨ha,hb,hc⟩ := middle M
  exact ⟨inv_pos M,strict_bound M,
    remove_upper M ha (hb.trans hc) (M.left 2 2 (by decide) (by decide))
      (M.right 2 4 (by decide) (by decide)) (M.contact 2),
    remove_lower M (ha.trans hb) hc (M.left 3 2 (by decide) (by decide))
      (M.right 3 4 (by decide) (by decide)) (M.contact 3)⟩

end Middle
end
end SPR.N9.Pencil

