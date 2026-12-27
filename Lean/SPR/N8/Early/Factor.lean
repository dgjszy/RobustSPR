import SPR.General.PairingContacts
import SPR.N8.Early.Residual

/-!
# Extracting the actual squared factors of the upper corner

Each distinct positive zero removes two degrees, including in the
presence of higher multiplicities. The quotient stays nonnegative on
the whole half-axis and positive at zero. Thus the seventh-degree
case with three contacts has a nonnegative affine residual, and four
contacts in degree at most eight leave a positive constant.
-/

namespace SPR.N8.Early

open Polynomial Set Filter SPR.General
open scoped Topology

noncomputable section

/-- Positivity at the physical origin and nonnegativity on the full ray. -/
structure Ray (S : ℝ[X]) : Prop where
  zero : 0 < S.eval 0
  nonneg : ∀ t, 0 ≤ t → 0 ≤ S.eval t

variable {S : ℝ[X]} {a b u v w y : ℝ}

theorem Ray.remove (h : Ray S) (hu : 0 < u) (he : S.eval u = 0) :
    ∃ R : ℝ[X], Ray R ∧ R.natDegree + 2 = S.natDegree ∧
      (∀ t, S.eval t = R.eval t * (u-t)^2) ∧ ∀ t > u, S.eval t = 0 → R.eval t = 0 := by
  obtain ⟨R,hr⟩ := sq_dvd_of_nonnegative_contact hu h.nonneg he
  have hf (t : ℝ) : S.eval t = R.eval t * (u-t)^2 := by
    rw [hr, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
    ring
  have hn (t : ℝ) (ht : 0 ≤ t) (ht' : t ≠ u) : 0 ≤ R.eval t := by
    have hh := h.nonneg t ht
    rw [hf] at hh
    exact nonneg_of_mul_nonneg_left hh (sq_pos_of_ne_zero (sub_ne_zero.mpr ht'.symm))
  have hp : 0 < R.eval 0 := by
    have hh := h.zero
    rw [hf, sub_zero] at hh
    exact pos_of_mul_pos_left hh (sq_nonneg _)
  refine ⟨R, ⟨hp,?_⟩, ?_, hf, ?_⟩
  · intro t ht
    by_cases htu : t = u
    · subst t
      apply ge_of_tendsto (R.continuous.continuousWithinAt (x := u) (s := Ioi u))
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact hn x (hu.trans (show u < x from hx)).le (ne_of_gt hx)
    · exact hn t ht htu
  · have hr₀ : R ≠ 0 := by intro h₀; simp [h₀] at hp
    rw [hr, natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero u)) hr₀, natDegree_pow,
      natDegree_X_sub_C]
    omega
  · intro t ht hz
    rw [hf] at hz
    exact (mul_eq_zero.mp hz).resolve_right (pow_ne_zero 2 (sub_ne_zero.mpr ht.ne))

private theorem Ray.affine_eval (h : Ray S) (hd : S.natDegree ≤ 1) :
    ∃ m d : ℝ, 0 ≤ m ∧ 0 < d ∧ ∀ t, S.eval t = m*t + d := by
  have he (t : ℝ) : S.eval t = S.coeff 1 * t + S.eval 0 := by
    rw [eval_eq_sum_range' (show S.natDegree < 2 by omega), ← coeff_zero_eq_eval_zero]
    simp [Finset.sum_range_succ, add_comm]
  refine ⟨_, _, ?_, h.zero, he⟩
  by_contra! hn
  let x := (S.eval 0 + 1) / (-S.coeff 1)
  have hx : 0 < x := div_pos (add_pos h.zero zero_lt_one) (neg_pos.mpr hn)
  have hh := h.nonneg x hx.le
  rw [he] at hh
  have hl : (-S.coeff 1) * x = S.eval 0 + 1 := mul_div_cancel₀ _ (neg_pos.mpr hn).ne'
  linarith only [hh,hl]

/-- Exactly the late double contact information used by the price proof.
The eighth-degree option needs one additional distinct later zero. -/
def Tail (S : ℝ[X]) (v w : ℝ) : Prop :=
  v < w ∧ S.eval w = 0 ∧ (S.natDegree ≤ 7 ∨
    (S.natDegree ≤ 8 ∧ ∃ y > w, S.eval y = 0))

/-- Produce the normalized residual, with its actual derivative and chord.
The positive constant k is the leading magnitude of the weak odd axis. -/
theorem residual_of_contacts (h : Ray S) (ha : 0 < a) (hab : a < b) (hbu : b < u)
    (huv : u < v) (hu : S.eval u = 0) (hv : S.eval v = 0) (ht : Tail S v w)
    {k : ℝ} (hk : 0 < k) :
    ∃ (g : ℝ → ℝ) (j : ℝ), Residual a b g j ∧
      ∀ t, 0 < t → S.eval t = k*t * g t * (u-t)^2 * (v-t)^2 := by
  obtain ⟨hvw,hw,hd⟩ := ht
  have hu' := ha.trans (hab.trans hbu)
  have hv' := hu'.trans huv
  have hw' := hv'.trans hvw
  have hbw := hbu.trans (huv.trans hvw)
  obtain ⟨U,hU,du,eu,zu⟩ := h.remove hu' hu
  obtain ⟨V,hV,dv,ev,zv⟩ := hU.remove hv' (zu v huv hv)
  obtain ⟨W,hW,dw,ew,zw⟩ := hV.remove hw' (zv w hvw (zu w (huv.trans hvw) hw))
  rcases hd with hd | ⟨hd,y,hwy,hy⟩
  · obtain ⟨m,d,hm,hp,he⟩ := hW.affine_eval (by omega)
    obtain ⟨j,hj⟩ := affine ha hab (div_nonneg hm hk.le) (div_pos hp hk)
    refine ⟨_,_, hj.square hab hbw, fun t ht ↦ ?_⟩
    rw [eu, ev, ew, he]
    field_simp
  · have hy' := zw y hwy (zv y (hvw.trans hwy) (zu y (huv.trans (hvw.trans hwy)) hy))
    obtain ⟨Y,hY,dy,ey,_⟩ := hW.remove (hw'.trans hwy) hy'
    have he (t : ℝ) : Y.eval t = Y.eval 0 := by
      rw [eval_eq_sum_range' (show Y.natDegree < 1 by omega), ← coeff_zero_eq_eval_zero]
      simp
    obtain ⟨j,hj⟩ := affine ha hab (le_refl (0 : ℝ)) (div_pos hY.zero hk)
    refine ⟨_,_, (hj.square hab (hbw.trans hwy)).square hab hbw, fun t ht ↦ ?_⟩
    rw [eu, ev, ew, ey, he]
    field_simp
    ring

end
end SPR.N8.Early
