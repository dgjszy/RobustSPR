import SPR.N9.FreeGap.Scale

/-!
# Allow the smaller payment in the large-distance charts
-/

noncomputable section
namespace SPR.N9.FreeGap

open FreeTable
namespace Map
variable (F : Map)

theorem effect {R v : ℝ} (hs : F.B.Strict F.κ) (hr : 0 < R) (hv : v ≤ F.pay R) :
    2 * Real.sqrt (F.P R * F.Q v) < F.W R v := by
  have hn := F.B.np
  have he := F.B.total
  have ha := F.ap
  have hh := F.hp
  have ht : 0 < F.scale R := by unfold scale; positivity
  have hq := F.B.scaled F.kp hs ht (F.w_eq R) (F.pq_eq R)
  have hW : F.W R (F.pay R) ≤ F.W R v := by
    unfold W
    exact sub_le_sub (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (mul_le_mul_of_nonneg_left hv F.rate_pos.le) _)
      (mul_pos (mul_pos hn F.c_pos) F.n_pos).le) le_rfl
  have hP : F.P R * F.Q v ≤ F.P R * F.Q (F.pay R) := by
    unfold P Q
    have hp : 0 < F.K :=
      pos_of_mul_pos_right ((mul_pos F.hp F.B.total).trans_eq F.distance) F.cp.le
    have hy := F.y_pos
    have hE := F.ep
    have hN := F.n_pos
    have hI := F.axis_pos
    have hC := F.c_pos
    gcongr
  exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hP)
    (show (0:ℝ) ≤ 2 by norm_num)).trans_lt (hq.trans_le hW)

theorem exclude {x : ℝ} {q : Zone}
    (hs : F.B.Strict F.κ) (hh : F.H = x + F.μ * (1 - F.b * F.a))
    (hr : F.r = q.r x F.b F.a)
    (hb : q.full → F.b ≤ x)
    (test : Bound q F.C F.b F.m F.a F.z F.B.n F.B.E x F.y F.μ F.κ) : False := by
  have hp := sub_pos.mpr F.a1
  have ht : 0 < q.ratio F.a := by
    unfold Zone.ratio
    split <;> positivity
  have hv : q.adjust x F.b F.a ≤ F.pay (q.ratio F.a) := by
    rw [pay,hr,le_div_iff₀ hp]
    cases q <;> simp only [Zone.adjust,Zone.ratio,Zone.r,Zone.full,if_true,
      Bool.false_eq_true,if_false,reduceCtorEq] at hb ⊢
    · exact le_of_eq (by ring)
    · have h : F.b ≤ x := hb trivial
      linarith only [mul_nonneg (sq_nonneg F.a) (sub_nonneg.mpr h)]
    · exact le_of_eq (by ring)
    · exact le_of_eq (by ring)
  unfold Bound at test
  rw [← hr,← hh, FreeTable.test] at test
  exact (not_lt_of_ge (radical.mp test)) (F.effect hs ht hv)
end Map

end SPR.N9.FreeGap
end
