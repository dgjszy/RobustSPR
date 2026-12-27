import SPR.N8.Intersection.Model

/-!
# Monotonicity in the first pole distance
-/

namespace SPR.N8.Intersection

noncomputable section

namespace Model

variable (M : Model)

/-- Intercept loss per unit of the first residue, with the removable
singularity at d = 0 eliminated. -/
def loss (d : ℝ) := 1 / (M.P + d) + (M.P + M.P * M.Q / M.U) / ((M.P + d) * (M.Q + d))

variable {d f : ℝ}

theorem lossPos (hd : 0 < d) : 0 < M.loss d := by
  have hp := M.pp
  have hq := M.qp
  have hu := M.up
  unfold loss
  positivity

theorem lossEq (hd : 0 < d) : 1 - M.a d = d * M.loss d := by
  have hp := M.pp
  have hq := M.qp
  have hu := M.up
  unfold a loss
  field_simp
  ring

theorem aOne (hd : 0 < d) : M.a d < 1 :=
  sub_pos.mp ((M.lossEq hd).symm ▸ mul_pos hd (M.lossPos hd) : 0 < 1 - M.a d)

theorem lossAnti (hd : 0 < d) (he : d ≤ f) : M.loss f ≤ M.loss d := by
  have hp := M.pp
  have hq := M.qp
  have hu := M.up
  have hf := hd.trans_le he
  unfold loss
  gcongr

theorem aAnti (hd : 0 < d) (he : d ≤ f) (hz : f < M.Z) : M.a f ≤ M.a d := by
  have hp := M.pp
  have hq := M.qp
  have hu := M.up
  have hf := hd.trans_le he
  have ht := sub_pos.mpr ((div_lt_one hu).mpr ((he.trans_lt hz).trans_le M.zu))
  unfold a
  gcongr

theorem rxAnti (hd : 0 < d) (he : d ≤ f) (hz : f < M.Z) : M.rx f ≤ M.rx d := by
  have hp := M.gapPos
  have hl := M.lp
  have ht := sub_pos.mpr (he.trans_lt hz)
  unfold rx
  gcongr

theorem rnPos (hd : 0 < d) : 0 < M.rn d :=
  div_pos (mul_pos hd (add_pos M.vp (mul_pos M.νp M.lp))) (add_pos M.lp hd)

theorem rxPos (hz : d < M.Z) (hd : 0 < d) : 0 < M.rx d :=
  div_pos (mul_pos (sub_pos.mpr hz) M.gapPos) (add_pos M.lp hd)

theorem leftPos (hd : 0 < d) (hz : d < M.Z) {r : ℝ} (hr : 0 < r) :
    0 < M.left d r :=
  div_pos (mul_pos (sub_pos.mpr (hz.trans M.ze)) hr) hd

theorem leftMono (hd : 0 < d) (hz : d < M.Z) : Monotone (M.left d) := by
  intro r s h
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (sub_pos.mpr (hz.trans M.ze)).le) hd.le

theorem rightAnti : Antitone M.right := by
  intro r s h
  have he := M.ep
  have hl := M.lp
  unfold right
  gcongr

theorem interceptAnti (hd : 0 < d) (hz : d < M.Z) (hb : M.b < 1) :
    Antitone (M.intercept d) := by
  intro r s h
  exact sub_le_sub (mul_le_mul_of_nonneg_right (M.rightAnti h) (sub_pos.mpr hb).le)
    (mul_le_mul_of_nonneg_right (M.leftMono hd hz h) (sub_pos.mpr (M.aOne hd)).le)

theorem costMono (hd : 0 < d) (hz : d < M.Z) : Monotone (M.cost d) := by
  intro r s h
  exact sub_le_sub (mul_le_mul_of_nonneg_right (M.leftMono hd hz h) (M.ap hd hz).le)
    (mul_le_mul_of_nonneg_right (M.rightAnti h) M.bp.le)

/-- The price rises along the x-bound. Both the required contribution
and the loss per unit decrease, so no secant comparison is needed. -/
theorem priceX (hd : 0 < d) (he : d ≤ f) (hf : f < M.Z) (hb : M.b < 1) :
    M.intercept d (M.rx d) ≤ M.intercept f (M.rx f) := by
  have h := M.rxAnti hd he hf
  have aux (t : ℝ) (ht : 0 < t) :
      M.left t (M.rx t) * (1 - M.a t) = (M.E - t) * M.rx t * M.loss t := by
    rw [left, M.lossEq ht, ← mul_assoc, div_mul_cancel₀ _ ht.ne']
  unfold intercept
  rw [aux _ hd, aux _ (hd.trans_le he)]
  refine sub_le_sub (mul_le_mul_of_nonneg_right (M.rightAnti h) (sub_pos.mpr hb).le) ?_
  have hle := M.lossAnti hd he
  have hp := M.lossPos hd
  have hr := M.rxPos (he.trans_lt hf) hd
  have hr₂ := M.rxPos hf (hd.trans_le he)
  have ht := sub_pos.mpr (he.trans_lt (hf.trans M.ze))
  have hs := M.lossPos (hd.trans_le he)
  gcongr

end Model
end
end SPR.N8.Intersection
