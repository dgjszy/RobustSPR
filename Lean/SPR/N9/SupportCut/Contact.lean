import SPR.N9.SupportCut.Scalar

/-!
# The second fourth - cell contact controls both target heights

Keep the ordinary derivative of the original translated width in both
orientations. The remaining rational function is read only on the gap.
-/
namespace SPR.N9.FreePin.Layout
noncomputable section
open SPR.N8 Polynomial Terminal.Frame

variable (M : Layout)

def shallow :=
  let v := M.fourH.t
  let x := M.five.t
  4 / v + 2 / (x - v) - 1 / ((x - v) + (x - M.D.w 4)) ≤ 1 / (M.D.w 5 - v)

def stripped (t : ℝ) := M.profile t / (M.five.t - t) ^ 2

theorem profile_positive : 0 < M.profile M.fourH.t := by
  rw [M.equal_at M.fourH, tariff]
  exact mul_pos M.lop (mul_pos (sub_pos.mpr (M.fourH.right 5 (by decide) (by decide)))
    (M.width_positive.pos _ M.fourH.pos))

theorem profile_bound (h : M.shallow) :
    let v := M.fourH.t
    let x := M.five.t
    deriv M.profile v ≤ M.profile v * (1 / ((x - v) + (x - M.D.w 4)) - 2 / (x - v)) := by
  let v := M.fourH.t
  let W := M.D.W false
  have hw : 0 < W.eval v := M.width_positive.pos _ M.fourH.pos
  have hs : W.derivative.eval v ≤ W.eval v * (4 / v) := by
    have hc : Middle.slope W v ≤ 4 / v := Interval.cap M.width_positive M.fourH.pos
    rw [Middle.slope, div_le_iff₀ hw, mul_comm] at hc
    exact hc
  have hd : 0 < M.D.w 5 - v := sub_pos.mpr (M.fourH.right 5 (by decide) (by decide))
  dsimp only
  rw [(M.contact_at M.fourH).deriv, M.equal_at M.fourH, tariff, mul_assoc M.lo]
  apply mul_le_mul_of_nonneg_left _ M.lop.le
  apply SupportCut.price hw hd hs
  unfold shallow at h
  dsimp only at h
  unfold v
  linarith only [h]

theorem remove_x :
    let v := M.fourH.t
    let x := M.five.t
    deriv M.profile v = (x - v) ^ 2 * deriv M.stripped v - 2 * (x - v) * M.stripped v := by
  have he := M.contact_at M.fourH
  have hz := sub_pos.mpr M.order_vx
  have hm := ((hasDerivAt_id' M.fourH.t).const_sub M.five.t).pow 2
  have hh := he.div hm (sq_pos_of_pos hz).ne'
  dsimp only
  unfold stripped
  have hb := hh.deriv
  simp only [Pi.div_def, Pi.pow_def] at hb
  rw [hb, he.deriv]
  field_simp
  ring

/-- Direct comparison using the actual slope of the spectrum. -/
def tilted :=
  let v := M.fourH.t
  let x := M.five.t
  3 * (M.D.w 5 - v) ≤ v ∧
    deriv M.profile v ≤ M.profile v * (1 / ((x - v) + (x - M.D.w 4)) - 2 / (x - v))

theorem shallow_tilt (h : M.shallow) : M.tilted := by
  have hw := M.four.left 4 (by decide) (by decide)
  have hv := M.fourH.right 5 (by decide) (by decide)
  have hx := M.five.left 5 (by decide) (by decide)
  have hp := SupportCut.prior M.fourH.pos (hw.trans M.order_uv) hv hx h
  exact ⟨hp, M.profile_bound h⟩

/-- A non-strict supporting tangent already excludes the configuration. -/
theorem strict_tilt (h : M.tilted) :
    M.stripped M.four.t < M.stripped M.fourH.t -
      (M.fourH.t - M.four.t) * deriv M.stripped M.fourH.t := by
  have hw := M.four.left 4 (by decide) (by decide)
  have ht := M.earlier_tangent (Earlier.ceiling M.four.pos M.order_uv h.1)
  have hy := sub_pos.mpr M.order_vx
  refine SupportCut.remove (sub_pos.mpr M.order_uv) hy (by linarith only [hw])
    (div_pos M.profile_positive (sq_pos_of_pos hy)) ?_ M.remove_x ?_ h.2
  · exact (mul_div_cancel₀ _ (sq_pos_of_pos hy).ne').symm
  rw [sub_add_sub_cancel, stripped, div_mul_cancel₀ _
    (sq_pos_of_pos (sub_pos.mpr (M.order_uv.trans M.order_vx))).ne']
  linarith only [ht]

theorem strict_drop (h : M.shallow) :
    M.stripped M.four.t < M.stripped M.fourH.t -
      (M.fourH.t - M.four.t) * deriv M.stripped M.fourH.t :=
  M.strict_tilt (M.shallow_tilt h)

end
end SPR.N9.FreePin.Layout
