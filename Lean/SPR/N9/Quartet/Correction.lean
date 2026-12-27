import SPR.N9.Quartet.Bounded

/-!
# A single square bounds the correction to the actual gain
-/

namespace SPR.N9.Quartet

noncomputable section

namespace Model

variable (M : Model)


theorem y_bound (hm : M.m ≤ 2) (ht : M.T < M.X) (hh : M.a * M.H < 2 * M.X) :
    32 * M.p * M.Y < 8 + M.G - 16 * M.m * M.G := by
  have h := M.bound_main hm ht hh
  have he : M.l = M.G + 2 * M.Y := by unfold l G Y; rw [M.eq]; ring
  rw [he] at h
  have hu : 16 * M.p * (M.G + 2 * M.Y) < 8 + 17 * M.G := by
    apply lt_of_mul_lt_mul_right _ (sq_pos_of_pos M.Gp).le
    have hp : 0 < 8 + 17 * M.G := by have := M.Gp; positivity
    linarith only [h,mul_nonneg (sq_nonneg (M.G - 2 * M.m)) hp.le]
  linarith only [hu,congrArg (fun z => z * M.G) M.step]

private theorem small_poly {x : ℝ} (hx : 0 < x) (he : x < 5 / 4) :
    (1 + x) * (1 + 3 * x) * (8 + x) ^ 2 < 32 * (8 + 17 * x) := by
  let s := 5 / (4 * x) - 1
  have hs : 0 < s := sub_pos.mpr ((one_lt_div (by positivity)).mpr
    (by linarith only [he]))
  have hu : x = 5 / (4 * (s + 1)) := by
    unfold s
    rw [sub_add_cancel]
    field_simp
  rw [hu]
  field_simp
  rw [←sub_pos]
  ring_nf
  positivity

theorem correction (hm : M.m ≤ 2) (ht : M.T < M.X) (hh : M.a * M.H < 2 * M.X) :
    M.m * (1 + M.G) * M.Y * (1 + 3 * M.G) * 4 < M.p := by
  have hg := M.Gp
  have ha : 0 < (1 + M.G) * (1 + 3 * M.G) := by positivity
  have hb : 0 < 8 + 17 * M.G := by positivity
  have he := small_poly hg (M.size_bound hm ht hh)
  have h₁ : 4 * M.m * (8 + 17 * M.G) * (8 + M.G - 16 * M.m * M.G) ≤ (8 + M.G) ^ 2 * M.p ^ 2 := by
    rw [M.step]
    linarith only [sq_nonneg ((8 + M.G) * (M.m + 1) - 2 * M.m * (8 + 17 * M.G))]
  have h₂ := M.y_bound hm ht hh
  apply lt_of_mul_lt_mul_left _ (mul_pos M.pp hb).le
  linarith only [mul_lt_mul_of_pos_right he (sq_pos_of_pos M.pp),
    mul_le_mul_of_nonneg_right h₁ ha.le,
    mul_lt_mul_of_pos_left h₂ (mul_pos (mul_pos M.mp hb) ha)]

end Model
end
end SPR.N9.Quartet

