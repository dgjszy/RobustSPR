import SPR.N8.Twin.Factor

/-!
# Combining two decreasing tangent bounds

The supporting line at the first contact may be negative at the second.
Handle that case by positivity there, before multiplying the bounds.
-/

namespace SPR.N8.Twin

open Polynomial

noncomputable section

open Early

variable {A B : Pair} {a b k : ℝ}

theorem Pair.deriv (A : Pair) (t : ℝ) :
    HasDerivAt A.val (2 * (t - A.m)) t := by
  unfold val quad
  convert (((hasDerivAt_id' t).pow 2).sub ((hasDerivAt_id' t).const_mul (2*A.m))).add_const A.p
    using 1
  norm_num
  ring

private theorem lift_product {f g : ℝ → ℝ} {i j : ℝ}
    (ha : 0 < g b) (hb : 0 < f b)
    (h₁ : Residual a b f i) (h₂ : Residual a b g j) (hab : a < b) :
    Residual a b (fun t => f t * g t) (i + j) := by
  refine ⟨mul_pos h₁.pos h₂.pos,add_nonneg h₁.slope h₂.slope,?_,?_⟩
  · convert h₁.diff.mul h₂.diff using 1
    ring
  · rw [mul_div_mul_comm]
    rcases lt_or_ge (1-(b-a)*(i+j)) 0 with ht|ht
    · exact ht.trans (mul_pos (div_pos hb h₁.pos) (div_pos ha h₂.pos))
    have h₃ := mul_nonneg (sub_nonneg.mpr hab.le) h₁.slope
    have h₄ := mul_nonneg (sub_nonneg.mpr hab.le) h₂.slope
    have hf : 0 ≤ 1-(b-a)*i := by linarith only [ht,h₄]
    have h₅ := mul_lt_mul_of_lt_of_le_of_nonneg_of_pos h₁.chord h₂.chord.le hf
      (div_pos ha h₂.pos)
    exact lt_of_le_of_lt (by linarith only [mul_nonneg h₃ h₄]) h₅

private theorem first (ha : 0 < a) (hab : a < b) (hk : 0 < k) (hp : 0 < A.val a)
    (hh : a ^ 2 ≤ A.p) :
    ∃ j, Residual a b (fun t => k * A.val t / t) j := by
  have hb := ha.trans hab
  refine ⟨(A.p-a^2)/(a*A.val a),div_pos (mul_pos hk hp) ha,
    div_nonneg (sub_nonneg.mpr hh) (mul_pos ha hp).le,?_,?_⟩
  · convert ((A.deriv a).const_mul k).div (hasDerivAt_id' a) ha.ne' using 1
    field_simp
    unfold Pair.val quad
    ring
  · field_simp
    unfold Pair.val quad
    linarith only [mul_pos A.pp (sq_pos_of_pos (sub_pos.mpr hab))]

private theorem second (hab : a < b) (hp : 0 < B.val a) (hm : a ≤ B.m) :
    ∃ j, Residual a b B.val j := by
  refine ⟨2*(B.m-a)/B.val a,hp,div_nonneg
    (mul_nonneg (by norm_num) (sub_nonneg.mpr hm)) hp.le,?_,?_⟩
  · convert B.deriv a using 1
    field_simp
    ring
  · field_simp
    unfold Pair.val quad
    linarith only [sq_pos_of_pos (sub_pos.mpr hab)]

/-- A product with both components still to the right would supply the
forbidden tangent comparison for the first two pairs. -/
theorem paid {S : ℝ[X]} {u v k : ℝ} (ha : 0 < a) (hab : a < b)
    (hk : 0 < k) (hp : a ^ 2 ≤ A.p) (hm : a ≤ B.m)
    (ha₁ : 0 < A.val a) (ha₂ : 0 < B.val a) (hb₁ : 0 < A.val b) (hb₂ : 0 < B.val b)
    (hf : ∀ t, S.eval t = k * A.val t * B.val t * (v - t) ^ 2 * (u - t) ^ 2) :
    Paid S a b u v := by
  intro m h
  obtain ⟨i,hi⟩ := first ha hab (div_pos hk h) ha₁ hp
  obtain ⟨j,hj⟩ := second hab ha₂ hm
  refine ⟨_,_,lift_product (f := fun t => k/m*A.val t/t) hb₂
    (div_pos (mul_pos (div_pos hk h) hb₁) (ha.trans hab)) hi hj hab,
    fun t ht => ?_⟩
  rw [hf]
  field_simp

end
end SPR.N8.Twin
