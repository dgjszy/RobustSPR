import SPR.N9.Interval.End

/-!
# A common two-factor bound at every interior point, with a full ordinary quartic
-/

namespace SPR.N9.Interval

noncomputable section


open Polynomial Bands Shift Origin SPR.N8
open SPR.N8.Twin (Pair quad)

namespace Source

variable (B : Source) {L M : Pair}

theorem disk (eq : ∀ z, B.small.eval z = B.small.coeff 8 * L.val z * M.val z *
      (B.layout.v - z) ^ 2 * (B.layout.u - z) ^ 2) :
    let A := B.layout
    L.p ≤ A.a * A.b → M.val A.c * (A.y - A.d) ^ 2 ≤ M.val A.d * (A.y - A.c) ^ 2 := by
  let A := B.layout
  dsimp only
  intro h₁
  have hy := A.bw.trans A.wy
  have he : L.p < A.y ^ 2 := by
    rw [pow_two]
    exact h₁.trans_lt ((mul_lt_mul_of_pos_right (A.ab.trans hy) A.bp).trans
      (mul_lt_mul_of_pos_left hy A.yp))
  have hq := B.pay B.pay_y eq A.yp
  have hh : 1 / A.y < L.rate A.y := by
    rw [Pair.rate,div_lt_div_iff₀ A.yp hq.1]
    unfold Pair.val quad
    linarith only [he]
  have hv := A.vw.trans A.wy
  have hu := A.uw.trans A.wy
  have hr := A.rc.trans A.cu
  have h₂ := one_div_le_one_div_of_le (sub_pos.mpr hu) (sub_le_sub_left hr.le A.y)
  have h₃ := one_div_le_one_div_of_le (sub_pos.mpr hu) (sub_le_self A.y A.up.le)
  have h₄ := one_div_le_one_div_of_le (sub_pos.mpr hv) (sub_le_self A.y A.vp.le)
  have h₅ := one_div_neg.mpr (sub_neg.mpr A.yj)
  have h : M.rate A.y < 1 / (A.y - A.c) + 1 / (A.y - A.d) := by
    linear_combination B.tangent eq + cap B.good A.yp + hh + h₂ + h₃ + 2 * h₄ + h₅
  have := sub_pos.mpr A.cy
  have := sub_pos.mpr A.dy
  have hy₁ : 0 < M.val A.y := hq.2
  unfold Pair.rate at h
  field_simp at h
  have ht := mul_lt_mul_of_pos_left h (sub_pos.mpr A.cd)
  unfold Pair.val quad at ht ⊢
  linarith! only [ht]

theorem small_pos {up : Bool} (p : Pin B.D 3 up) :
    0 < B.small.eval (p.t - B.ε) := by
  rw [small,moved,eq_neg_of_add_eq_zero_left (B.early_zero p)]
  exact neg_pos.mpr (mul_neg_of_neg_of_pos (p.sign true) (B.valid.pos true _ p.pos))

/-- The two residual quadratics obey this bound without a centre hypothesis. -/
theorem combined (ho : L.p ≤ M.p)
    (eq : ∀ z, B.small.eval z = B.small.coeff 8 * L.val z * M.val z *
      (B.layout.v - z) ^ 2 * (B.layout.u - z) ^ 2)
    (t : ℝ) (hc : B.layout.c ≤ t) (hd : t ≤ B.layout.d) :
    let A := B.layout
    let r := A.u - A.b
    L.val t * M.val t * (A.d * (A.d + r) * (A.y - A.d) ^ 2) ≤
      L.val A.d * M.val A.d * (t * (t + r) * (A.y - t) ^ 2) := by
  let A := B.layout
  obtain ⟨hl,hm⟩ := B.pay (B.small_pos B.low) eq A.ap
  obtain ⟨hk,hn⟩ := B.pay (B.small_pos B.high) eq A.bp
  have he := price A.ap A.ab A.bu A.uv (B.top false) eq hl hk hm hn B.chord
  exact envelope A.ap A.ab A.bc.le hc hd A.dy (sub_nonneg.mpr A.bu.le)
    hl hm hk hn ho he (B.disk eq)

end Source
end
end SPR.N9.Interval

