import SPR.N8.Infinity.Window

/-!
# The common real-variable input to the projective calculation

Both spectra, the weak and true roots, and both window inequalities
come from one finite system. No hypothesis on the degree of a residual
beyond its upper bound is used.
-/

namespace SPR.N8.Infinity

open Polynomial Set SPR.General

noncomputable section

/-- The two lower sheets differ by the same ordinary first width.
The positive constants record independent scales of the two weak axes. -/
structure Physical extends Layout where
  lo : ℝ → ℝ
  hi : ℝ → ℝ
  U : ℝ[X]
  V : ℝ[X]
  D : ℝ[X]
  M : ℝ
  W : ℝ
  mass : 0 < M
  weight : 0 < W
  degU : U.natDegree ≤ 1
  degV : V.natDegree ≤ 3
  -- The reflected nonic width can also contain the fourth power.
  degD : D.natDegree ≤ 4
  posU : ∀ x, 0 ≤ x → 0 ≤ U.eval x
  posV : ∀ x, 0 ≤ x → 0 ≤ V.eval x
  nonneg : ∀ j, 0 ≤ D.coeff j
  width : 0 < D.eval v
  low : ∀ x, lo x = (x-a)^2 * (x-f)^2 * (x-s)^2 * U.eval x
  high : ∀ x, hi x = (x-b)^2 * (x-c)^2 * V.eval x
  gap : ∀ x, hi x - lo x = W * toLayout.g x * D.eval x
  common : ∀ x, toLayout.g x = 0 → lo x = M * (toLayout.h x * toLayout.t x)
  left : ∀ x ∈ Ioo p q, M * (toLayout.h x * toLayout.t p) < hi x
  right : ∀ x ∈ Ioo p q, M * (toLayout.h x * toLayout.t q) * x^4 < lo x * q^4

variable {K : Box 8} {b : ℝ[X]} {p q : ℕ}
  (S : FiniteSystem K b .infinity p q)

include S in
theorem first_positive (d : Bool) {x : ℝ} (hx : 0 < x) : 0 < (Δ K d).eval x := by
  cases d
  · exact (parity_widths_pos S.bands.stable S.failed hx).1
  · have hi := inv_pos.mpr hx
    have he := View.reflected (oddWidth_degree K) hi
    rw [inv_inv] at he
    exact he.trans_gt (mul_pos (pow_pos hx _) (parity_widths_pos S.bands.stable S.failed hi).2)

include S in
/-- Reduction of both actual endpoint configurations to ordered real data. -/
theorem physical_data : Nonempty Physical := by
  obtain ⟨L,H⟩ := realize S
  obtain ⟨U,V,hU,hV,du,dv,hu,hv⟩ := low_pair S
  let d := turnGrid p
  refine ⟨⟨L,fun x ↦ (sheet K b d false false).eval x,
    fun x ↦ (sheet K b d true false).eval x,U,V,Δ K d,Realized.mass K b d,
    -(G b d).leadingCoeff,H.mass_pos,H.first.lead,du,dv,(widths K d).1.trans (by decide),
    hu.nonneg,hv.nonneg,fun j ↦ ((widths K d).2.2 j).1,first_positive S d L.v_pos,
    ?_,?_,?_,fun _ h ↦ H.equal_at false h,fun _ h ↦ H.left_price true h,
    fun _ h ↦ H.right_price false h⟩⟩
  · intro x
    dsimp only [d]
    rw [hU,H.a,H.f,H.s]
    simp [contactSquares,Finset.prod_insert,mul_assoc]
  · intro x
    dsimp only [d]
    rw [hV,H.b₁,H.c]
    simp [contactSquares,Finset.prod_insert]
  · intro x
    have he : (G b d).eval x = -(G b d).leadingCoeff * L.g x := by
      rw [H.first.factor,Layout.g]
      ring
    simp only [sheet,eval_add,eval_mul,← (gaps K d).1,eval_sub,he]
    ring

namespace Physical

variable (P : Physical)

theorem at_v : P.lo P.v = P.M * (P.h P.v * P.t P.v) :=
  P.common _ (by simp [Layout.g])

theorem v_pos_lo : 0 < P.lo P.v := by
  rw [P.at_v]
  exact mul_pos P.mass (mul_pos_of_neg_of_neg (P.h_neg ⟨P.pv,P.vq⟩)
    (P.t_neg ⟨P.pv.le,P.vq.le⟩))

theorem shared {x : ℝ} (hx : P.g x = 0) : P.hi x = P.lo x := by
  apply sub_eq_zero.mp
  rw [P.gap,hx,mul_zero,zero_mul]

theorem share_v : P.hi P.v = P.lo P.v := P.shared (by simp [Layout.g])
theorem share_i : P.hi P.i = P.lo P.i := P.shared (by simp [Layout.g])

theorem Uv : 0 < P.U.eval P.v := by
  have h := P.v_pos_lo
  rw [P.low] at h
  exact pos_of_mul_pos_right h (by positivity)

theorem Vv : 0 < P.V.eval P.v := by
  have h := P.v_pos_lo
  rw [← P.share_v,P.high] at h
  exact pos_of_mul_pos_right h (by positivity)

end Physical

end
end SPR.N8.Infinity
