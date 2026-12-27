import SPR.N8.Infinity.ReadTests

/-!
# The moving right probe forces a negative cubic coefficient

With D = 2-w, set X = (Dt-1)/(D(1-t)). Then t = (1+DX)/(D+DX).
Expanding the positive denominator cubed gives the four tests R.
-/

namespace SPR.N8.Infinity.Tests

noncomputable section

private def tr (A D J K W x y z : ℝ) :=
  (1 - J) * (D - J * x) * (D + K * y) * (1 + A * K) * D - 4 * x * (D - W * y) * (D - W * z)

private theorem tri (A D J K W X : ℝ) :
    let T := tr A D J K W
    let L := D+D*X
    let N := 1+D*X
    T 1 1 1 + (T D 1 1 + T 1 D 1 + T 1 1 D) * X +
      (T D D 1 + T D 1 D + T 1 D D) * X ^ 2 + T D D D * X ^ 3 =
    (1 - J) * (L - J * N) * (L + K * N) * (1 + A * K) * L - 4 * N * (L - W * N) * (L - W * N) := by
  dsimp only [tr]
  ring

private theorem compare {A J K W t L N : ℝ} (hl : 0 < L) (he : N = L * t)
    (h : (1 - J) * (1 - J * t) * (1 + K * t) * (1 + A * K) < 4 * t * (1 - W * t) ^ 2) :
    (1 - J) * (L - J * N) * (L + K * N) * (1 + A * K) * L - 4 * N * (L - W * N) * (L - W * N) <
      0 := by
  subst N
  convert mul_neg_of_neg_of_pos (sub_neg.mpr h) (pow_pos hl 3) using 1
  ring

variable (c : Chart)

private theorem slot_eq (x y z : Lean.Grind.CommRing.Expr) :
    read c (slot x y z) = tr c.α (2 - c.w) c.J c.k c.w
      (read c x) (read c y) (read c z) := by
  simp [slot,tr,d]

theorem cubic_eval (X : ℝ) :
    let D := 2-c.w
    let L := D+D*X
    let N := 1+D*X
    read c r₀ + read c r₁ * X + read c r₂ * X ^ 2 + read c r₃ * X ^ 3 =
      (1 - c.J) * (L - c.J * N) * (L + c.k * N) * (1 + c.α * c.k) * L -
        4 * N * (L - c.w * N) * (L - c.w * N) := by
  simpa only [r₀,r₁,r₂,r₃,add_eq,slot_eq,read_one,d,sub_eq,read_two,w_eq] using
    tri c.α (2-c.w) c.J c.k c.w X

/-- The test at the moving point rules out joint nonnegativity. -/
theorem moving_R (M : Model) (neg : Bool) : Fails M.chart neg .R := by
  let c := M.chart
  let D := 2-c.w
  obtain ⟨t,⟨ht,ht'⟩,h⟩ := M.right_exists
  have hd : 0 < D := by unfold D; linarith only [c.w_one]
  have hn : 1 < D*t := by rw [mul_comm]; exact (div_lt_iff₀ hd).mp ht
  have hb := mul_pos hd (sub_pos.mpr ht')
  let X := (D*t-1)/(D*(1-t))
  have hx : 0 < X := div_pos (sub_pos.mpr hn) hb
  have hl : 0 < D+D*X := by positivity
  have he : 1+D*X = (D+D*X)*t := by
    have h' : X*(D*(1-t)) = D*t-1 := div_mul_cancel₀ _ hb.ne'
    linarith only [h']
  have hu := (cubic_eval c X).trans_lt (compare hl he h)
  by_contra hf
  have hp (e) (he : e ∈ group neg .R) : 0 ≤ read c e :=
    le_of_not_gt (fun h ↦ hf ⟨e,he,h⟩)
  have h₀ := hp r₀ (by simp [group])
  have h₁ := hp r₁ (by simp [group])
  have h₂ := hp r₂ (by simp [group])
  have h₃ := hp r₃ (by simp [group])
  exact hu.not_ge (by positivity)

end
end SPR.N8.Infinity.Tests
