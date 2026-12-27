import SPR.N9.PairWidth.Ordinary

/-!
# Growth and logarithmic slope from the same power comparison
-/
namespace SPR.N9.PairWidth
noncomputable section

open Polynomial SecPair PairJet

theorem scaledDown {B : Span} (hp : 0 < B.p) {D : ℝ[X]} (h : PositiveCoeffs D)
    {n : ℕ} (hn : D.natDegree ≤ n) (hd : ∀ t, 0 < t → 0 < D.eval t) :
    Down (jet B D * (B.X⁻¹)^n) := by
  have hs := scaled (B := B) hp h hn
  refine ⟨?_,hs.falls,hs.slope⟩
  intro i
  have hy := hp.trans_le (B.lower i)
  rw [val_mul,(reads B i D).1,SecPair.val_pow,val_inv,Span.val_X]
  exact mul_pos (hd _ hy) (pow_pos (inv_pos.mpr hy) _)

theorem growth {D : ℝ[X]} (h : PositiveCoeffs D) {n : ℕ} (hn : D.natDegree ≤ n)
    {x y : ℝ} (hx : 0 < x) (hy : x < y) : D.eval y * x^n ≤ D.eval x * y^n := by
  let B : Span := ⟨x,y,hy⟩
  have hs := (scaled (B := B) hx h hn).falls
  simp only [val_mul,(reads B true D).1,(reads B false D).1,SecPair.val_pow,
    val_inv,Span.val_X,Span.low,Span.high,inv_pow,← div_eq_mul_inv] at hs
  exact (div_le_div_iff₀ (pow_pos (hx.trans hy) n) (pow_pos hx n)).mp hs

theorem rate {D : ℝ[X]} (h : PositiveCoeffs D) {n : ℕ} (hn : D.natDegree ≤ n)
    {x : ℝ} (hx : 0 < x) : x*D.derivative.eval x ≤ n*D.eval x := by
  induction n generalizing D with
  | zero => rw [eq_C_of_natDegree_le_zero hn]; simp
  | succ n ih =>
    obtain ⟨T,he,ht,hd⟩ := h.split le_rfl
    have hu := ih ht (hd n hn)
    rw [he]
    simp only [derivative_add,derivative_C,zero_add,derivative_mul,
      derivative_sub,derivative_X,eval_add,eval_mul,eval_sub,eval_X,eval_C,
      eval_one,eval_zero,sub_zero,Nat.cast_succ]
    linarith only [mul_le_mul_of_nonneg_left hu hx.le,h.eval (le_refl (0:ℝ)),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (h.eval (le_refl (0:ℝ)))]

end
end SPR.N9.PairWidth
