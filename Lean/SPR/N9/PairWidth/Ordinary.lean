import SPR.N9.PairWidth.LateBound

/-!
# A nonnegative ordinary polynomial divided by its highest allowed power
-/
namespace SPR.N9.PairWidth
noncomputable section

open Polynomial SecPair PairJet

/-- Weak version used in the induction, since a whole high part can vanish. -/
structure Soft (F : Jet) : Prop where
  pos : ∀ i, 0 ≤ val F i
  falls : val F true ≤ val F false
  slope : ∀ i, dot F i ≤ 0

theorem Soft.add {F G : Jet} (h : Soft F) (k : Soft G) : Soft (F+G) :=
  ⟨fun i => add_nonneg (h.pos i) (k.pos i),add_le_add h.falls k.falls,
    fun i => add_nonpos (h.slope i) (k.slope i)⟩

theorem Soft.scale {F : Jet} {c : ℝ} (hc : 0 ≤ c) (k : Down F) : Soft (const c * F) := by
  refine ⟨fun i => mul_nonneg hc (k.pos i).le,mul_le_mul_of_nonneg_left k.falls hc,?_⟩
  intro i
  rw [dot_mul,dot_const,val_const,zero_mul,add_zero]
  exact mul_nonpos_of_nonneg_of_nonpos hc (k.slope i)

theorem power {F : Jet} (h : Down F) (n : ℕ) : Down (F^n) := by
  induction n with
  | zero => simpa using Down.constant (by norm_num : (0:ℝ) < 1)
  | succ n ih => rw [pow_succ]; exact ih.mul h

theorem scaled {B : Span} (hp : 0 < B.p) {D : ℝ[X]} (h : PositiveCoeffs D)
    {n : ℕ} (hn : D.natDegree ≤ n) : Soft (jet B D * (B.X⁻¹)^n) := by
  have hu : Down B.X⁻¹ := by
    simpa only [Span.shift,const_zero,sub_zero] using B.pole hp
  induction n generalizing D with
  | zero =>
    have e := eq_C_of_natDegree_le_zero hn
    rw [e,jet_C]
    exact Soft.scale (h _) (power hu 0)
  | succ n ih =>
    obtain ⟨T,he,ht,hd⟩ := h.split le_rfl
    have hx : B.X*B.X⁻¹ = 1 := by
      simpa only [Span.shift,const_zero,sub_zero] using B.inverse hp
    have hk : jet B D * (B.X⁻¹)^(n+1) =
        const (D.eval 0)*(B.X⁻¹)^(n+1) + jet B T * (B.X⁻¹)^n := by
      conv_lhs => rw [he]
      simp only [map_add,map_mul,map_sub,jet_C,jet_X,const_zero,sub_zero,pow_succ]
      rw [add_mul]
      congr 1
      rw [mul_comm (B.X⁻¹ ^ n),← mul_assoc,mul_assoc (jet B T),hx,mul_one]
    rw [hk]
    exact (Soft.scale (h.eval le_rfl) (power hu _)).add (ih ht (hd n hn))

end
end SPR.N9.PairWidth
