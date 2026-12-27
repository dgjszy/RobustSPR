import SPR.N6.Algebra.Tail.UpperRatio.Quadratics

/-! Homogeneity in the three width coordinates. This recovers the closed width
orthant from the chart with positive constant width by continuity. -/
namespace SPR.N6.Tail.UpperRatio

/-- Changing the common scale of the three homogeneous coordinates. -/
def Width.scale (s : ℝ) (w : Width ℝ) : Width ℝ :=
  ⟨s*w.mass, s*w.left, s*w.right⟩

private lemma widths_scale (A e f g s x y z : ℝ) :
    widths A e f g (s*x) (s*y) (s*z) = (widths A e f g x y z).scale s := by
  dsimp [widths, Width.scale]
  congr 1 <;> ring

private lemma quadratic_scale (low : Bool) (A e f g s : ℝ) (w : Width ℝ) :
    quadratic low A e f g (w.scale s) =
      let p := quadratic low A e f g w
      ⟨s^5*p.constant,s^5*p.linear,s^5*p.square⟩ := by
  -- Factor each linear form before multiplying the two denominators and weights.
  let tag (i : ℕ) (a : ℝ) := s^i*a
  have mulBoth (i j : ℕ) (a b : ℝ) :
      tag i a * tag j b = tag (i+j) (a*b) := by simp [tag, pow_add]; ring
  have mulL (i : ℕ) (a b : ℝ) : tag i a * b = tag i (a*b) := by unfold tag; ring
  have mulR (i : ℕ) (a b : ℝ) : a * tag i b = tag i (a*b) := by unfold tag; ring
  have join (i j : ℕ) (a : ℝ) : tag i (tag j a) = tag (i+j) a := by simp [tag, pow_add, mul_assoc]
  have plus (i : ℕ) (a b : ℝ) : tag i a + tag i b = tag i (a+b) := by unfold tag; ring
  have minus (i : ℕ) (a b : ℝ) : tag i a - tag i b = tag i (a-b) := by unfold tag; ring
  have neg (i : ℕ) (a : ℝ) : -(tag i a) = tag i (-a) := by unfold tag; ring
  have hw : w.scale s = ⟨tag 1 w.mass, tag 1 w.left, tag 1 w.right⟩ := by simp [Width.scale, tag]
  rw [hw]
  cases low <;> simp only [quadratic, ite_false, ite_true, Bool.false_eq_true,
    mulL, mulR, mulBoth, join, plus, minus, neg, Nat.reduceAdd] <;> rfl

/-- The sign on x=1 extends to x=0 through the same polynomial. -/
theorem width_orthant (low : Bool) (A e f g u v : ℝ)
    (hs : ∀ y z : ℝ, 0 ≤ y → 0 ≤ z →
      0 ≤ (quadratic low A e f g (widths A e f g 1 y z)).eval u v)
    {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 ≤ (quadratic low A e f g (widths A e f g x y z)).eval u v := by
  have hpos (a : ℝ) (ha : 0 < a) :
      0 ≤ (quadratic low A e f g (widths A e f g a y z)).eval u v := by
    have hw := widths_scale A e f g a 1 (y/a) (z/a)
    rw [mul_one, mul_div_cancel₀ _ ha.ne', mul_div_cancel₀ _ ha.ne'] at hw
    rw [hw, quadratic_scale]
    have hh := mul_nonneg (pow_nonneg ha.le 5)
      (hs (y/a) (z/a) (div_nonneg hy ha.le) (div_nonneg hz ha.le))
    dsimp only [Quad.eval] at hh ⊢
    linarith only [hh]
  have hc : Continuous (fun a : ℝ =>
      (quadratic low A e f g (widths A e f g a y z)).eval u v) := by
    cases low <;> dsimp [quadratic, widths, Quad.eval] <;> fun_prop
  have hclosed := isClosed_le (continuous_const (y := (0 : ℝ))) hc
  exact (closure_minimal (s := Set.Ioi (0 : ℝ)) (fun a ha => hpos a ha) hclosed) (by simpa only [closure_Ioi, Set.mem_Ici] using hx :
    x ∈ closure (Set.Ioi (0 : ℝ)))

end SPR.N6.Tail.UpperRatio
