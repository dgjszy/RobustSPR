import SPR.N9.FourValues.Positive

/-!
# The same three doubled nodes in two rational charts

Transfer divisibility across a denominator nonzero at the nodes. The
argument uses values twice, without any assumption on exact multiplicity.
-/
namespace SPR.N9.TripleLine
noncomputable section
open Polynomial SPR.General.RadiusBound

variable {n : ℕ} {a : Fin n → ℝ} {H X₀ F V P B : ℝ[X]}

theorem cancel_nodes (hi : Function.Injective a) (hn : ∀ i, H.eval (a i) ≠ 0)
    (h : nodeProduct a ∣ H * P) : nodeProduct a ∣ P := by
  obtain ⟨q,hq⟩ := h
  apply nodeProduct_dvd hi
  intro i
  have e := congrArg (eval (a i)) hq
  rw [eval_mul,eval_mul,← nodeOmit_factor a i,eval_mul,eval_sub,eval_X,eval_C,
    sub_self,zero_mul,zero_mul] at e
  exact (mul_eq_zero.mp e).resolve_left (hn i)

theorem cancel_square (hi : Function.Injective a) (hn : ∀ i, H.eval (a i) ≠ 0)
    (h : nodeProduct a ^ 2 ∣ H * P) : nodeProduct a ^ 2 ∣ P := by
  rw [sq] at h ⊢
  obtain ⟨q,hq⟩ := cancel_nodes hi hn ((dvd_mul_right _ _).trans h)
  rw [hq,mul_left_comm] at h
  have hd := (mul_dvd_mul_iff_left (nodeProduct_monic a).ne_zero).mp h
  rw [hq]
  exact mul_dvd_mul_left _ (cancel_nodes hi hn hd)

/-- A condition on the true upper endpoints is equivalent to a condition
on the weak quotient at precisely the same three double nodes. -/
theorem transfer (hi : Function.Injective a)
    (hx : ∀ i, X₀.eval (a i) ≠ 0) (hh : ∀ i, H.eval (a i) ≠ 0)
    (hs : nodeProduct a ^ 2 ∣ X₀ * F + V * H) :
    nodeProduct a ^ 2 ∣ P * F - B * H ↔ nodeProduct a ^ 2 ∣ P * V + B * X₀ := by
  constructor
  · intro h
    apply cancel_square hi hh
    rw [show H * (P*V+B*X₀) = P*(X₀*F+V*H) - X₀*(P*F-B*H) by ring]
    exact dvd_sub (dvd_mul_of_dvd_right hs _) (dvd_mul_of_dvd_right h _)
  · intro h
    apply cancel_square hi hx
    rw [show X₀ * (P*F-B*H) = P*(X₀*F+V*H) - H*(P*V+B*X₀) by ring]
    exact dvd_sub (dvd_mul_of_dvd_right hs _) (dvd_mul_of_dvd_right h _)

end
end SPR.N9.TripleLine
