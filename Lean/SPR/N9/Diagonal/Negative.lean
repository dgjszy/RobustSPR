import SPR.N9.Diagonal.Products

/-!
# A lower bound for the odd product at every negative argument
-/

namespace SPR.N9.Diagonal.Layout

open Polynomial Bands Ratio Normal

noncomputable section

variable (L : Layout)


abbrev shift (x a b c d : ℝ) := (x+a)*(x+b)*(x+c)*(x+d)

theorem shift_pos {x a b c d : ℝ} (hx : 0 < x) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) : 0 < shift x a b c d :=
  mul_pos (mul_pos (mul_pos (add_pos hx ha) (add_pos hx hb)) (add_pos hx hc)) (add_pos hx hd)

theorem neg_even {x : ℝ} (hx : 0 < x) :
    L.B * L.m * (shift x L.u L.v L.p L.q)^2 <
      (L.D.P false).eval (-x) * L.F₀.eval (-x) := by
  have hs := L.valid.wpos 3 (by decide) (by decide)
  have hh := L.valid.wpos 5 (by decide) (by decide)
  have hl := L.valid.wpos 7 (by decide) (by decide)
  have ha := L.valid.zpos false false 0
  have hb := L.valid.zpos false false 1
  have hc := L.valid.zpos false false 2
  have hd := L.valid.zpos false false 3
  have ht := opposite hx L.rp hs hh hl L.ru L.sv (L.hy.trans L.yp) L.lq
  have hu := opposite hx ha hb hc hd L.α₀u L.β₀v (L.γ₀y.trans L.yp) L.ζ₀q
  have hp := shift_pos hx L.m₁.pos L.m₂.pos L.pen.pos L.final.pos
  have h₁ := strict_prod ht hu (mul_pos (mul_pos (mul_pos (mul_pos L.rp hs) hh) hl) hp)
    (mul_pos (mul_pos (mul_pos (mul_pos ha hb) hc) hd) hp)
  let A := L.r*L.s*L.h*L.l
  let C := L.α₀*L.β₀*L.γ₀*L.ζ₀
  let U := shift x L.u L.v L.p L.q
  let Y := shift x L.r L.s L.h L.l
  let Z := shift x L.α₀ L.β₀ L.γ₀ L.ζ₀
  have h₂ : (A*C)*U^2 < L.M^2*(Y*Z) := by
    change (A*U)*(C*U) < (L.M*Y)*(L.M*Z) at h₁
    convert h₁ using 1 <;> ring
  have h₃ := mul_lt_mul_of_pos_left h₂ (L.Kp false)
  rw [← mul_assoc] at h₃
  change L.K false * (L.r*L.s*L.h*L.l*(L.α₀*L.β₀*L.γ₀*L.ζ₀))*U^2 < _ at h₃
  rw [← L.origin] at h₃
  have h₄ : L.m * U^2 < L.K false * (Y*Z) := by
    apply lt_of_mul_lt_mul_right _ (sq_nonneg L.M)
    convert h₃ using 1 <;> ring
  have h₅ := mul_lt_mul_of_pos_left h₄ L.Bp
  rw [← mul_assoc L.B L.m,← mul_assoc L.B (L.K false),L.K_mul] at h₅
  unfold F₀
  rw [L.valid.weak_eval false,L.valid.edge_eval false false]
  simp only [show ∀ t : ℝ, -x - t = -(x+t) from fun t ↦ by ring,neg_mul,mul_neg,neg_neg]
  exact h₅.trans_eq (mul_mul_mul_comm _ _ _ _)

theorem neg_odd {x : ℝ} (hx : 0 < x) :
    (shift x L.u L.v L.p L.q)^2 < shift x L.c L.d L.j L.z * shift x L.i L.k L.n L.o := by
  have he := L.right_square (-x)
  simp only [Data.Q,eval_mul,eval_add,eval_X,
    show ∀ t : ℝ, -x - t = -(x+t) from fun t ↦ by ring,neg_mul,mul_neg,neg_neg] at he
  rw [L.valid.weak_eval true,L.valid.edge_eval true true] at he
  simp only [show ∀ t : ℝ, -x - t = -(x+t) from fun t ↦ by ring,neg_mul,mul_neg,neg_neg] at he
  let Y := shift x L.c L.d L.j L.z
  let Z := shift x L.i L.k L.n L.o
  let U := shift x L.u L.v L.p L.q
  change (L.D.P false).eval (-x) * L.F₀.eval (-x) +
    -(x*((L.D.P true).coeff 4 * Y)*(L.H.coeff 4 * Z)) = L.B*(-x+L.m)*U^2 at he
  have h : L.B*L.m*U^2 < (L.D.P false).eval (-x) * L.F₀.eval (-x) := L.neg_even hx
  apply lt_of_mul_lt_mul_left _ (mul_pos hx L.Bp).le
  change x*L.B*U^2 < x*L.B*(Y*Z)
  unfold B at *
  linarith only [he,h]

end
end SPR.N9.Diagonal.Layout

