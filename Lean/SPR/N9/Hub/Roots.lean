import SPR.N9.Hub.Frame

/-!
# All growth identities except the last weak odd root
-/

namespace SPR.N9.Hub

noncomputable section


open Polynomial SPR.General.RadiusBound Bands Ratio Short

variable {D : Data} {r : ℕ} {up down : Bool} {x y : ℝ}

namespace Frame

variable (h : Frame D)
include h

theorem z_order (e u : Bool) : StrictMono (D.z e u) := by
  intro i j hij
  apply h.bands
  unfold level
  omega

theorem upper (e u : Bool) {i j : Fin 4} (hij : i < j) : D.z e u i < D.z e u j :=
  h.z_order e u hij

theorem edge_eval (e u : Bool) (t : ℝ) :
    (D.A e u).eval t = (D.A e u).coeff 4 *
      ((t-D.z e u 0)*(t-D.z e u 1)*(t-D.z e u 2)*(t-D.z e u 3)) :=
  by
    have he := congrArg (eval t)
      (Shift.factor (h.z_order e u).injective (h.edge e u) (h.root e u))
    simpa only [eval_mul,eval_C,eval_nodeProduct,Fin.prod_univ_four] using he

theorem w_order : StrictMono ![D.w 1,D.w 3,D.w 5,D.w 7] :=
  quartet (h.mono 1 3 (by decide) (by decide) (by decide))
    (h.mono 3 5 (by decide) (by decide) (by decide))
    (h.mono 5 7 (by decide) (by decide) (by decide))

theorem w_zero (i : Fin 4) : (D.P false).eval (![D.w 1,D.w 3,D.w 5,D.w 7] i) = 0 := by
  fin_cases i
  · exact h.weak 1 (by decide) (by decide) (by decide)
  · exact h.weak 3 (by decide) (by decide) (by decide)
  · exact h.weak 5 (by decide) (by decide) (by decide)
  exact h.weak 7 (by decide) (by decide) (by decide)

theorem weak_eval (t : ℝ) :
    (D.P false).eval t = (D.P false).coeff 4 *
      ((t-D.w 1)*(t-D.w 3)*(t-D.w 5)*(t-D.w 7)) := by
  have he := congrArg (eval t) (Shift.factor h.w_order.injective h.hi h.w_zero)
  simpa only [eval_mul,eval_C,eval_nodeProduct,Fin.prod_univ_four] using! he

theorem third (e u : Bool) (h₁ : D.z e u 1 < x) (h₂ : x < D.z e u 2) :
    0 < (D.A e u).eval x := by
  have h₀ := (h.upper e u (by decide : (0 : Fin 4) < 1)).trans h₁
  have h₃ := h₂.trans (h.upper e u (by decide : (2 : Fin 4) < 3))
  rw [h.edge_eval e u,mul_assoc _ (x-D.z e u 2)]
  exact mul_pos (h.top _ _) (mul_pos (mul_pos (sub_pos.mpr h₀) (sub_pos.mpr h₁))
    (mul_pos_of_neg_of_neg (sub_neg.mpr h₂) (sub_neg.mpr h₃)))

end Frame

namespace Pair

variable (a : Pin D r up) (b : Pin D r down)
theorem ne (h : Frame D) (e u : Bool) (hu : choice e r = u) :
    (D.A e u).eval a.t ≠ 0 := by
  have hh := congrArg (eval a.t)
    (Shift.factor (h.z_order e u).injective (h.edge e u) (h.root e u))
  rw [eval_mul,eval_C] at hh
  exact hh.symm ▸ mul_ne_zero (h.top e u).ne' (nodes_ne (a.avoid e u hu))

theorem balance (h : Frame D) (u v : Bool) (hu : choice false r = u) (hv : choice true r = v) :
    growth a.t b.t (D.P false) + growth a.t b.t (D.A false u) =
      step a.t b.t 0 + growth a.t b.t (D.P true) + growth a.t b.t (D.A true v) := by
  have he := change_value (a.balance_row u v hu hv) (b.balance_row u v hu hv)
  have hx : (X : ℝ[X]).eval a.t ≠ 0 := by rw [eval_X]; exact a.pos.ne'
  have hy : (X : ℝ[X]).eval b.t ≠ 0 := by rw [eval_X]; exact b.pos.ne'
  have ha : (X * D.P true).eval a.t ≠ 0 := by rw [eval_mul]; exact mul_ne_zero hx (a.sign true).ne
  have hb : (X * D.P true).eval b.t ≠ 0 := by rw [eval_mul]; exact mul_ne_zero hy (b.sign true).ne
  rwa [growth_mul (a.sign false).ne (b.sign false).ne (ne a h false u hu) (ne b h false u hu),
    growth_mul ha hb (ne a h true v hv) (ne b h true v hv),
    growth_mul hx hy (a.sign true).ne (b.sign true).ne,growth_X] at he

theorem edge_growth (h : Frame D) (e u : Bool) (hu : choice e r = u) :
    growth a.t b.t (D.A e u) = step a.t b.t (D.z e u 0) + step a.t b.t (D.z e u 1) +
      step a.t b.t (D.z e u 2) + step a.t b.t (D.z e u 3) := by
  have hs := h.z_order e u
  rw [factor_growth hs.injective (h.edge e u) (h.root e u) (ne a h e u hu) (ne b h e u hu),
    Fin.sum_univ_four]


theorem even_growth (h : Frame D) :
    growth a.t b.t (D.P false) = step a.t b.t (D.w 1) + step a.t b.t (D.w 3) +
      step a.t b.t (D.w 5) + step a.t b.t (D.w 7) := by
  rw [factor_growth h.w_order.injective h.hi h.w_zero (a.sign false).ne (b.sign false).ne,
    Fin.sum_univ_four]
  rfl

end Pair

end
end SPR.N9.Hub

