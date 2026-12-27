import SPR.N9.Short.Products

/-!
# Reading the same normal frame on a marked pair

The additional factor t is included in the balance and separated
only in the logarithm of the product.
-/

namespace SPR.N9.Short

open Polynomial SPR.General.RadiusBound Bands Ratio

variable {D : Data} {r : ℕ} {up down : Bool} {x y : ℝ}

namespace Pin

variable (a : Pin D r up) (b : Pin D r down)

theorem avoid (e u : Bool) (hu : choice e r = u) (k : Fin 4) :
    a.t ≠ D.z e u k := by
  rcases lt_or_ge (if up then r + 1 else r - 1) (level e k) with h|h
  · exact (a.before e u k hu h).ne
  exact (a.after e u k hu h).ne'

theorem ne (h : D.Valid) (e u : Bool) (hu : choice e r = u) :
    (D.A e u).eval a.t ≠ 0 := by
  have hh := congrArg (eval a.t)
    (Shift.factor (h.z_order e u).injective (h.edge e u) (h.root e u))
  rw [eval_mul,eval_C] at hh
  exact hh.symm ▸ mul_ne_zero (h.top e u).ne' (nodes_ne (a.avoid e u hu))

theorem balance_row (u v : Bool) (hu : choice false r = u) (hv : choice true r = v) :
    (D.P false * D.A false u).eval a.t = -(X * D.P true * D.A true v).eval a.t := by
  have hz := a.zero u v hu hv
  rw [Data.Q,eval_add] at hz
  exact eq_neg_of_add_eq_zero_left hz

theorem balance (h : D.Valid) (u v : Bool) (hu : choice false r = u) (hv : choice true r = v) :
    growth a.t b.t (D.P false) + growth a.t b.t (D.A false u) =
      step a.t b.t 0 + growth a.t b.t (D.P true) + growth a.t b.t (D.A true v) := by
  have he := change_value (a.balance_row u v hu hv) (b.balance_row u v hu hv)
  have hx : (X : ℝ[X]).eval a.t ≠ 0 := by rw [eval_X]; exact a.pos.ne'
  have hy : (X : ℝ[X]).eval b.t ≠ 0 := by rw [eval_X]; exact b.pos.ne'
  have ha : (X * D.P true).eval a.t ≠ 0 := by rw [eval_mul]; exact mul_ne_zero hx (a.sign true).ne
  have hb : (X * D.P true).eval b.t ≠ 0 := by rw [eval_mul]; exact mul_ne_zero hy (b.sign true).ne
  rwa [growth_mul (a.sign false).ne (b.sign false).ne (a.ne h false u hu) (b.ne h false u hu),
    growth_mul ha hb (a.ne h true v hv) (b.ne h true v hv),
    growth_mul hx hy (a.sign true).ne (b.sign true).ne,growth_X] at he

theorem edge_growth (h : D.Valid) (e u : Bool) (hu : choice e r = u) :
    growth a.t b.t (D.A e u) = step a.t b.t (D.z e u 0) + step a.t b.t (D.z e u 1) +
      step a.t b.t (D.z e u 2) + step a.t b.t (D.z e u 3) := by
  have hs := h.z_order e u
  rw [factor_growth hs.injective (h.edge e u) (h.root e u) (a.ne h e u hu) (b.ne h e u hu),
    Fin.sum_univ_four]


theorem even_growth (h : D.Valid) :
    growth a.t b.t (D.P false) = step a.t b.t (D.w 1) + step a.t b.t (D.w 3) +
      step a.t b.t (D.w 5) + step a.t b.t (D.w 7) := by
  rw [factor_growth h.w_order.injective h.hi h.w_zero (a.sign false).ne (b.sign false).ne,
    Fin.sum_univ_four]
  rfl

theorem odd_growth (h : D.Valid) :
    growth a.t b.t (D.P true) = step a.t b.t (D.w 2) + step a.t b.t (D.w 4) +
      step a.t b.t (D.w 6) := by
  rw [factor_growth h.odd_order.injective h.lo h.odd_zero (a.sign true).ne (b.sign true).ne,
    Fin.sum_univ_three]
  rfl

end Pin
end SPR.N9.Short


