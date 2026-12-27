import SPR.N9.FreeUnit.Range

/-!
# Two bounds for the same normalized even product
-/

noncomputable section
namespace SPR.N9.FreeUnit.Chart
open FreePin FreePin.Layout Terminal Terminal.Frame
variable (V : Chart)

def prod := (V.ρ + V.f) * (V.π + V.f)
def G := (V.E + V.a) * (V.Q + V.a) / (V.q + V.E + V.a)
def tax := V.prod / (V.q + V.f)
def share := V.src.evenTax / (V.src.q - V.src.v)

theorem prod_pos : 0 < V.prod :=
  mul_pos (add_pos V.ρp V.fp) (add_pos (V.cp.trans V.cπ) V.fp)
theorem G_pos : 0 < V.G := div_pos (mul_pos (add_pos V.Ep V.ap) (add_pos V.Qp V.ap))
  (add_pos (add_pos V.qp V.Ep) V.ap)

theorem tax_pos : 0 < V.tax := div_pos V.prod_pos (add_pos V.qp V.fp)
theorem share_pos : 0 < V.share := div_pos V.src.evenTax_pos (sub_pos.mpr V.src.vq)
theorem loc_plus (t : ℝ) : V.loc t + V.f = (t - V.src.α) / V.unit := by
  rw [loc,f,← add_div,sub_add_sub_cancel]

theorem prod_eq : V.prod = V.src.evenProduct / V.unit ^ 2 := by
  rw [prod,ρ,π,V.loc_plus,V.loc_plus,div_mul_div_comm,sq]
  rfl

theorem tax_eq : V.tax = (V.src.evenProduct / (V.src.q - V.src.α)) / V.unit := by
  have := V.pos
  have := sub_pos.mpr (V.src.α_v.trans V.src.vq)
  rw [tax,V.prod_eq,q,V.loc_plus]
  field_simp

theorem share_eq : V.share = (V.β + V.tax) / V.Q := by
  rw [V.tax_eq,β,Q,← add_div,div_div_div_cancel_right₀ V.pos.ne']
  rfl

theorem Ea : V.E + V.a = (V.src.n - V.src.i) / V.unit := by
  rw [E,a,← add_div,lateUnit,sub_add_sub_cancel]
theorem Qa : V.Q + V.a = (V.src.q - V.src.i) / V.unit := by
  rw [Q,a,← add_div,sub_add_sub_cancel]

theorem G_eq : V.G = V.src.gainProduct / V.unit := by
  have := V.pos
  have := add_pos (sub_pos.mpr V.src.zq) (sub_pos.mpr V.src.igN)
  rw [G,add_assoc,V.Ea,V.Qa,q,loc,← add_div,gainProduct]
  field_simp

theorem prod_bound : V.prod < V.β * V.G := by
  rw [V.prod_eq,V.G_eq,β,div_mul_div_comm,sq]
  exact div_lt_div_of_pos_right V.src.even_product_bound (mul_pos V.pos V.pos)

theorem tax_early : V.tax < V.β * V.G / V.q :=
  div_lt_div₀ V.prod_bound (le_add_of_nonneg_right V.fp.le) (mul_pos V.βp V.G_pos).le V.qp


end SPR.N9.FreeUnit.Chart
end
