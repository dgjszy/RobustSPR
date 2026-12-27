import SPR.N9.Span45.Normalize

/-!
# A single budget must pay both late readings at once
-/
namespace SPR.N9.Across45.Layout
noncomputable section

open Polynomial Normal Bands Ratio
variable (L : Layout)

def room := ((1 + L.right L.k)*(1 + L.right L.p))/(1+L.right L.d)-1

theorem available : L.capital-1 < L.room :=
  sub_lt_sub_right ((lt_div_iff₀ (add_pos one_pos (L.rplus L.vd))).mpr L.capital_ceiling) _

theorem room_lt : L.room < L.right L.p := by
  unfold room
  rw [sub_lt_iff_lt_add,div_lt_iff₀ (add_pos one_pos (L.rplus L.vd))]
  have h := L.rmono L.vd (L.dx.trans L.xk)
  linarith only [mul_lt_mul_of_pos_right h (add_pos one_pos (L.rplus L.vp))]

def ask (t : ℝ) :=
  ((L.right t+L.left L.b)*(L.right t-L.right L.m)*(L.right t-L.right L.p)) /
    (L.right t*(1+L.right t)*(L.right L.d-L.right t))

theorem payment {t : ℝ} (ht : t = L.h ∨ t = L.γ) :
    L.ask t < L.capital-1 := by
  have I : L.Probe t := ⟨ht⟩
  have hh := sub_pos.mpr (L.rmono L.vd I.dt)
  have hp := add_pos one_pos I.qp
  unfold ask
  rw [div_lt_iff₀ (mul_pos (mul_pos I.qp hp) hh)]
  refine I.price.trans ?_
  have h := mul_lt_mul_of_pos_right (L.debit ht) (mul_pos hh I.qp)
  linarith only [h]

theorem simultaneous :
    max (L.ask L.h) (L.ask L.γ) < L.capital-1 ∧ L.capital-1 < L.room ∧
    L.room < L.right L.p := by
  exact ⟨max_lt (L.payment (.inl rfl)) (L.payment (.inr rfl)),L.available,L.room_lt⟩

end
end SPR.N9.Across45.Layout
