import SPR.N9.Test667.Basics

/-!
# Directed bounds for the two width estimates and the normalized distance
-/
namespace SPR.N9.Test667.Fits
noncomputable section

open SPR.N8.Dyadic LastSeven
variable {D : Panel} {c : Cell}
variable (h : Fits D c)
include h

theorem beta : Lo (down c.t c.b) D.b := D.dB ▸ h.t.mul h.b
theorem beta_hi : Hi (high c.T c.B) D.b := D.dB ▸ h.T.mul h.B

theorem fact : Hi c.fact D.fact :=
  (Hi.compl h.beta D.bu.le).mul
    (Hi.compl (h.beta.mul h.x) ((mul_lt_of_lt_one_right D.bp D.Xu).trans D.bu).le)

theorem eu : Hi c.eu D.eu :=
  h.fact.div (Lo.one.add (h.x.mul (h.t.div h.M D.np))) (by unfold unit; omega)

theorem er : Hi c.er D.er :=
  h.fact.div (Lo.one.add (h.x.mul ((Lo.compl h.beta_hi D.bu.le).add
    ((h.t.mul h.y).div h.M D.np)))) (by unfold unit; omega)

theorem V : Lo c.V D.V := by
  have h₁ : Lo (c.t - high c.M c.eu) D.V := by
    rcases le_total (D.n*D.eu) D.d with hv|hv
    · exact (h.t.sub (h.M.mul h.eu) hv).to D.offset_V.le
    rw [Nat.sub_eq_zero_of_le (vle.mp (h.t.le.trans (hv.trans (h.M.mul h.eu).le)))]
    exact Lo.zero D.Vp.le
  apply h₁.best
  rcases le_total 1 (D.s*D.Y+D.s) with hv|hv
  · exact (h.t.mul (((h.i.mul h.y).add h.i).sub Hi.one hv)).to D.pole_V.le
  rw [Nat.sub_eq_zero_of_le ((((h.i.mul h.y).add h.i).to hv).ok Hi.one)]
  simp only [down,mul_zero,Nat.zero_div]
  exact Lo.zero D.Vp.le

theorem flow : Hi c.F D.flow := by
  have he := D.flow_pos
  rw [D.flow_eq] at he ⊢
  exact Hi.compl ((h.m.mul h.e).div (Hi.one.add (h.M.mul h.B))
    (add_pos zero_lt_one (mul_pos D.np D.Bp))) (by linarith only [he])

end
end SPR.N9.Test667.Fits
