import SPR.N8.Bounds566.EarlyPass
import SPR.N8.Bounds566.ChordCaps
import SPR.N8.Projection566.SlopeCap

/-!
# Updating the early ratios from a common payment
-/

namespace SPR.N8.Bounds566

noncomputable section

open Dyadic Projection566

variable {A : Profile} {b : Cell}

namespace Fits

theorem c₀ (h : Fits A b) : Lo b.c₀ A.c :=
  h.c.best (vhalf.le.trans A.half_c.le : Lo half A.c)

theorem mu (h : Fits A b) : Hi b.mu A.μ := by
  have hp : 0 < b.c₀ := lt_of_lt_of_le (by decide : 0 < half) (le_max_right _ _)
  exact (((h.Q.mul h.P).mul h.G).div h.c₀ hp).to A.μp.le A.μ_eq.le

theorem pay (h : Fits A b) {v : ℕ} (hv : Lo v A.μ) : Fits A (b.pay v) := by
  have hw := hv.mul h.c₀
  rw [A.μ_eq, div_mul_cancel₀ _ A.cp.ne'] at hw
  have h₁ := hw.div (h.P.mul h.G) (mul_pos A.pp A.gp)
  have h₂ := hw.div (h.Q.mul h.G) (mul_pos A.qp A.gp)
  rw [mul_assoc, mul_div_cancel_right₀ _ (mul_pos A.pp A.gp).ne'] at h₁
  rw [mul_comm A.q A.p, mul_assoc, mul_div_cancel_right₀ _ (mul_pos A.qp A.gp).ne'] at h₂
  exact { h with q := h.q.best h₁, p := h.p.best h₂ }

theorem slope (h : Fits A b) : Fits A b.slope := by
  unfold Cell.slope
  split
  · rename_i he
    have hh := (h.G.mul h.Q).le.trans ((vle.mpr he).trans h.e.square.le)
    have hv := (h.g.sub h.E (A.e1.trans A.g1).le).div (h.E.mul (Hi.compl h.s A.σ1.le))
      (mul_pos A.ep (sub_pos.mpr A.σ1))
    have ht := Hi.one.ratio (Lo.one.add hv) A.qp.le A.q1.le (A.rational hh)
    exact { h with Q := h.Q.best ht }
  · exact h

end Fits

end
end SPR.N8.Bounds566
