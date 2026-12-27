import SPR.N8.Bounds566.EarlyPass
import SPR.N8.Bounds566.Order
import SPR.N8.Projection566.Tail

/-!
# The two even spacing tests and the reciprocal endpoints
-/

namespace SPR.N8.Bounds566

noncomputable section

open Dyadic Projection566

variable {A : Profile} {b : Cell}

namespace Fits

theorem spacing (h : Fits A b) {j : ℕ} {x : ℝ} (hl : Lo j x) (hu : x < 1) :
    Lo (b.spacing j) (A.R x) := by
  have ht := (mul_lt_of_lt_one_right A.ap hu).trans A.a1
  exact (h.lowA.mul hl.square).div ((Hi.compl (h.lowA.mul hl) ht.le).mul
    (Hi.compl hl hu.le)) (mul_pos (sub_pos.mpr ht) (sub_pos.mpr hu))

theorem rx (h : Fits A b) : Lo b.rx (A.R A.X) := h.spacing h.x A.X1
theorem ri (h : Fits A b) : Lo b.ri (A.R A.I) := h.spacing h.i A.I1

theorem fromI (h : Fits A b) : Lo b.fromI A.Z := by
  have hv := h.ri.div (Hi.compl (h.n.div h.I A.Ip) (sub_nonneg.mp A.N_I.le)) A.N_I
  have h₁ := h.I.mul (Hi.compl hv ((div_lt_one A.N_I).mpr A.RI_N).le)
  have h₂ := h.I.mul (Hi.compl h.ri.sqrt
    ((Real.sqrt_le_sqrt A.RI_one.le).trans_eq Real.sqrt_one))
  unfold Cell.fromI
  rcases le_total (root b.ri) (quot b.ri (unit - quot b.n b.I)) with he | he
  · rw [max_eq_right he]
    exact h₁.discount h.x A.Zp.le A.Z_N
  · rw [max_eq_left he]
    exact h₂.discount h.x A.Zp.le A.Z_I

theorem even (h : Fits A b) : Fits A b.even := by
  have hn := (h.I.mul (Hi.compl h.ri A.RI_one.le)).to A.Np.le A.N_even
  have hz := ((h.rx.div h.M A.Mp).to A.RX_Z).best (h.rx.sqrt.to A.Z_X)
  exact { h with
    m := h.m.best (h.rx.to A.RX_M.le)
    N := h.N.best hn
    z := h.z.best (hz.best h.fromI) }

end Fits

end
end SPR.N8.Bounds566
