import SPR.N8.TailPeak.MainTerms
import SPR.N8.TailPeak.WidthTerms

/-!
# The same first and second derivative tests for every width term
-/

namespace SPR.N8.TailPeak

open Polynomial

noncomputable section

open Five

namespace Point

variable (P : Point)

open Filter Topology

theorem stationary :
    (P.S P.L P.t * P.slope - (∑ i, P.even i P.t * P.pace (4 - i.val))-
      ∑ i, P.odd i P.t * (P.G - (4 - i.val))) = 0 ∧
    (P.S P.L P.t * P.curve - (∑ i, P.even i P.t * P.bend (4 - i.val))-
      ∑ i, P.odd i P.t * ((4 - i.val) * (5 - i.val - 2 * P.G))) ≤ 0 := by
  have h := (P.base.sub (Relative.sum P.evenInfo)).sub (Relative.sum P.oddInfo)
  rw [P.difference] at h
  exact h.maximum P.reference (P.wp P.jt)
    ((lt_mem_nhds P.jt).mono (fun _ hx => P.wp hx)) P.peak

theorem even_nn (i : Fin 5) : 0 ≤ P.even i P.t :=
  mul_nonneg (mul_nonneg P.dp.le (P.ew.coeff _))
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr P.rt.le)
      (sub_nonneg.mpr P.st.le)) (sub_nonneg.mpr P.ht.le)) (sub_nonneg.mpr P.tl.le))
      (pow_nonneg P.pos.le _))

theorem odd_nn (i : Fin 5) : 0 ≤ P.odd i P.t :=
  mul_nonneg (mul_nonneg P.gp.le (P.dw.coeff _))
    (mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr P.ct.le)
      (sub_nonneg.mpr P.dt.le)) (sub_nonneg.mpr P.jt.le)) (pow_nonneg P.pos.le _))

end Point

end
end SPR.N8.TailPeak
