import SPR.N8.Terminal445.Contact

/-!
# Taking the actual logarithmic derivatives at the last minimum
-/

namespace SPR.N8.Terminal445

noncomputable section

open Polynomial Five Middle Fourth

namespace Contact

variable (C : Contact)

open Filter Topology

private theorem linear {t a : ℝ} (he : t ≠ a) : Rate t (fun x => x - a) (1 / (t - a)) := by
  unfold Rate
  rw [mul_one_div, div_self (sub_ne_zero.mpr he)]
  exact (hasDerivAt_id' _).sub_const _

def aRate := 0 + (1 / C.p + (1 / (C.p - C.c) + 1 / (C.p - C.d) + 1 / (C.p - C.j))) +
  slope C.D C.p

def bRate := 0 + (1 / (C.p - C.r) + 1 / (C.p - C.s) + 1 / (C.p - C.h) +
  1 / (C.p - C.l)) + slope C.E C.p

def sRate := 2 * (1 / (C.p - C.x) + 1 / (C.p - C.y)) +
  (2 * (1 / (C.p - C.τ)) + C.L.rate C.p)

theorem odd_rate : Rate C.p C.A C.aRate := by
  have ht : Rate C.p (fun t => t) (1 / C.p) := by
    unfold Rate
    rw [mul_one_div, div_self C.ppos.ne']
    exact hasDerivAt_id' _
  have hu := ht.mul (((Rate.linear C.cp.ne').mul
    (Rate.linear (C.dj.trans C.jp).ne')).mul (Rate.linear C.jp.ne'))
  have hd : Rate C.p (fun t => C.D.eval t) (slope C.D C.p) := poly_deriv (C.dw.pos _ C.ppos)
  exact ((Rate.constant C.γ).mul hu).mul hd

theorem even_rate : Rate C.p C.B C.bRate := by
  have hu := (((Rate.linear C.rp.ne').mul (Rate.linear C.sp.ne')).mul
    (Rate.linear C.hp.ne')).mul (Rate.linear C.pl.ne)
  have hd : Rate C.p (fun t => C.E.eval t) (slope C.E C.p) := poly_deriv (C.ew.pos _ C.ppos)
  exact ((Rate.constant C.δ).mul hu).mul hd

theorem S_rate : Rate C.p (C.S C.L) C.sRate := by
  have hl : Rate C.p C.L.val (C.L.rate C.p) := by
    rw [Rate, Twin.Pair.rate, mul_div_cancel₀ _ C.residual_pos.ne']
    exact C.L.deriv _
  exact ((linear C.xp.ne').mul (linear C.yp.ne')).square.mul
    ((linear (C.τr.trans C.rp).ne').square.mul hl)

theorem stationary :
    C.S C.L C.p * C.sRate + C.A C.p * C.aRate + C.B C.p * C.bRate = 0 := by
  have hm : IsLocalMin (fun t => C.S C.L t + C.A t + C.B t) C.p := by
    filter_upwards [Ioi_mem_nhds C.ppos] with t ht
    change C.S C.L C.p + C.γ * C.T C.p * C.D.eval C.p +
      C.δ * C.X C.p * C.E.eval C.p ≤ _
    rw [C.zero]
    exact C.weak t ht
  exact hm.hasDerivAt_eq_zero ((HasDerivAt.add C.S_rate C.odd_rate).add C.even_rate)

end Contact

end
end SPR.N8.Terminal445
