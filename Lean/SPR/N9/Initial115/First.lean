import SPR.N9.Initial115.Amounts

/-!
# Paying for the displacement of the true first root
-/
namespace SPR.N9.Twelve.Frame
noncomputable section

open Polynomial SPR.N8 SPR.N8.Fourth Filter Topology
variable (D : Frame)

theorem first_cost (h : D.Live) (hn : ∀ t, 0 ≤ t → 0 ≤ D.S t) :
    D.oddCost = D.weakCost + D.lowCost := by
  have hw : Rate D.τ D.weak D.weakCost :=
    (((D.linear_rate D.τr).mul (D.linear_rate D.τs)).mul (D.linear_rate D.τh)).mul
      (D.linear_rate D.τl)
  have h₀ : Rate D.τ (fun t => t-D.α) (1/(D.τ-D.α)) := by
    unfold Rate
    rw [mul_one_div,div_self (sub_pos.mpr D.ατ).ne']
    exact (hasDerivAt_id' _).sub_const _
  have hl : Rate D.τ D.low D.lowCost :=
    (((h₀.mul (D.linear_rate D.τi)).mul (D.linear_rate D.τk)).mul
      (D.linear_rate D.τn))
  have he : D.g*D.odd D.τ+D.weak D.τ*D.low D.τ = 0 := (add_comm _ _).trans h.first
  apply D.odd_rate.equal (hw.mul hl) _ he (mul_pos D.gp D.odd_τ)
  filter_upwards [lt_mem_nhds (D.αp.trans D.ατ)] with t ht
  change D.g*D.odd D.τ+D.weak D.τ*D.low D.τ ≤ _
  rw [he,add_comm]
  exact hn _ ht.le

theorem first_budget (h : D.Live) (hn : ∀ t, 0 ≤ t → 0 ≤ D.S t) :
    D.cost D.r - D.cost D.η - D.cost D.c < D.old := by
  have h₁ := D.gap_cost D.τs (D.sd.trans (D.dx.trans D.xβ))
  have h₂ := D.gap_cost D.τi D.id'
  have h₃ := D.gap_cost D.τh (D.hm.trans D.mj)
  have h₄ := D.gap_cost D.τk (D.kγ.trans D.γν)
  have h₅ : 0 < D.cost D.n := one_div_pos.mpr (sub_pos.mpr D.τn)
  have h₆ : 0 < D.cost D.l := one_div_pos.mpr (sub_pos.mpr D.τl)
  have ht := D.first_cost h hn
  unfold oddCost weakCost lowCost at ht
  unfold old
  linarith only [ht,h₁,h₂,h₃,h₄,h₅,h₆]

end
end SPR.N9.Twelve.Frame
