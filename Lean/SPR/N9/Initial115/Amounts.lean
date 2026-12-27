import SPR.N9.Quartic115.Prices

/-!
# The two logarithmic derivatives at the original first reading
-/
namespace SPR.N9.Twelve.Frame
noncomputable section

open Polynomial SPR.N8 SPR.N8.Fourth Filter Topology
variable (D : Frame)

theorem τs : D.τ < D.s := D.τb.trans (D.bc.trans D.cs)
theorem τd : D.τ < D.d := D.τs.trans D.sd
theorem τβ : D.τ < D.β := D.τx.trans D.xβ
theorem τh : D.τ < D.h := D.τβ.trans D.βh
theorem τν : D.τ < D.ν := D.τh.trans D.hν
theorem τk : D.τ < D.k := D.τβ.trans D.βk
theorem τj : D.τ < D.j := D.τh.trans (D.hm.trans D.mj)
theorem τl : D.τ < D.l := D.τν.trans (D.νδ.trans D.δl)
theorem τn : D.τ < D.n := D.τν.trans (D.νδ.trans D.δn)
theorem τη : D.τ < D.η := D.τa.trans (D.aρ.trans D.ρη)
theorem τc : D.τ < D.c := D.τb.trans D.bc

def cost (u : ℝ) := 1/(u-D.τ)
def old := 1/(D.τ-D.α)-1/D.τ

theorem gap_cost {u v : ℝ} (h : D.τ < u) (k : u < v) : D.cost v < D.cost u :=
  one_div_lt_one_div_of_lt (sub_pos.mpr h) (sub_lt_sub_right k _)

theorem linear_rate {u : ℝ} (h : D.τ < u) :
    Rate D.τ (fun t => t-u) (-D.cost u) := by
  unfold Rate cost
  simp only [← neg_sub D.τ u,div_neg,neg_neg,mul_one_div,div_self (sub_ne_zero.mpr h.ne)]
  exact (hasDerivAt_id' _).sub_const u

def oddCost := 1/D.τ-D.cost D.c-D.cost D.d-D.cost D.j-D.cost D.η-D.cost D.β-D.cost D.ν
def weakCost := -D.cost D.r-D.cost D.s-D.cost D.h-D.cost D.l
def lowCost := 1/(D.τ-D.α)-D.cost D.i-D.cost D.k-D.cost D.n

theorem odd_rate : Rate D.τ (fun t => D.g*D.odd t) D.oddCost := by
  have hu : Rate D.τ (fun t => t) (1/D.τ) := by
    unfold Rate
    rw [mul_one_div,div_self (D.αp.trans D.ατ).ne']
    exact hasDerivAt_id' _
  have hd := (Rate.constant D.g).mul ((((((hu.mul (D.linear_rate D.τc)).mul
    (D.linear_rate D.τd)).mul (D.linear_rate D.τj)).mul (D.linear_rate D.τη)).mul
    (D.linear_rate D.τβ)).mul (D.linear_rate D.τν))
  simpa only [zero_add,← sub_eq_add_neg] using! hd

end
end SPR.N9.Twelve.Frame
