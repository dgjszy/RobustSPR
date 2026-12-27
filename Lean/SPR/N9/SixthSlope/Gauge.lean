import SPR.N9.SixthSlope.Upper

/-!
# Adding relative derivatives at a positive contact
-/
namespace SPR.N9.LastSeven.Face
noncomputable section

open Polynomial SPR.General SPR.General.RadiusBound Bands Normal Limit
open scoped Topology
open Ratio
variable (M : Face)

structure Gauge (x : ℝ) (f : ℝ → ℝ) (u : ℝ) : Prop where
  nz : f x ≠ 0
  rate : HasDerivAt f (u*f x) x

namespace Gauge

variable {x y u v : ℝ} {f g : ℝ → ℝ}

theorem mul (h : Gauge x f u) (k : Gauge x g v) :
    Gauge x (fun t ↦ f t*g t) (u+v) := by
  refine ⟨mul_ne_zero h.nz k.nz,?_⟩
  convert h.rate.mul k.rate using 1
  ring

theorem sq (h : Gauge x f u) : Gauge x (fun t ↦ (f t)^2) (2*u) := by
  simp only [pow_two,two_mul]
  exact h.mul h

theorem left (h : y < x) : Gauge x (fun t ↦ t-y) (1/(x-y)) := by
  refine ⟨(sub_pos.mpr h).ne',?_⟩
  rw [div_mul_cancel₀ _ (sub_pos.mpr h).ne']
  exact (hasDerivAt_id' x).sub_const y

theorem right (h : x < y) : Gauge x (fun t ↦ y-t) (-(1/(y-x))) := by
  refine ⟨(sub_pos.mpr h).ne',?_⟩
  rw [neg_mul,div_mul_cancel₀ _ (sub_pos.mpr h).ne']
  exact (hasDerivAt_id' x).const_sub y

theorem coeff (h : 0 < y) : Gauge x (fun _ ↦ y) 0 :=
  ⟨h.ne',by rw [zero_mul]; exact hasDerivAt_const _ _⟩

theorem poly {P : ℝ[X]} (h : 0 < P.eval x) :
    Gauge x (fun t ↦ P.eval t) (P.derivative.eval x/P.eval x) :=
  ⟨h.ne',by rw [div_mul_cancel₀ _ h.ne']; exact P.hasDerivAt x⟩

theorem agree (h : Gauge x f u) (k : Gauge x g v)
    (hp : 0 < x) (hs : ∀ t : ℝ, 0 ≤ t → g t ≤ f t)
    (he : f x = g x) : u = v := by
  have hm : IsLocalMin (fun t ↦ f t - g t) x := by
    filter_upwards [Ioi_mem_nhds hp] with t ht
    simp only [he,sub_self]
    exact sub_nonneg.mpr (hs t (le_of_lt ht))
  have hh := hm.hasDerivAt_eq_zero (h.rate.sub k.rate)
  rw [he,← sub_mul] at hh
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right k.nz)

end Gauge

end
end SPR.N9.LastSeven.Face
