import SPR.N9.Minor.Reach
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Scaled repeated differences on an actual differentiable function
-/

namespace SPR.N9.Minor

noncomputable section

open Cross.Cone
open Finset

namespace Site

variable (L : Site)

abbrev F := 1 + L.e

theorem F1 : 1 < L.F := lt_add_of_pos_right 1 L.ep
theorem Fp : 0 < L.F := zero_lt_one.trans L.F1

theorem den_pos : 0 < L.den := by
  have he := L.ep
  have hx := L.xp
  have hy := L.yp
  have hz := L.zp
  simp only [den,dens,N,Nat.cast_one]
  positivity

theorem base_pos : 0 < L.base := by
  have he := L.ep
  have hx := L.xp
  have hy := L.yp
  have hz := L.zp
  simp only [base,dens,N,Nat.cast_one]
  positivity

/-- Value and derivative at each of the three marks. -/
structure HasReadings (r : ℝ → ℝ) (j : Jet ℝ) : Prop where
  dif₀ : DifferentiableAt ℝ r 0
  dif₁ : DifferentiableAt ℝ r 1
  dif₂ : DifferentiableAt ℝ r L.F
  a : j.a = L.den ^ 2 * L.base * (r 1 - r 0 - deriv r 0)
  b : j.b = L.den ^ 2 * (r L.F - r 0 - L.F * deriv r 0)
  c : j.c = L.base ^ 2 * (r L.F - r 1 - L.e * deriv r 1)
  d : j.d = L.base * (r 1 - r L.F + L.e * deriv r L.F)

section
variable {L} {p q : Jet ℝ} {r s : ℝ → ℝ}

theorem HasReadings.merge (h : L.HasReadings r p) (k : L.HasReadings s q) (a : ℝ) :
    L.HasReadings (fun x ↦ r x + a * s x) (Minor.merge a p q) := by
  have da {x : ℝ} (hr : DifferentiableAt ℝ r x) (hs : DifferentiableAt ℝ s x) :
      HasDerivAt (fun t ↦ r t + a * s t) (deriv r x + a * deriv s x) x :=
    hr.hasDerivAt.add (hs.hasDerivAt.const_mul a)
  have h₀ := da h.dif₀ k.dif₀
  have h₁ := da h.dif₁ k.dif₁
  have h₂ := da h.dif₂ k.dif₂
  refine ⟨h₀.differentiableAt,h₁.differentiableAt,h₂.differentiableAt,?_,?_,?_,?_⟩
  · rw [h₀.deriv]
    simp only [Minor.merge,h.a,k.a]
    ring
  · rw [h₀.deriv]
    simp only [Minor.merge,h.b,k.b]
    ring
  · rw [h₁.deriv]
    simp only [Minor.merge,h.c,k.c]
    ring
  · rw [h₂.deriv]
    simp only [Minor.merge,h.d,k.d]
    ring

theorem hasBlend {n : ℕ} {w : ℕ → ℝ} {f : ℕ → ℝ → ℝ} {j : ℕ → Jet ℝ}
    (h : ∀ i < n, L.HasReadings (f i) (j i)) :
    L.HasReadings (fun t ↦ ∑ i ∈ range n, w i * f i t) (blend n w j) := by
  induction n with
  | zero =>
    simp only [blend,range_zero,sum_empty]
    constructor <;> simp
  | succ n ih =>
    have hs := (ih fun i hi ↦ h i (by omega)).merge (h n (by omega)) (w n)
    simpa only [blend,merge,sum_range_succ] using hs

end
end Site

end
end SPR.N9.Minor

