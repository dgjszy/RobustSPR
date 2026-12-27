import Mathlib.Analysis.Calculus.Deriv.Add
import SPR.N8.Central.Poles

/-!
# Exact two-point differences, including coincident arguments

The symmetric divided differences are defined even on the diagonal.
For the two-pole quotient the diagonal also computes the derivative.
-/

namespace SPR.N8.Central

open Polynomial

noncomputable section

def sec (p : ℝ[X]) (r n a b : ℝ) :=
  C₀ p r n - a - b - U p r n / ((a - r) * (b - r)) + V p r n / ((n - a) * (n - b))

def bias (p : ℝ[X]) (z N n a b : ℝ) :=
  Z p z n N / ((N - a) * (N - b)) - B₀ p z N n / ((n - a) * (n - b))

variable {p : ℝ[X]} {r N n a b : ℝ}

private theorem left (c : ℝ) (ha : r < a) (hb : r < b) :
    c / (b - r) - c / (a - r) = -(b - a) * (c / ((a - r) * (b - r))) := by
  have h₁ := sub_pos.mpr ha
  have h₂ := sub_pos.mpr hb
  field_simp
  ring

private theorem right (c : ℝ) (ha : a < n) (hb : b < n) :
    c / (n - b) - c / (n - a) = (b - a) * (c / ((n - a) * (n - b))) := by
  have h₁ := sub_pos.mpr ha
  have h₂ := sub_pos.mpr hb
  field_simp
  ring

theorem sec_Z (hd : p.natDegree ≤ 4) (hp : 0 < p.coeff 4)
    (hr : r < a) (hab : a < b) (hn : b < n) :
    Z p r n b - Z p r n a = (b - a) * sec p r n a b := by
  rw [expand_Z hd hp (hr.trans hab) hn,expand_Z hd hp hr (hab.trans hn),sec]
  linear_combination left (U p r n) hr (hr.trans hab) + right (V p r n) (hab.trans hn) hn

theorem sec_G (hd : p.natDegree ≤ 4) (hp : 0 < p.coeff 4)
    (hr : r < a) (hab : a < b) (hN : b < N) (hn : N < n) :
    G p r N n b - G p r N n a =
      (b - a) * (1 - P₀ p r N n / ((a - r) * (b - r)) + bias p r N n a b) := by
  have hb := hN.trans hn
  rw [expand_G hd hp (hr.trans hab) hN hn,expand_G hd hp hr (hab.trans hN) hn,bias]
  linear_combination left (P₀ p r N n) hr (hr.trans hab) +
    right (Z p r n N) (hab.trans hN) hN - right (B₀ p r N n) (hab.trans hb) hb

theorem deriv_Z (hd : p.natDegree ≤ 4) (hp : 0 < p.coeff 4) (hr : r < a) (hn : a < n) :
    HasDerivAt (Z p r n) (sec p r n a a) a := by
  have ht := hasDerivAt_id' a
  have h₁ := (sub_pos.mpr hr).ne'
  have h₂ := (sub_pos.mpr hn).ne'
  have h₃ := (hasDerivAt_const a (U p r n)).div (ht.sub_const r) h₁
  have h₄ := (hasDerivAt_const a (V p r n)).div (ht.const_sub n) h₂
  have hh := (((((ht.pow 2).neg.add (ht.const_mul (C₀ p r n))).add_const
    (D₀ p r n)).add h₃).add h₄)
  apply HasDerivAt.congr_of_eventuallyEq _ (f :=
    fun t ↦ -t^2+C₀ p r n*t+D₀ p r n+U p r n/(t-r)+V p r n/(n-t))
  · filter_upwards [Ioo_mem_nhds hr hn] with t h
    exact expand_Z hd hp h.1 h.2
  · convert hh using 1
    unfold sec
    ring

end
end SPR.N8.Central
