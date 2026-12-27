import SPR.N8.Tail56.Relative
import SPR.N8.Five.Actual

/-!
# Logarithmic slope at the fifth-cell contact
-/

namespace SPR.N8.Tail56

open Polynomial

noncomputable section

open Five Five.Interp Middle

variable {B : Data} (I : Interp B)

open Fourth Filter Topology

theorem logEquation (B : Data) (h : Touch B false) :
    2 * (1 / (B.m - B.x) + 1 / (B.m - B.y))+
      (2 * (1 / (B.m - B.τ)) + B.L.rate B.m) =
    1 / (B.m - B.r) + 1 / (B.m - B.s) + 1 / (B.m - B.h) + 1 / (B.m - B.l) + slope B.E B.m := by
  have hm : 0 < B.H.eval B.m ∧ B.S B.L B.m+B.δ*B.X B.m*B.E.eval B.m = 0 := h
  have hs := B.lower_pos B.hm B.ml
  have hl := pos_of_mul_pos_right (B.Rpos hs) (sq_nonneg (B.m-B.τ))
  have hd {a : ℝ} (ha : a < B.m) : Rate B.m (fun z => z-a) (1/(B.m-a)) := by
    unfold Rate
    rw [mul_one_div,div_self (sub_pos.mpr ha).ne']
    exact (hasDerivAt_sub_const_iff _).mpr (hasDerivAt_id' B.m)
  have hg : Rate B.m B.L.val (B.L.rate B.m) := Twin.Data.normalized B.L hl
  have ht := ((hd B.xm).mul (hd B.ym)).square.mul
    ((hd (B.τx.trans B.xm)).square.mul hg)
  have hw : Rate B.m (fun z => B.E.eval z) (slope B.E B.m) := by
    unfold Rate Middle.slope
    rw [mul_div_cancel₀ _ (B.ew.pos _ B.pm').ne']
    exact B.E.hasDerivAt B.m
  have hr := (Rate.linear (rm (B := B)).ne').mul (Rate.linear (sm (B := B)).ne')
  have hh := (hr.mul (Rate.linear B.hm.ne')).mul (Rate.linear B.ml.ne)
  have hy := ((Rate.constant B.δ).mul hh).mul hw
  simp only [zero_add] at hy
  have hp : IsLocalMin (fun z => B.S B.L z+B.δ*B.X z*B.E.eval z) B.m := by
    filter_upwards [lt_mem_nhds B.pm'] with z hz
    rw [hm.2]
    exact B.left z hz
  exact ht.equal hy hp hm.2 hs

end
end SPR.N8.Tail56
