import SPR.N9.Laurent.Frame

/-!
# Logarithmic equality before and after translation
-/

namespace SPR.N9.Laurent

noncomputable section

open Polynomial SPR.N8 SPR.N9.Spur
open SPR.N8.Twin (Pair quad)
open SPR.N8.Five (Layout Form)
open SPR.N8.Middle (Width)
open SPR.N8.Tail56 (Meter)

open Middle
open Fourth Filter Topology

theorem logEquation (B : Data) (h : Touch B false) :
    2 * (1 / (B.m - B.x) + 1 / (B.m - B.y))+
      (2 * (1 / (B.m - B.τ)) + B.L.rate B.m) =
    1 / (B.m - B.r) + 1 / (B.m - B.s) + 1 / (B.m - B.h) + 1 / (B.m - B.l) + slope B.E B.m := by
  have hm : 0 < B.H.eval B.m ∧ B.S B.L B.m + B.δ * B.X B.m * B.E.eval B.m = 0 := h.2
  have hs := B.lower_pos B.hm B.ml
  have hl := pos_of_mul_pos_right (pos_of_mul_pos_right hs (sq_nonneg _)) (sq_nonneg (B.m - B.τ))
  have hd {a : ℝ} (ha : a < B.m) : Rate B.m (fun z => z - a) (1 / (B.m - a)) := by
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
  have hr := (Rate.linear (B.ra.trans (B.ax.trans B.xm)).ne').mul
    (Rate.linear (B.sv.trans B.vm).ne')
  have hh := (hr.mul (Rate.linear B.hm.ne')).mul (Rate.linear B.ml.ne)
  have hy := ((Rate.constant B.δ).mul hh).mul hw
  simp only [zero_add] at hy
  have hp : IsLocalMin (fun z => B.S B.L z + B.δ * B.X z * B.E.eval z) B.m := by
    filter_upwards [lt_mem_nhds B.pm'] with z hz
    rw [hm.2]
    exact B.left z hz
  exact ht.equal hy hp hm.2 hs


namespace Frame

variable (F : Frame)

theorem slope_shift :
    Middle.slope F.E F.A.m = Middle.slope F.B.E F.B.m := by
  have he : F.A.m - F.I.ρ = F.B.m := add_sub_cancel_right _ _
  have h := (F.B.E.hasDerivAt (F.A.m - F.I.ρ)).scomp (h := fun t ↦ t - F.I.ρ) F.A.m
    ((hasDerivAt_id' F.A.m).sub_const F.I.ρ)
  have hd : F.E.derivative.eval F.A.m = F.B.E.derivative.eval F.B.m := by
    apply (F.E.hasDerivAt F.A.m).unique
    simp only [Function.comp_def,smul_eq_mul,one_mul] at h
    simp_rw [← F.evalE] at h
    rwa [he] at h
  rw [Middle.slope,Middle.slope,hd,evalE,he]

end Frame

end
end SPR.N9.Laurent

