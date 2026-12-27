import SPR.N9.FreeCells.Eta

/-!
# The common shift and the recovered first odd coordinate
-/

noncomputable section
namespace SPR.N9.FreeCells
open Dyadic FreeCalc FreeUnit WindowProof
open SingleCalc (pre post sqD sqU rootD rootU)
open SingleEnclosure (left right hi_left hi_right strict strict' below_one nonempty subp positive_one sqL sqH)
open WindowCalc (cap)
open FreeBounds
variable {v : State} {t : FreeUnit.Chart} {f : FreeCalc.Range} {p : Gaps} {a : Axes}

structure Shift (j : Head) (t : FreeUnit.Chart) : Prop where
  et : t.η + t.u ≤ val j.et
  eta : val j.eta ≤ t.η
  etaU : t.η ≤ val j.etaU
  X : t.ξ ≤ val j.X
  Xu : val j.X ≤ 1
  u : t.u ≤ val j.u
  uu : val j.u ≤ 1

theorem shifted (h : Fits v t) (r : First f t) (u : Second p t) (b : Third a t) :
    Shift (FreeCalc.head v f p a) t := by
  have he := early_upper h r u b
  have hu := upper_lo (t.ηξ.le.trans u.X) ((le_add_of_nonneg_right t.up.le).trans he)
  have hl := sub_clamp t.ηp.le h.x (addU b.p0 b.omega)
    (by linarith only [t.odd_eq] : t.ξ - (t.p₀+t.ω) ≤ t.η)
  refine ⟨he,hl,hu,upper_lo u.X ?_,(left _ _).trans u.Xu,upper_lo h.u ?_,
    (left _ _).trans h.uu⟩
  · exact (by linarith only [t.odd_eq] : t.ξ ≤ t.η + t.p₀+t.ω).trans
      (addU (addU hu b.p0) b.omega)
  · exact (by linarith : t.u ≤ t.η + t.u - t.η).trans (diff_upper he hl)

theorem left_quot {x y w W : ℝ} (hy : 0 ≤ y) (hx : y ≤ x) (hw : 0 ≤ w) (hu : w ≤ W) :
    y / (1 + W * y) ≤ x / (1 + w * x) := by
  have hp := hy.trans hx
  have hq := hw.trans hu
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [hx,mul_le_mul_of_nonneg_right hu (mul_nonneg hp hy)]

theorem nu_upper {j : Head} (b : Third a t) (d : Shift j t) :
    t.ν ≤ val (scale - divD (scale - j.u) (scale + mulU a.omega (scale - j.u))) := by
  have hp := nn (scale - j.u)
  have hx := diff_lower unit.le d.u t.uo.le
  have hh := left_quot hp hx t.ωp.le b.omega
  have hz := add_pos_of_pos_of_nonneg one_pos (mul_nonneg (nn a.omega) hp)
  have hl := ratio_lower (le_refl (val (scale - j.u))) (addU unit.ge (prod_upper le_rfl le_rfl hp)) hz
  rw [← t.ν_eq] at hh
  exact (le_sub_comm.mp (hl.trans hh)).trans (diff_upper unit.ge le_rfl)


end SPR.N9.FreeCells
end
