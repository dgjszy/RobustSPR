import SPR.N8.Bounds445.BoostBase
import SPR.N8.Bounds445.Theta

/-!
# Selecting the affine endpoint after bounding the slope
-/

namespace SPR.N8.Bounds445

noncomputable section

open Dyadic

open Scale44 Shared44 Projection445

namespace Fits

variable {P : Profile} {b : Cell} (h : Fits P b)

theorem posOf {a : ℕ} (ha : 0 < a) : 0 < val a := vzero.symm.trans_lt (vlt.mpr ha)

theorem align {t y z : ℝ} (hy : 0 < y) (hh : (t - z) * (1 - 3 * y) ≤ 0) :
    t / y - 3 * t ≤ z / y - 3 * z := by
  field_simp
  linarith only [hh]

include h

theorem base (hb : b.base ≠ 0) : 2 * P.G.P P.Q.σ ≤ val b.base := by
  unfold Cell.base at hb ⊢
  split
  · split
    · rename_i hx
      have hx' := (posOf hx).trans_le h.x.le
      have hh := (Hi.one.times 2).add ((h.speed.div h.x hx).times 2)
      exact (posBase P hx').trans (by simpa using hh.le)
    · split
      · rename_i hv
        have hh := ((h.K.times 2).add h.speed).add ((h.T.div h.v.sqrt hv).times 2)
        exact (massBase P).trans (by simpa using hh.le)
      · rename_i hs hx hv
        simp only [hs, if_true, if_neg hx, if_neg hv, ne_eq, not_true_eq_false] at hb
  · rename_i hp
    have hh := h.sign
    rw [if_neg hp] at hh
    exact (negBase P hh).trans (by simpa using ((h.K.times 2).add h.speed).le)

theorem affine (hi : 0 < b.i) :
    let u := if 3 * b.i < unit then b.T else b.t
    P.G.t / P.G.i - 3 * P.G.t ≤ val (quoHi u b.i) - 3 * val u := by
  intro u
  have hp := posOf hi
  have he : (P.G.t - val u) * (1 - 3 * val b.i) ≤ 0 := by
    unfold u
    split
    · rename_i ht
      have hv := vlt.mpr ht
      rw [vmul, vone, Nat.cast_ofNat] at hv
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.T.le)
        (sub_nonneg.mpr hv.le)
    · rename_i ht
      have hv := vle.mpr (not_lt.mp ht)
      rw [vmul, vone, Nat.cast_ofNat] at hv
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h.t.le)
        (sub_nonpos.mpr hv)
  have hh := div_le_div_of_nonneg_left P.G.tpos.le hp h.i.le
  exact (sub_le_sub hh le_rfl).trans ((align hp he).trans
    (sub_le_sub ((Hi.self u).div (Lo.self _) hi).le le_rfl))

theorem boost (hi : 0 < b.i) (hb : b.base ≠ 0) :
    Hi b.boost (P.G.ψ P.Q.σ) := by
  let u := if 3 * b.i < unit then b.T else b.t
  refine ⟨le_max_left _ _, max_le (nn _) ?_⟩
  apply le_trans _ (vsub_ge (b.base + quoHi u b.i) (unit + 3 * u))
  rw [vadd, vadd, vone, vmul, Nat.cast_ofNat]
  have ha : P.G.t / P.G.i - 3 * P.G.t ≤ val (quoHi u b.i) - 3 * val u := h.affine hi
  linarith only [ha, h.base hb]

end Fits

end
end SPR.N8.Bounds445
