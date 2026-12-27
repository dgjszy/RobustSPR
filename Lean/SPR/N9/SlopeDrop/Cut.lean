import SPR.N9.SlopeDrop.Physical

/-!
# Improved upper bound for the fifth position from both measured rates
-/
namespace SPR.N9.Twelve.Frame
noncomputable section
open RentDrop SlopeDrop
variable (D : Frame)

def measuredRatio :=
  max D.dropRatio (max (2 * (D.dropRatio - 1) / D.axisRate D.a)
    (D.dropRatio * D.axisRate D.b / (2 * (D.dropRatio - 1))))

def fifthMax := cut D.a D.b D.measuredRatio

def earlyLoad := load D.τ D.a D.b D.entryA D.entry D.fifthMax

structure EarlyRates : Prop where
  first : 0 < D.axisRate D.a
  last : 0 < D.axisRate D.b
  det : 4 * (D.dropRatio - 1)^2 < D.dropRatio * D.axisRate D.a * D.axisRate D.b
  root : D.ρ + D.π < D.τ + D.fifthMax
  bill : D.earlyLoad < D.strength

namespace Live
variable {D} (h : D.Live)
include h

theorem observe_cap {v : ℝ} (hc : D.Charged v) (hd : v < D.d) : v < D.fifthMax := by
  have hv := D.bc.trans (D.cπ.trans (D.πi.trans hc.earlier))
  have hp := h.measured hv hd
  have hu : D.dropRatio < ratio D.a D.b v := by
    have he := h.cap_at hc
    unfold cutoff cut at he
    rw [← sub_lt_iff_lt_add',lt_div_iff₀ (sub_pos.mpr h.rising)] at he
    rw [ratio,lt_div_iff₀ (sub_pos.mpr hv)]
    linarith only [he]
  apply under hv (h.rising.trans_le (le_max_left _ _))
  refine max_lt hu (max_lt ((div_lt_iff₀ hp.first).mpr hp.left) ?_)
  rw [div_lt_iff₀ (mul_pos zero_lt_two (sub_pos.mpr h.rising))]
  linarith only [hp.right]

theorem early_rates {v : ℝ} (hc : D.Charged v) (hd : v < D.d) (hg : 0 < D.pairGap) :
    D.EarlyRates := by
  have ht := h.observe_cap hc hd
  have hp := h.measured (D.bc.trans (D.cπ.trans (D.πi.trans hc.earlier))) hd
  have he : D.ρ + D.π < D.τ + v := by
    unfold pairGap at hg
    linarith only [hg,hc.earlier,D.ατ]
  have ha : 2 * D.a < v + D.τ := by linarith only [he,D.aρ,D.ab',D.bc,D.cπ]
  refine ⟨hp.first,hp.last,hp.strict,he.trans (add_lt_add_right ht _),?_⟩
  have hu := h.actual_prices
  apply (reduced D.τa D.ab' ha ht hu.1 hu.2).trans
  have hv := D.τi.trans hc.earlier
  rw [← rewrite_load D.ab' hv, div_lt_iff₀ (sub_pos.mpr hv)]
  exact (hc.ceiling.trans (D.initial_bound hg)).trans
    (mul_lt_mul_of_pos_left (sub_lt_sub_right hc.earlier D.τ) D.strength_pos)
end Live
end
end SPR.N9.Twelve.Frame

namespace SPR.N9
noncomputable section
open SPR.N8

theorem Pole44.Chart.early_rates (C : Pole44.Chart) (hs : C.row = 6)
    {L : Twin.Pair} (hv : (C.capture hs L).Live) :
    C.v < (C.capture hs L).fifthMax ∧ (C.capture hs L).EarlyRates :=
  ⟨hv.observe_cap (C.actual_drop hs hv) C.vd,
    hv.early_rates (C.actual_drop hs hv) C.vd (C.single_matches hs L).split.1⟩

theorem FreePin.Layout.early_rates (M : FreePin.Layout) {L : Twin.Pair}
    (hv : (M.moved L).Live) :
    M.v - M.ω < (M.moved L).fifthMax ∧ (M.moved L).EarlyRates :=
  ⟨hv.observe_cap (M.actual_drop hv) (sub_lt_sub_right M.vd _),
    hv.early_rates (M.actual_drop hv) (sub_lt_sub_right M.vd _) (M.free_matches L).split.1⟩

end
end SPR.N9
