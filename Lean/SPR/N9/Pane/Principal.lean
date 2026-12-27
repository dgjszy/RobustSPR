import SPR.N9.Pane.Debit
import SPR.N9.Pane.Budget

/-!
# Recovering the first charge with the updated value of k
-/
namespace SPR.N9.Pane
noncomputable section

open SPR.N8.Dyadic SPR.N8.Scale44 Pole44
namespace Fits
variable {G : Geometry} {σ : ℝ} {r : Cell} (h : Fits G σ r)
include h

theorem db : Lo r.db G.D := by
  have hh := h.b.times 2
  norm_num only [Nat.cast_ofNat] at hh
  have hv := hiPart (hiPart Hi.one hh) h.lowL
  have hu : max 0 (max 0 (1-2*G.b)-G.l₀) = max 0 (1-2*G.b-G.l₀) := by
    rcases le_total 0 (1-2*G.b) with hr | hr
    · rw [max_eq_right hr]
    rw [max_eq_left hr,max_eq_left (by linarith only [G.lp'] : 0-G.l₀ ≤ 0),
      max_eq_left (by linarith only [hr,G.lp'] : 1-2*G.b-G.l₀ ≤ 0)]
  rw [hu] at hv
  have hd := G.bp.trans (d_bound G)
  unfold Geometry.D at hd ⊢
  have hp := (Lo.one.add h.lowL).square.sub hv.square
    (by linarith only [hd])
  have ha := (hp.drop (Nat.mul_div_le _ 4)).le
  rw [vmul] at ha
  norm_num only [Nat.cast_ofNat] at ha
  unfold Lo Cell.db
  linarith only [ha]

theorem factor : Lo (unit + down (unit-r.M) (quot unit r.k-unit)) (correction G) := by
  have hh := (Lo.one.div h.k G.kp).sub Hi.one ((one_le_div G.kp).mpr G.kl.le)
  apply (Lo.one.add ((h.M.comp (m₁ G)).mul hh)).to
  unfold correction
  rw [div_eq_mul_inv,div_eq_mul_inv]
  exact le_of_eq (by ring)

theorem cost : Lo r.cost (principal G) :=
  (h.lowL.square.mul h.db).mul h.factor.square

theorem expense : Lo (down r.gain r.cost) (G.amp*principal G) := h.gain.mul h.cost

theorem affordable : down r.gain r.cost < r.allPay :=
  h.expense.lt h.allPay (first_charge h.toTests)

theorem margin : down (unit-r.I) r.top < high r.I r.pay :=
  ((h.I.comp G.i1.le).mul h.top).lt (h.I.mul h.pay) (small_charge h.toTests)

end Fits
end
end SPR.N9.Pane
