import SPR.N9.Pane.Directed
import SPR.N8.Scale44.Model

/-!
# Recovering the physical reading from the relative distance
-/
namespace SPR.N9.Pane
noncomputable section

open SPR.N8.Dyadic SPR.N8.Scale44

theorem money (G : Geometry) : 0 < 1 - G.t :=
  sub_pos.mpr (G.tj.trans G.J1)

theorem lowT {G : Geometry} {b d : ℕ} (h : Lo b G.b) (k : Lo d G.δ) :
    Lo (quot (down b d) (unit-down (unit-b) d)) G.t := by
  have hb := h.le.trans G.b1.le
  have he : 0 < 1-(1-val b)*G.δ := by
    linarith only [G.δ1,mul_nonneg (nn b) G.δp.le]
  have hh : Hi (unit-down (unit-b) d) (1-(1-val b)*G.δ) :=
    ((Lo.one.sub (Hi.self b) hb).mul k).comp (sub_pos.mp he).le
  apply (((Lo.self b).mul k).div hh he).to
  rw [div_le_iff₀ he]
  linarith only [G.te,mul_nonneg (mul_nonneg (sub_nonneg.mpr h.le) G.δp.le) (money G).le]

theorem highT {G : Geometry} {b d : ℕ} (h : Hi b G.b) (k : Hi d G.δ) (hb : b ≤ unit) :
    Hi (cap (high b d) (unit-high (unit-b) d)) G.t := by
  have h₁ := (Hi.one.sub (Lo.self b) (val_le hb)).mul k
  have he : 0 < 1-(1-val b)*G.δ := by
    linarith only [G.δ1,mul_nonneg (nn b) G.δp.le]
  apply ((Hi.self b).mul k).cross (h₁.comp (sub_pos.mp he).le) G.tpos.le (sub_pos.mp (money G)).le
  linarith only [G.te,mul_nonneg (mul_nonneg (sub_nonneg.mpr h.le) G.δp.le) (money G).le]

theorem highDelta {G : Geometry} {b j : ℕ} (h : Lo b G.b) (k : Hi j G.J) (hj : j ≤ unit) :
    Hi (cap j (Cell.meet b j)) G.δ := by
  apply (Hi.self j).cross (lowerJoin h (Lo.self j) G.b1.le (val_le hj)) G.δp.le G.δ1.le
  have hu := (mul_le_mul_of_nonneg_right (G.tj.le.trans k.le) G.mp.le)
  rw [← G.m_eq,G.te] at hu
  linarith only [hu,mul_nonneg (mul_nonneg (sub_nonneg.mpr h.le)
    (sub_nonneg.mpr (val_le hj))) G.δp.le]

end
end SPR.N9.Pane
