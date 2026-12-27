import SPR.N8.Corridor566.Distances
import SPR.N8.Corridor566.Widths

/-!
# The true odd width at the switch and at two later roots
-/

namespace SPR.N8.Corridor566

noncomputable section

namespace Scene.Valid

variable {D : Scene} (V : D.Valid)

include V

omit V in
theorem at_one (D : Scene) : 0 < D.H 1 :=
  mul_pos D.Gp (mul_pos (mul_pos (sub_pos.mpr D.wξ) (sub_pos.mpr D.wA))
    (sub_pos.mpr (D.wx.trans D.xB)))

theorem increase {t : ℝ} (ht : 1 < t) (h : D.H t ≤ 0) :
    (1-D.η)*(D.k-1)*(D.n-1) < (t-D.η)*(D.k-t)*(D.n-t) := by
  have hh := V.odd.mono zero_le_one ht.le
  unfold gap at hh
  have hk : D.h₀ t < D.h₀ 1 := by linarith only [hh, h, at_one D]
  apply lt_of_mul_lt_mul_left _ D.gp.le
  unfold h₀ at hk
  linarith only [hk]

theorem spread :
    D.A + (1-D.η) < D.n ∧
    (1-D.η)*(D.n-1) < (D.k-D.A)*(D.n-D.A-(1-D.η)) := by
  have he : D.H D.A = 0 := by simp [H]
  have hh := V.increase D.wA he.le
  have hc : (1-D.η)*(D.n-1) < (D.k-D.A)*(D.n-D.A-(1-D.η)) := by
    apply lt_of_mul_lt_mul_left _ (sub_pos.mpr D.wA).le
    linarith only [hh]
  have ha := D.Av.trans (D.vx.trans D.xk)
  have hs := pos_of_mul_pos_right
    ((mul_pos (sub_pos.mpr D.ηw) (sub_pos.mpr D.wn)).trans hc) (sub_pos.mpr ha).le
  exact ⟨by linarith only [hs], hc⟩

theorem tail :
    (1-D.η)*(D.x-1)^2 < D.δ*(D.δ-D.x)^2 := by
  have ha := D.Av.trans (D.vx.trans D.xδ)
  have hi := D.ξπ.trans (D.πi.trans (D.iA.trans ha))
  have hn : D.H D.δ < 0 := mul_neg_of_pos_of_neg D.Gp
    (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (sub_neg.mpr hi) (sub_neg.mpr ha))
      (sub_neg.mpr D.Bδ))
  have hh := V.increase (D.wx.trans D.xδ) hn.le
  rw [show (D.δ-D.η)*(D.k-D.δ)*(D.n-D.δ) =
    (D.δ-D.η)*(D.δ-D.k)*(D.δ-D.n) by ring] at hh
  have hw := D.ηw
  have hx := D.wx
  have he := D.ep
  have hk := D.xk
  have hl := D.xn
  have hd := D.nδ
  have hp := D.kn
  have hδ := D.xp.trans D.xδ
  have hd' := D.kn.trans D.nδ
  have hh' := D.ηw.trans (D.wx.trans D.xδ)
  rw [sq, sq, ← mul_assoc, ← mul_assoc]
  exact lt_trans (by gcongr) (hh.trans (by gcongr; exact sub_lt_self _ he))

end Scene.Valid

end
end SPR.N8.Corridor566
