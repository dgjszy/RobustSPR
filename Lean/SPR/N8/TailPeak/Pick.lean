import SPR.N8.TailPeak.Read
import SPR.N8.TailPeak.Replace

/-!
# A pointwise comparison with no remaining width weights
-/

namespace SPR.N8.TailPeak

open Polynomial

noncomputable section

open Five

namespace Point

variable (P : Point)

theorem chooseIndex {Z U : ℝ} (hz : P.p₀ < Z) (hu : 0 < U)
    (hc : U < P.curve) (hg : 5 / 2 ≤ P.G) :
    ∃ i : Fin 5, 0 < P.bend (4 - i.val) ∧
      U * (Z - P.R) * (Z - P.H) * (Z - P.p₀) * (Z + P.ℓ) * zed Z ^ i.val <
      (Z - P.B) ^ 2 * (Z - P.A) ^ 2 * zed Z ^ 2 * (P.L.val (P.earlier Z) / P.L.val P.t) *
        P.bend (4 - i.val) := by
  obtain ⟨hs,ht⟩ := P.range' hz
  obtain ⟨i,hi,he,hh⟩ := P.select hu hc hg hs (ht.trans P.tl)
  rw [P.mainShift Z hz,P.evenShift Z hz] at hh
  have hf := zero_lt_one.trans (P.p₀p.trans hz)
  have hl := P.lp
  have ha : P.J < Z := P.JR.trans (P.RC.trans (P.CH.trans (P.HI.trans
    (P.IB.trans (P.BA.trans (P.Ap₀.trans hz))))))
  refine ⟨i,hi,?_⟩
  have hb := (P.Jp.trans ha)
  have hk := sub_pos.mpr ha
  have hj : ((Z-P.J)/Z)^2 ≤ zed Z^2 := by
    unfold zed
    gcongr
    exact P.Jp.le
  have hl' := P.L.nn (P.hpos.trans hs).le
  have hn := mul_le_mul_of_nonneg_right hj
    (mul_nonneg (mul_nonneg (sq_nonneg (Z-P.B)) (sq_nonneg (Z-P.A)))
      (mul_nonneg (div_nonneg hl' hl.le) hi.le))
  apply lt_of_lt_of_le (b := (Z-P.B)^2*(Z-P.A)^2*((Z-P.J)/Z)^2*
      (P.L.val (P.earlier Z)/P.L.val P.t)*P.bend (4-i.val)) _ (by linarith only [hn])
  apply lt_of_mul_lt_mul_left _ (mul_pos he P.spos').le
  field_simp at hh ⊢
  linarith only [hh]

end Point

end
end SPR.N8.TailPeak
