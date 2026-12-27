import SPR.N8.Vertical.First
import SPR.N8.Vertical.Separation

/-!
# The early reading in terms of the two monic quadratics
-/

namespace SPR.N8.Vertical

open Polynomial

noncomputable section

open Twin

namespace Sheets

variable {S Q : ℝ[X]} (P : Sheets S Q)

open Middle Chord

theorem at_left {t : ℝ} (hp : 0 < t) (hr : P.r < t) (hc : t < P.c)
    (hz : line P.toLayout t = 0) : 0 < Q.eval t := by
  have he := P.gap t
  rw [P.first,hz,zero_pow (by decide : 2 ≠ 0),mul_zero] at he
  have h₁ : four P.toLayout t < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (sub_neg.mpr hr) (sub_pos.mpr hc))
      (sub_pos.mpr (hc.trans P.cd))) (sub_pos.mpr (hc.trans (P.cd.trans P.dj)))
  linarith only [he,mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg P.pp h₁) (P.ew.pos t hp)]

theorem qa : 0 < Q.eval P.a :=
  P.at_left P.ap (P.ri.trans P.ia) P.ac (by simp [line])

theorem qb : 0 < Q.eval P.b :=
  P.at_left P.bp (P.ri.trans (P.ia.trans P.ab)) P.bc (by simp [line])

theorem both {t : ℝ} (hp : 0 < t) (h : 0 < Q.eval t) :
    0 < P.L.val t ∧ 0 < P.M.val t := by
  rw [P.second] at h
  have hh := pos_of_mul_pos_left (pos_of_mul_pos_left h (sq_nonneg _)) (sq_nonneg _)
  exact ⟨pos_of_mul_pos_right (pos_of_mul_pos_left hh (P.M.nn hp.le)) P.pos.le,
    pos_of_mul_pos_right hh (mul_nonneg P.pos.le (P.L.nn hp.le))⟩

theorem charge (h : Early P.toLayout Q) :
    (P.b / P.a) ^ 2 ≤ (P.L.val P.b / P.L.val P.a) * (P.M.val P.b / P.M.val P.a)*
      ((P.u - P.b) / (P.u - P.a)) := by
  let f := Chord.dist P.a P.b
  have hv := P.bu.trans P.uv
  have h₁ := (dist_small P.ab P.bu).1
  have h₂ := (dist_small P.ab hv).1
  have he : ratio P.a P.b Q = P.L.val P.b/P.L.val P.a*(P.M.val P.b/P.M.val P.a)*
      f P.v^2*f P.u^2 := by
    rw [ratio,abs_of_pos P.qa,abs_of_pos P.qb,P.second,P.second]
    unfold f Chord.dist
    rw [abs_sub_comm P.a,abs_sub_comm P.b,abs_of_pos (sub_pos.mpr hv),
      abs_of_pos (sub_pos.mpr (P.ab.trans hv)),abs_sub_comm P.a,abs_sub_comm P.b,
      abs_of_pos (sub_pos.mpr P.bu),abs_of_pos (sub_pos.mpr (P.ab.trans P.bu))]
    simp only [mul_div_mul_comm,div_self P.pos.ne',one_mul,div_pow]
  have hf : (P.u-P.b)/(P.u-P.a) = f P.u := by
    unfold f Chord.dist
    rw [abs_sub_comm P.a,abs_sub_comm P.b,abs_of_pos (sub_pos.mpr P.bu),
      abs_of_pos (sub_pos.mpr (P.ab.trans P.bu))]
  rw [hf]
  unfold Early at h
  dsimp only at h
  rw [he] at h
  apply le_of_mul_le_mul_right _ (mul_pos h₁ (sq_pos_of_pos h₂))
  refine h.trans_eq ?_
  unfold f
  ring

end Sheets

end
end SPR.N8.Vertical
