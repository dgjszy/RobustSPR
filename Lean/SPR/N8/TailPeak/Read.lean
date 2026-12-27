import SPR.N8.TailPeak.Probe
import SPR.N8.TailPeak.Positive

/-!
# Selecting a single monomial from the two weak inequalities
-/

namespace SPR.N8.TailPeak

open Polynomial

noncomputable section

open Five

namespace Point

variable (P : Point)

theorem select {s U : ℝ} (hu : 0 < U) (hc : U < P.curve) (hg : 5 / 2 ≤ P.G)
    (ht : P.h < s) (hl : s < P.l) :
    ∃ i, 0 < P.bend (4 - (i : Fin 5).val) ∧ 0 < P.even i P.t ∧
      U * P.S P.L P.t * P.even i s < P.S P.L s * (P.even i P.t * P.bend (4 - i.val)) := by
  have h := P.sp ht hl
  have hh := P.hpos.trans ht
  have he : (∑ i, P.even i s) ≤ P.S P.L s := by
    rw [P.evenSum]
    linarith only [P.left s hh]
  by_contra! hn
  have hi (i : Fin 5) : P.S P.L s*(P.even i P.t*P.bend (4-i.val)) ≤ U*P.S P.L P.t*P.even i s := by
    have hp : 0 ≤ P.even i s := by
      have := P.dp
      have := P.ew.coeff i
      have := sub_pos.mpr ((P.ra.trans P.ax).trans (P.xy.trans (P.yh.trans ht)))
      have := sub_pos.mpr (P.sv.trans (P.vh.trans ht))
      have := sub_pos.mpr ht
      have := sub_pos.mpr hl
      unfold Frame.even
      positivity
    rcases lt_or_ge 0 (P.bend (4-i.val)) with ha|ha
    · rcases (P.even_nn i).eq_or_lt with hb|hb
      · rw [← hb,zero_mul,mul_zero]
        exact mul_nonneg (mul_pos hu P.spos').le hp
      exact hn i ha hb
    · exact (mul_nonpos_of_nonneg_of_nonpos h.le
        (mul_nonpos_of_nonneg_of_nonpos (P.even_nn i) ha)).trans
          (mul_nonneg (mul_pos hu P.spos').le hp)
  have hf := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)
  rw [← Finset.mul_sum,← Finset.mul_sum] at hf
  linarith only [hf,mul_le_mul_of_nonneg_left he (mul_pos hu P.spos').le,
    mul_lt_mul_of_pos_left ((mul_lt_mul_of_pos_left hc P.spos').trans_le (P.bends hg)) h]

end Point

end
end SPR.N8.TailPeak
