import SPR.N9.PeakChart.Margins

/-!
# The strict comparison on the opposite side of the peak

Sending the actual peak to infinity makes the price there equal
to the ratio of the leading coefficients. The earlier comparison
therefore becomes a strict product inequality with unit coefficient.
-/

noncomputable section
namespace SPR.N9.PeakChart
open Pencil Pencil.Middle Split Chord9.Free FifthGain

variable {M : Face} (q : Secant.Peak M)

abbrev Y (M : Face) := M.t 5

theorem yt : Y M < T q :=
  M.strict (show (5 : Fin 10) < q.j by have := q.hj; omega)

theorem reading (M : Face) :
    inverseMax M * (Y M * (Y M - c M) * (Y M - l M) * (Y M - η M) * (Y M - I M)) <
      (Y M - r M) * (Y M - s M) * (Y M - h M) * (Y M - R M) * (Y M - P M) := by
  let n := Descent.fifthRow M
  have hp := mul_pos (mul_pos (mul_pos (n.Bw 2 (by decide) (by decide))
    (n.Bw 4 (by decide) (by decide))) (n.Bpos ((H M).ar.trans
      ((H M).rs.trans ((H M).si.trans n.hi))))) (n.Bpos n.hi)
  have hh := (lt_div_iff₀ hp).mp (Descent.drop M)
  have hy : 0 < Y M := n.tp
  change inverseMax M * ((1 - c M / Y M) * (1 - l M / Y M) *
    (1 - η M / Y M) * (1 - I M / Y M)) <
    (1 - r M / Y M) * (1 - s M / Y M) * (1 - h M / Y M) *
      (1 - R M / Y M) * (1 - P M / Y M) at hh
  field_simp at hh
  simpa only [mul_assoc,mul_left_comm,mul_comm] using hh

local notation "J" => image q

theorem comparison :
    J (Y M) * (J (Y M) - J (c M)) * (J (Y M) - J (l M)) *
      (J (Y M) - J (η M)) * (J (Y M) - J (I M)) <
      (J (Y M) - J (r M)) * (J (Y M) - J (s M)) * (J (Y M) - J (h M)) *
        (J (Y M) - J (R M)) * (J (Y M) - J (P M)) := by
  have th := ht q
  have tl := (lh M).trans th
  have ti := it q
  have tz := zt q
  have ts := (sz M).trans tz
  have tP := (Pz M).trans tz
  have tc := (cP M).trans tP
  have tr := (rc M).trans tc
  have tR := (R_z M).trans tz
  have te := (eP M).trans tP
  have to' := (ηe M).trans te
  have dh := pos q th
  have dl := pos q tl
  have di := pos q ti
  have dc := pos q tc
  have dr := pos q tr
  have dR := pos q tR
  have dP := pos q tP
  have ds := pos q ts
  have do' := pos q to'
  have ty := yt q
  have dy := pos q ty
  have hh := reading M
  rw [peak q] at hh
  rw [gap q ty tc,gap q ty tl,gap q ty to',gap q ty ti,gap q ty tr,
    gap q ty ts,gap q ty th,gap q ty tR,gap q ty tP,image]
  field_simp at hh ⊢
  simpa only [mul_assoc,mul_left_comm,mul_comm] using hh

end SPR.N9.PeakChart
end
