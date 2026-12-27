import SPR.N9.RootFee.Forced

/-!
# Two affine estimates for the same low charge

The even width pays for the whole half-gap, including on the side
where the sum deficit is small. The second estimate also uses the
quadratic odd width restriction.
-/

noncomputable section
namespace SPR.N9.EarlyCharge
open Pencil Split Chord9.Free FifthGain
open Pencil.Middle (inverseMax inv_pos)

variable (M : Face)

theorem amount :
    z M - P M + 2 * (e M - η M) < 2 * (K M - P M - R M) := by
  rcases le_total (R M) (z M - P M - R M) with hd | hd
  · linarith only [hd,RootFee.distance M]
  have ht : P M < K M - P M - R M := by
    apply lt_of_mul_lt_mul_left _ (RootFee.gap M).le
    linarith only [RootFee.even M,mul_le_mul_of_nonneg_left hd (P_pos M).le]
  linarith only [hd,ht,Rη M,eP M]

theorem reserve :
    RiseData.chi M * (z M - P M + 2 * (e M - η M)) < 2 * (I M - z M) := by
  have hc : 0 < RiseData.chi M := (H M).scale.flip.χp
  linarith only [RootFee.chi M,mul_lt_mul_of_pos_left (amount M) hc]

theorem quarter {x q d u : ℝ} (hx : 0 < x) (hq : 0 < q)
    (hu : 0 < u) (ht : u ≤ 1) (hi : u * q ≤ 2 * x)
    (hr : u * (d * (x + q)) < x * (x - d)) :
    4 * (1 + u) * d + u * q < 4 * x := by
  have ha : 0 < (1 + u) * x + u * q := by positivity
  have hb : (1 + u) * x + u * q ≤ 4 * x := by
    linarith only [hi,mul_le_mul_of_nonneg_right ht hx.le]
  apply lt_of_mul_lt_mul_right _ ha.le
  linarith only [mul_lt_mul_of_pos_left hr (add_pos zero_lt_one hu),
    mul_le_mul_of_nonneg_left hb (mul_pos hu hq).le]

def base := I M * RiseData.surcharge M

theorem expansion :
    base M = I M + (1 - RiseData.chi M) * (z M - P M + 2 * (e M - η M)) / 2 := by
  have hz := RiseData.zp M
  have hi := RiseData.ip M
  rw [base,RiseData.surcharge,RiseData.delta]
  field_simp

theorem half :
    z M + (e M - η M) + (z M - P M) / 2 < base M := by
  rw [expansion]
  linarith only [reserve M]

theorem double :
    z M + 2 * (e M - η M) + (z M - P M) / 4 < base M := by
  have hc : 0 < RiseData.chi M := (H M).scale.flip.χp
  have ht : RiseData.chi M < 1 := (H M).scale.flip.χu
  have hq := sub_pos.mpr (Pz M)
  have hi : RiseData.chi M * (z M - P M) ≤ 2 * (I M - z M) := by
    linarith only [reserve M,mul_pos hc (sub_pos.mpr (ηe M))]
  have hr := RiseData.shrink M
  rw [show I M - P M = I M - z M + (z M - P M) by ring] at hr
  have hv := quarter (sub_pos.mpr (zI M)) hq hc ht.le hi hr
  rw [expansion]
  linarith only [hv,mul_pos (sub_pos.mpr ht) hq]

end SPR.N9.EarlyCharge
end
