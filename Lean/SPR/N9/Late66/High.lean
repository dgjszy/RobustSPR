import SPR.N9.Late66.Omega
import SPR.N9.Late66.Loss

/-!
# The true pole prices when the harmonic cap is large
-/
namespace SPR.N9.Late66
noncomputable section

open Polynomial Bands Ratio Normal Quartet Twin66
open SPR.N8.Fourth (Rate)
open SPR.N8.Tail56 (mean)
variable {L : Frame} {I : Plot L} {P : Bridge I} {K : Remainder P}

open Twin66.Gaps

theorem clean_above (I : Plot L) : I.slope L.p < clean I := by
  have hg := div_pos I.gp (mul_pos L.pp (add_pos L.pp I.gp))
  unfold clean Plot.slope Plot.debt
  linarith only [hg,one_div_pos.mpr (sub_pos.mpr L.pw),
    show 2/(I.W-L.p) = 2*(1/(I.W-L.p)) by ring]

theorem large_price (T : Marked L) (I : Plot L)
    (hl : 8 < 9*(T.distances I).ℓ) :
    5 < I.slope L.p ∧ 7 < clean I := by
  let G := T.distances I
  obtain ⟨S⟩ := T.source I
  have hw : 2*G.w < 1 := two_w S
  have hl' : 8 < r G.ℓ := (lt_div_iff₀ (sub_pos.mpr G.l1)).mpr (by linarith only [hl])
  have hw' : r G.w < 1 :=
    (div_lt_one (by linarith only [hw])).mpr (by linarith only [hw])
  have hi := r_pos G.ip (G.iq.trans G.q1)
  have he := clean_at T I
  have hc : 7 < clean I := by
    rw [he]
    change 7 < r G.ℓ-r G.w+2*r G.i
    linarith only [hl',hw',hi]
  refine ⟨?_,hc⟩
  have hh : I.g/(L.p*(L.p+I.g)) < 1 := by
    have hp : 1 < L.p := by linarith only [T.unit,L.vpos]
    rw [div_lt_one (mul_pos L.pp (add_pos L.pp I.gp))]
    exact (lt_add_of_pos_left I.g L.pp).trans (lt_mul_of_one_lt_left (add_pos L.pp I.gp) hp)
  have hs : 1/(L.w-L.p) < 1 := (pole T L.pw).trans_lt hw'
  unfold clean at hc
  unfold Plot.slope Plot.debt
  linarith only [hc,hh,hs,show 2/(I.W-L.p) = 2*(1/(I.W-L.p)) by ring]

theorem height_small (T : Marked L) (I : Plot L) :
    7*(T.distances I).H < 5 := by
  by_contra! ht
  let G := T.distances I
  obtain ⟨S⟩ := T.source I
  obtain ⟨_,hl,hh⟩ := Large66.short S (T.early I) ht
  obtain ⟨ha,hc⟩ := large_price T I hl
  have hr : r G.H < 5 := (div_lt_iff₀ (sub_pos.mpr G.h1)).mpr (by linarith only [hh])
  have hp : 0 < front I := lt_trans
    (mul_pos (by linarith only [small S.toCoeffs,G.y1] : 0 < 2-G.e) (time_pos G))
    (growth T I)
  have hf : cap L < 7 := by
    have h : cap L ≤ 2+r G.H-time G := cap_at T I
    linarith only [h,time_pos G,hr]
  have hm : 7 < base I := by
    rw [base_at T]
    have h : r G.q < r G.ω := r_lt (q_omega S ht) G.op
    change 7 < I.slope L.p+front I+2*(1+r G.ω-r G.q)
    linarith only [ha,hp,h]
  obtain ⟨P⟩ := I.bridge
  obtain ⟨K⟩ := P.remainder
  obtain ⟨F⟩ := K.shape
  have hb : 7 < back F := by
    linarith only [hp,hc,back_low F,div_nonneg (Laurent.range L.odd L.pp).1 L.pp.le]
  linarith only [pin F,hf,hm,mul_lt_mul_of_pos_left (hf.trans hb) K.amount_pos]

end
end SPR.N9.Late66
