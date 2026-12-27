import SPR.N9.Late66.Ratio

/-!
# The cap on the last multiplier uses the same even root
-/
namespace SPR.N9.Late66
noncomputable section

open Polynomial Bands Ratio Normal Quartet Twin66
open SPR.N8.Fourth (Rate)
open SPR.N8.Tail56 (mean)
variable {L : Frame} {I : Plot L} {P : Bridge I} {K : Remainder P}

variable (T : Marked L) (K : Remainder P)

def multiplier := (T.distances I).i * L.U L.p * (K.C L.p/I.Y L.p)

theorem yp (I : Plot L) : 0 < I.Y L.p := I.corepos L.pp (L.τy.trans L.yp).ne' L.pw.ne

theorem mult_pos : 0 < multiplier T K :=
  mul_pos (mul_pos (T.distances I).ip (L.late L.vp)) (div_pos K.cp (yp I))

theorem upper_price : K.C L.p/I.Y L.p < I.b L.l/L.U L.l := by
  obtain ⟨F⟩ := K.shape
  refine (kernel_lt F).trans ?_
  have hy := I.corepos L.lp (L.τy.trans L.yl).ne' L.lw.ne
  have hr : P.R L.l < 0 := by
    obtain ⟨R⟩ := P.roots
    rw [R.eq]
    exact mul_neg_of_pos_of_neg R.kp (mul_neg_of_pos_of_neg
      (mul_pos (mul_pos (sub_pos.mpr (R.fu.trans (L.uv.trans L.vl)))
        (sub_pos.mpr (R.gu.trans (L.uv.trans L.vl)))) (sub_pos.mpr R.al))
      (sub_neg.mpr R.lb))
  rw [div_lt_div_iff₀ hy (L.late L.vl)]
  linarith only [K.first L.l,mul_neg_of_pos_of_neg
    (I.apos (I.βv.trans L.vl) (L.lw.trans I.wW)) hr]

theorem uk : L.U L.p = 1+(T.distances I).d := by
  change _ = 1+(L.v-L.u)
  rw [Frame.U,T.unit]
  linarith only [T.unit]

theorem bprice (I : Plot L) :
    let G := T.distances I
    G.i * I.b L.p = (G.a-G.R)*(1-G.q) := by
  have hz := sub_pos.mpr (L.vp.trans I.pZ)
  have hw := sub_pos.mpr (L.vp.trans I.pW)
  simp only [Gaps.R,Gaps.a,Marked.distances,Plot.b]
  rw [show L.p = 1+L.v by linarith only [T.unit]]
  field_simp
  ring

theorem capprice (I : Plot L) :
    let G := T.distances I
    G.i * (I.b L.l/L.U L.l) = (G.a-G.R*G.ℓ)*(G.ℓ-G.q)/(1+G.ℓ*G.d) := by
  have hz := sub_pos.mpr (L.vp.trans I.pZ)
  have hw := sub_pos.mpr (L.vp.trans I.pW)
  have hl := sub_pos.mpr L.vl
  have hu := sub_pos.mpr (L.uv.trans L.vl)
  simp only [Gaps.R,Gaps.a,Marked.distances,Plot.b,Frame.U]
  have hd := sub_pos.mpr L.uv
  field_simp
  ring

theorem top :
    let G := T.distances I
    multiplier T K < (G.a-G.R*G.ℓ)*(G.ℓ-G.q)*(1+G.d)/(1+G.ℓ*G.d) := by
  have h := mul_lt_mul_of_pos_left (upper_price K) (mul_pos (T.distances I).ip (L.late L.vp))
  rw [multiplier]
  refine h.trans_eq ?_
  dsimp only
  rw [mul_right_comm,capprice T I,uk T (I := I)]
  ring

end
end SPR.N9.Late66
