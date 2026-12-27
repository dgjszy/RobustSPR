import SPR.N9.Delayed.Spectrum

/-!
# The late distance bound using the earlier pair in band two
-/
namespace SPR.N9.Delayed
noncomputable section

open Polynomial Bands Ratio Shift
open SPR.N9.Terminal

namespace Chart
variable (C : Chart)

open SecPair PairWidth

theorem pFirstLast : C.first < C.q :=
  C.firstN.trans (C.Nδ.trans C.δq)

theorem exact_L : Exact C.full (C.total+C.Z C.first+C.Z C.last) := by
  have h : Exact (const C.leadL) 0 := by simp [Exact]
  rw [C.by_roots]
  simpa only [zero_add] using h.mul ((C.exact_prior.mul (C.shift_rate C.first C.pFirstLast)).mul
    (C.shift_rate C.last C.lastQ))

theorem Zlt {x y : ℝ} (h : x < y) (hy : y < C.q) : C.Z x < C.Z y :=
  (inv_lt_inv₀ (sub_pos.mpr (h.trans hy)) (sub_pos.mpr hy)).mpr (sub_lt_sub_left h _)

theorem lower_price (i : Fin 14) : C.Z (C.lowEnd i.castSucc.castSucc) ≤ C.Z (C.earlyRoots i) :=
  (C.Zlt (C.lower i.castSucc.castSucc) ((C.early i).trans C.pq)).le

theorem yq : C.y < C.q := C.yj.trans (C.jp.trans C.pq)
theorem γq : C.γ < C.q := C.γn.trans (C.ny.trans C.yq)
theorem xq : C.x < C.q := C.xk.trans (C.kY.trans (C.Yγ.trans C.γq))
theorem Kq : C.K < C.q := C.Kv.trans (C.vd.trans (C.dx.trans C.xq))
theorem bq : C.b < C.q := C.bc.trans (C.cw.trans (C.wξ.trans (C.ξπ.trans (C.πi.trans (C.iK.trans C.Kq)))))
theorem ρq : C.ρ < C.q := C.ρη.trans (C.ηξ.trans (C.ξπ.trans (C.πi.trans (C.iK.trans C.Kq))))
theorem rq : C.r < C.q := C.ra.trans (C.aρ.trans C.ρq)
theorem posq : 0 < C.q := C.zp.trans C.pq

def floor :=
  C.Z 0+(C.Z C.α+(C.Z C.z+(C.Z C.a+(C.Z C.η+(C.Z C.b+(C.Z C.w+(C.Z C.π+
  (C.Z C.K+(C.Z C.v+(C.Z C.x+(C.Z C.Y+(C.Z C.n+(C.Z C.y)))))))))))))

theorem floor_le : C.floor ≤ C.total := by
  exact add_le_add (C.lower_price 0) (
    add_le_add (C.lower_price 1) (
    add_le_add (C.lower_price 2) (
    add_le_add (C.lower_price 3) (
    add_le_add (C.lower_price 4) (
    add_le_add (C.lower_price 5) (
    add_le_add (C.lower_price 6) (
    add_le_add (C.lower_price 7) (
    add_le_add (C.lower_price 8) (
    add_le_add (C.lower_price 9) (
    add_le_add (C.lower_price 10) (
    add_le_add (C.lower_price 11) (
    add_le_add (C.lower_price 12) (
    (C.lower_price 13))))))))))))))

end Chart

namespace Chart
variable (C : Chart)

open SecPair PairWidth

def Fbill := C.Z C.ρ+C.Z C.π+C.Z C.γ+C.Z C.δ
def Hbill := C.Z 0+C.Z C.ξ+C.Z C.K+C.Z C.N
def Xbill := C.Z C.r+C.Z C.s+C.Z C.h+0
def Vbill := C.Z C.c+C.Z C.d+C.Z C.j

theorem Fcost : Cost C.topF C.Fbill := by
  rw [topF,C.jetF]
  exact ((((C.one_rate _ C.ρq).mul
    (C.one_rate _ (C.πi.trans (C.iK.trans C.Kq)))).mul (C.one_rate _ C.γq)).mul
      (C.one_rate _ C.δq)).scale (C.lead_pos _ _)

theorem Hcost : Cost C.topH C.Hbill := by
  rw [topH,C.jetH]
  have hx : Cost C.B.X (C.Z 0) := by
    simpa only [S,Span.shift,const_zero,sub_zero] using C.one_rate 0 C.posq
  exact (((hx.mul (C.one_rate _ (C.ξπ.trans (C.πi.trans (C.iK.trans C.Kq))))).mul
    (C.one_rate _ C.Kq)).mul (C.one_rate _ (C.Nδ.trans C.δq))).scale (C.lead_pos _ _)

theorem Xcost : Cost (-C.evenW) C.Xbill := by
  rw [evenW,C.jetX,← mul_neg,← mul_neg]
  have hx : Cost (-C.S C.l) 0 := by
    exact ⟨(C.B.finalFactor C.ql).pos true,by rw [mul_zero]; exact (C.B.finalFactor C.ql).slope _⟩
  exact ((((C.one_rate _ C.rq).mul
    (C.one_rate _ (C.sK.trans C.Kq))).mul
    (C.one_rate _ (C.hn.trans (C.ny.trans C.yq)))).mul hx).scale C.hp

theorem Vcost : Cost C.oddW C.Vbill := by
  rw [oddW,C.jetV]
  exact (((C.one_rate _ (C.cπ.trans (C.πi.trans (C.iK.trans C.Kq)))).mul
    (C.one_rate _ (C.dx.trans C.xq))).mul (C.one_rate _ (C.jp.trans C.pq))).scale C.lop

theorem width_cost (e : Bool) : Cost (jet C.B (C.width e)) (4*C.Z 0) := by
  have ht := C.coeffs e
  have he := Cost.width (B := C.B) ht.coeff ht.degree C.posq (ht.pos _ C.posq)
  unfold Z
  rw [sub_zero]
  norm_num at he
  exact he

end Chart

namespace Chart
variable (C : Chart)

open SecPair PairWidth

def totalCost := C.total+C.Z C.p+C.Z C.N+C.Z C.δ-C.Z C.γ-C.Z C.Y

theorem both :
    C.Fbill+C.Hbill+(C.Xbill+4*C.Z 0) ≤ C.totalCost ∧
    C.Fbill+C.Hbill+(C.Vbill+4*C.Z 0) ≤ C.totalCost := by
  have h₀ := C.Zlt C.origin (C.ωα.trans (C.αz.trans (C.zr.trans C.rq)))
  have h₁ := C.Zlt C.ωα (C.αz.trans (C.zr.trans C.rq))
  have h₂ := C.Zlt C.αz (C.zr.trans C.rq)
  have h₃ := C.Zlt (C.zr.trans C.ra) (C.aρ.trans C.ρq)
  have h₄ := C.Zlt C.ρη (C.ηξ.trans (C.ξπ.trans (C.πi.trans (C.iK.trans C.Kq))))
  have h₅ := C.Zlt (C.ξs.trans (C.sK.trans C.Kv)) (C.vd.trans (C.dx.trans C.xq))
  have h₆ := C.Zlt (C.sK.trans (C.Kv.trans (C.vd.trans C.dx))) C.xq
  have h₇ := C.Zlt C.ηb C.bq
  have h₈ := C.Zlt (C.bc.trans C.cw) (C.wξ.trans (C.ξπ.trans (C.πi.trans (C.iK.trans C.Kq))))
  have h₉ := C.Zlt C.γn (C.ny.trans C.yq)
  have h₁₀ := C.Zlt C.ny C.yq
  have h₁₁ := C.Zlt (C.yj.trans C.jp) C.pq
  have h₁₂ := C.Zlt C.aρ C.ρq
  have he := C.floor_le
  unfold floor at he
  unfold Fbill Hbill Xbill Vbill totalCost
  constructor
  · linarith only [he,h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,
      C.Zlt C.ra (C.aρ.trans C.ρq),C.Zlt C.hn (C.ny.trans C.yq)]
  · linarith only [he,h₀,h₁,h₂,h₃,h₄,h₅,h₇,h₉,h₁₀,h₁₂,
      C.Zlt C.cw (C.wξ.trans (C.ξπ.trans (C.πi.trans (C.iK.trans C.Kq)))),
      C.Zlt C.dx C.xq,C.Zlt C.jp C.pq]

theorem strict : C.Z C.p+C.Z C.δ < C.Z C.first+C.Z C.last :=
  add_lt_add (C.Zlt C.pFirst C.pFirstLast) (C.Zlt C.δLast C.lastQ)

theorem price : C.Z C.Y + C.Z C.γ < C.Z C.N := by
  have hb := C.Fcost.mul C.Hcost
  have h₁ := (hb.mul (C.Xcost.mul (C.width_cost true))).raise C.both.1
  have h₂ := (hb.mul (C.Vcost.mul (C.width_cost false))).raise C.both.2
  have h : Cost C.full C.totalCost := by
    rw [C.phase,mul_add]
    exact h₁.add h₂
  have he := h.compare C.exact_L
  unfold totalCost at he
  linarith only [he,C.strict]

end Chart

namespace Chart
variable (C : Chart)

open SecPair PairWidth

open PairJet
theorem cap : 2*(C.q-C.N) < C.γ-C.Y+2*(C.N-C.γ) := by
  have h := C.price
  unfold Z at h
  have hp := sub_pos.mpr C.γq
  have hy := sub_pos.mpr (C.Yγ.trans C.γq)
  have hn := sub_pos.mpr (C.Nδ.trans C.δq)
  field_simp at h
  have hh : 4*(C.q-C.N) < (C.q-C.Y)+(C.q-C.γ) := by
    apply lt_of_mul_lt_mul_right _ (add_pos hy hp).le
    linarith only [h,sq_nonneg ((C.q-C.Y)-(C.q-C.γ))]
  linarith only [hh]

theorem γp : C.γ < C.p := C.γn.trans (C.ny.trans (C.yj.trans C.jp))
theorem Ki : C.K < C.Y := C.Kv.trans (C.vd.trans (C.dx.trans (C.xk.trans C.kY)))
theorem αi : C.α < C.i :=
  sub_lt_sub_right (C.ok.upper true false (by decide : (0 : Fin 4) < 1)) _

def stage : Stage where
  toSpan := C.B
  α := C.α
  i := C.i
  Y := C.Y
  γ := C.γ
  N := C.N
  δ := C.δ
  αi := C.αi
  iY := C.iK.trans C.Ki
  Yγ := C.Yγ
  γp := C.γp
  pN := C.pN
  Nδ := C.Nδ
  δq := C.δq
  cap := C.cap

end Chart

end
end SPR.N9.Delayed
