import SPR.N8.TailPeak.Conditions
import SPR.N8.TailPeak.Coarse

/-!
# Only the constant term is needed for the weaker tail bound
-/

namespace SPR.N8.TailPeak

open Polynomial

noncomputable section

open Five

namespace Point

variable (P : Point)

open Test Test.Mode

theorem slowSlope (h : P.L.p ≤ P.y ^ 2) : 1 / 2 ≤ P.α := by
  have hp := P.lp
  unfold α
  rw [le_div_iff₀ hp,Twin.Pair.val,Twin.quad]
  nlinarith only [h,pow_lt_pow_left₀ P.yt P.ypos.le (by decide : (2:ℕ) ≠ 0)]

theorem slowReading (h : P.L.p ≤ P.y ^ 2) :
    let z := probe P.A P.e
    P.L.val (P.earlier z) / P.L.val P.t ≤ rate slow P.A z / z ^ 2 := by
  let z := probe P.A P.e
  obtain ⟨hs,ht⟩ := P.range' P.hz
  have ha : P.y^2 < P.earlier z*P.t := by
    rw [pow_two]
    exact mul_lt_mul (P.yh.trans hs) P.yt.le P.ypos (P.hpos.trans hs).le
  have hd : P.L.val (P.earlier z)/P.L.val P.t ≤ P.earlier z/P.t := by
    rw [div_le_div_iff₀ P.lp P.pos]
    unfold Twin.Pair.val Twin.quad
    linarith only [mul_pos (sub_pos.mpr ht) (sub_pos.mpr (h.trans_lt ha))]
  refine hd.trans_eq ?_
  rw [P.center _ P.hz,rate,if_pos rfl]
  have := zero_lt_one.trans P.h1
  have := P.pos
  field_simp

theorem slowCase (h : P.L.p ≤ P.y ^ 2) (ha : 7 / 4 ≤ P.A) : P.Conditions slow := by
  have hh := P.slowSlope h
  have hf : f slow P.A = 1/2 := by simp [f]
  have hn : 5 / 2 ≤ P.G := by linarith only [ha,P.lowerSlope,hh,P.sg]
  refine ⟨hn,(mul_pos zero_lt_two (sq_pos_of_pos (sub_pos.mpr P.Ap))).trans_le (P.minU slow),
    ?_,?_,?_,P.slowReading h⟩
  · simpa only [U,if_pos rfl,hf] using! P.lowerCurve hh P.βp.le (by norm_num)
  · rw [g,hf]; linarith only [ha]
  · rw [g,hf]; linarith only [P.lowerSlope,hh]

end Point

end
end SPR.N8.TailPeak
