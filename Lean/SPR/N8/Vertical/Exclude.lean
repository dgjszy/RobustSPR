import SPR.N8.Vertical.Threshold
import SPR.N8.Vertical.Near
import SPR.N8.Vertical.Peak

/-!
# Forcing the centre of the late quadratic to the right of b
-/

namespace SPR.N8.Vertical

open Polynomial

noncomputable section

open Horizontal (Frame quadAt product_less)
open Projection

namespace Scale

variable (F : Scale)

private theorem cancel {d o x y e q u : ℝ}
    (hd : 0 < d) (ht : d < 1) (ho : 0 < o) (hs : o < 1)
    (hx : 0 < x) (hy : 0 < y) (he : 0 < e) (hu : 0 < u)
    (hc : e * d < o) (hm : x ≤ (2 - d) * y) (ha : (2 - d) * q ≤ 4 * (1 - d) * u)
    (hb : (1 + o * y) * u * (1 + y) ^ 3 < q * (1 + x) ^ 2 * (1 + e * y) ^ 2)
    (defn : d = threshold o) : False := by
  have hp : 0 < 2-d := by linarith only [ht]
  have h₁ : d*(1+e*y) ≤ d+o*y := by
    linarith only [mul_lt_mul_of_pos_right hc hy]
  have h₂ : 1+x ≤ 1+(2-d)*y := by linarith only [hm]
  have h₃ := mul_le_mul (mul_le_mul ha (pow_le_pow_left₀ (by positivity) h₂ 2)
    (sq_nonneg _) (by have := sub_pos.mpr ht; positivity))
    (pow_le_pow_left₀ (by positivity) h₁ 2) (sq_nonneg _)
    (by have := sub_pos.mpr ht; positivity)
  have h₄ := quartic ho.le hs.le hy.le
  dsimp only at h₄
  rw [← defn] at h₄
  refine not_lt_of_ge (h₃.trans (show _ ≤ (2-d)*d^2*(1+y)^3*(1+o*y)*u from ?_)) ?_
  · convert mul_le_mul_of_nonneg_right h₄ hu.le using 1
    ac_rfl
  · convert mul_lt_mul_of_pos_left hb (mul_pos hp (sq_pos_of_pos hd)) using 1 <;>
      simp only [mul_pow,mul_assoc,mul_comm,mul_left_comm]

theorem exclude (hn : F.C.n ≤ 1) (hg : F.C.g ≤ 1) : False := by
  obtain ⟨hd,hp,hc⟩ := F.small_cap
  have he := F.high hg
  obtain ⟨l,hl,ht,h₁,h₂⟩ := peak F.ap F.at' hd he.le F.et
  exact cancel hp (he.trans F.et) F.OP F.ot F.xp (mul_pos F.xp hl) F.C.ep
    (mul_pos (sub_pos.mpr ht) (sub_pos.mpr F.at')) hc
    (by linarith only [mul_le_mul_of_nonneg_left h₁ F.xp.le])
    (by rwa [← mul_assoc]) (F.near_window hn hg hl ht) rfl

end Scale

/-- This is the place where the two upper-odd readings enter simultaneously. -/
theorem Mapped.below {S Q : ℝ[X]} {P : Sheets S Q} {F : Frame} {C : Residual F}
    (p : Mapped P C) (h : Early P.toLayout Q)
    (hs : P.q * Vertical.upper P.toLayout P.s < P.D.eval P.s)
    (hh : P.q * Vertical.upper P.toLayout P.h < P.D.eval P.h) : P.b < P.M.m := by
  by_contra! hm
  exact (p.data h hs hh).scale.exclude (p.near hm).1 (p.near hm).2


end
end SPR.N8.Vertical
