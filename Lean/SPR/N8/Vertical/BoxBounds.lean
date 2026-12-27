import SPR.N8.Vertical.Net
import SPR.N8.Vertical.Moving

/-!
# The two non-unit faces of the five-dimensional box
-/

namespace SPR.N8.Vertical

open Polynomial

noncomputable section

open Horizontal (Frame quadAt product_less)
open Projection

namespace Full

variable (F : Full)

theorem es : F.η < 5 / 6 := by
  by_contra! he
  obtain ⟨l,hl,ht,h₁,h₂⟩ := peak F.ap F.at' (by norm_num) he F.et
  have hx := F.xp
  have hh : 1+F.x ≤ 7/6*(1+F.x*l) := by
    linarith only [mul_le_mul_of_nonneg_left h₁ hx.le]
  have ha : F.k+F.h*l ≤ F.k+l := by linarith only [mul_lt_of_lt_one_left hl F.ht]
  have hb : F.k+F.h*l ≤ F.k+F.h := by linarith only [mul_lt_of_lt_one_right F.hp ht]
  have hc : (F.k+F.h*l)^2 ≤ (F.k+l)*(F.k+F.h) := by
    have := F.kp
    have := F.hp
    rw [sq]
    exact mul_le_mul ha hb (by positivity) (by positivity)
  have hd : ((1-F.a*l)*(1-F.η*l))^2*(7/6)^3 ≤ (1-l)*(1-F.a) := by
    linarith only [h₂,mul_pos (sub_pos.mpr ht) (sub_pos.mpr F.at')]
  refine not_lt_of_ge ?_ (F.plain hl.le ht)
  have hm := mul_le_mul (mul_le_mul hd hc (sq_nonneg _)
    (mul_nonneg (sub_nonneg.mpr ht.le) (sub_nonneg.mpr F.at'.le))) (le_refl ((1+F.x*l)^3))
    (by positivity) (by have := F.kp; have := F.hp; have := sub_pos.mpr ht
                        have := sub_pos.mpr F.at'; positivity)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh 3)
    (mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans ?_
  rw [mul_pow _ _ 3]
  convert hm using 1 <;> simp only [mul_assoc,mul_comm,mul_left_comm]

theorem kt : F.k < 5 := by
  obtain ⟨μ,hm,ht,_,h⟩ := F.moving
  have hw : F.w*μ < 1 := (mul_lt_of_lt_one_right F.wp ht).trans F.wt
  have h₁ : F.s ≤ 5/6*F.w := F.sj.le.trans (mul_le_mul F.es.le
    (pow_le_of_le_one F.wp.le F.wt.le (by decide : 2 ≠ 0)) (sq_nonneg _) (by norm_num))
  have h₂ : 1-5/6*(F.w*μ) ≤ 1-F.s*μ := by
    linarith only [mul_le_mul_of_nonneg_right h₁ hm.le]
  have h₃ : (1-F.w*μ)^2 ≤ 32/25*(1-F.s*μ)^3 := by
    have hx := mul_nonneg (sq_nonneg (5*(F.w*μ)-3))
      (show 0 ≤ 21-20*(F.w*μ) by linarith only [hw])
    linarith only [hx,pow_le_pow_left₀ (show 0 ≤ 1-5/6*(F.w*μ) by linarith only [hw]) h₂ 3]
  have he : F.rebate₀ μ ≤ 1 := sub_le_self _
    (mul_nonneg F.tp.le (mul_pos F.sp hm).le)
  have hh := (h.trans_le (mul_le_of_le_one_right (by positivity) he)).trans_le
    (mul_le_mul_of_nonneg_left h₃ (by positivity))
  have hs := Horizontal.Scale.cut_pos F.sp F.st ht.le
  have hk := F.kp
  have hh' : (1-F.s*μ)^3*(1+F.k*μ) < 4*μ*(32/25*(1-F.s*μ)^3) :=
    lt_of_le_of_lt (le_mul_of_one_le_right (by positivity)
      (le_add_of_nonneg_right (mul_pos F.ap F.kp).le)) hh
  have hg : 1+F.k*μ < 4*μ*(32/25) :=
    lt_of_mul_lt_mul_left (by convert hh' using 1; ring) (pow_nonneg hs.le 3)
  apply lt_of_mul_lt_mul_right _ hm.le
  linarith only [hg,ht]

end Full

end
end SPR.N8.Vertical
