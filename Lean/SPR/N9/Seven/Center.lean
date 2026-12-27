import SPR.N9.Seven.Stage
import SPR.N9.FourthPair.Data

/-!
# Distances to the extra three roots in the second-root coordinate
-/

namespace SPR.N9.Seven

noncomputable section

open SPR.N8 SPR.N8.Scale44 SPR.N8.Bridge112

namespace Stage

variable (B : Stage)

theorem upper (t : ℝ) : B.P.E t = B.X t * B.F t := by
  unfold Positions.E Positions.A X F
  ring

def atT (t : ℝ) := B.P.s + B.R * t

theorem center : B.atT 0 = B.P.s := by simp [atT]
theorem first_root : B.atT (-1) = B.P.r := by unfold atT Distances.R; ring
theorem second_node : B.atT (-B.G.b) = B.P.b := by rw [atT,mul_neg,B.b]; ring

theorem sp : 0 < B.P.s := B.P.wp.trans B.P.ws
theorem sx : B.P.s < B.P.x := B.P.sd.trans B.P.dx
theorem sy : B.P.s < B.P.z := B.sx.trans B.P.xz
theorem sh : B.P.s < B.P.h := B.sy.trans B.zy
theorem sj : B.P.s < B.P.j := B.sh.trans B.P.hj
theorem sl : B.P.s < B.P.l := B.sj.trans B.P.jl
theorem sK : B.P.s < B.P.β := B.sx.trans B.P.xb
theorem sN : B.P.s < B.P.N := B.sK.trans (B.P.bk.trans (B.P.kg.trans B.P.gn))
theorem si : B.P.η < B.P.s := B.P.ew.trans B.P.ws
theorem st : B.P.τ < B.P.s := B.P.head.trans (B.P.ra.trans (B.P.ab.trans B.P.bs))

theorem sz : B.P.s < B.z := B.sl.trans B.lz
theorem sp₄ : B.P.s < B.p := B.sz.trans B.zp
theorem so : B.P.s < B.o := B.sp₄.trans B.po

def Q : FourthPair.Tail B.G := by
  refine ⟨B.R / (B.p - B.P.s),B.R / (B.z - B.P.s),B.R / (B.o - B.P.s),B.R / (B.P.s + B.Λ),
    div_pos B.rp (sub_pos.mpr B.so),?_,?_,?_,div_pos B.rp (add_pos B.sp B.Λp),?_⟩
  · exact div_lt_div_of_pos_left B.rp (sub_pos.mpr B.sp₄) (sub_lt_sub_right B.po _)
  · exact div_lt_div_of_pos_left B.rp (sub_pos.mpr B.sz) (sub_lt_sub_right B.zp _)
  · exact div_lt_div_of_pos_left B.rp (sub_pos.mpr B.sl) (sub_lt_sub_right B.lz _)
  · change _ < 1 / (B.P.s / B.R)
    rw [one_div,inv_div]
    exact div_lt_div_of_pos_left B.rp B.sp (lt_add_of_pos_right _ B.Λp)

theorem ω : B.Q.ω * (B.p - B.P.s) = B.R := div_mul_cancel₀ _ (sub_pos.mpr B.sp₄).ne'
theorem ζ : B.Q.ζ * (B.z - B.P.s) = B.R := div_mul_cancel₀ _ (sub_pos.mpr B.sz).ne'
theorem o₄ : B.Q.o * (B.o - B.P.s) = B.R := div_mul_cancel₀ _ (sub_pos.mpr B.so).ne'
theorem μ : B.Q.μ * (B.P.s + B.Λ) = B.R := div_mul_cancel₀ _ (add_pos B.sp B.Λp).ne'

theorem Spos : 0 < B.S B.P.s := by
  have hx := sub_ne_zero.mpr B.sx.ne
  have hy := sub_ne_zero.mpr B.sy.ne
  exact mul_pos (sq_pos_of_ne_zero (mul_ne_zero hx hy))
    (mul_pos (sq_pos_of_pos (sub_pos.mpr B.st)) (mul_pos (sq_pos_of_pos (sub_pos.mpr B.sp₄))
      (mul_pos B.P.gp (add_pos B.sp B.Λp))))

theorem Tpos : 0 < B.T B.P.s := mul_pos (mul_pos
  (mul_pos (mul_pos B.sp (sub_pos.mpr B.P.sd)) (sub_pos.mpr B.sj))
  (sub_pos.mpr B.P.cs)) (sub_pos.mpr B.sz)

theorem Hneg : 0 < -B.H B.P.s := neg_pos.mpr (mul_neg_of_neg_of_pos
  (mul_neg_of_pos_of_neg (mul_pos (mul_pos B.P.gp (sub_pos.mpr B.sK))
    (sub_pos.mpr B.sN)) (sub_neg.mpr B.si)) (sub_pos.mpr B.so))

theorem axis (A : B.Source) : B.T B.P.s * (-B.H B.P.s) = B.S B.P.s := by
  have h := A.eq B.P.s
  rw [B.upper,X,sub_self,mul_zero,zero_mul,zero_mul,zero_mul,zero_mul] at h
  linarith only [h]

end Stage

end
end SPR.N9.Seven

