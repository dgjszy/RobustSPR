import SPR.N9.Trident.Ratio
import SPR.N9.Trident.Affine
import SPR.N9.Trident.Seventh

/-!
# The value at zero pays for the affine constant
-/

namespace SPR.N9.Trident

noncomputable section

open Polynomial SPR.N8 SPR.N9.Spur
open SPR.N8.Five (Layout Form)
open SPR.N8.Twin (Pair quad)


namespace Upper

variable {B : Data} (A : Upper B)


theorem value (t : ℝ) : corner B t = A.ρ * (A.weight t * A.L.val t) := by
  rw [A.factor,weight,sub_sq_comm t A.b,sub_sq_comm t B.m,sub_sq_comm t B.p]

theorem free : B.γ * core B.toLayout 0 * B.D.eval 0 ≤ corner B 0 := by
  have hx : 0 < B.X 0 := by
    simp only [Layout.X,sub_zero]
    exact mul_pos (mul_pos (mul_pos B.rpos B.spos) B.hpos) B.lpos
  have he : 0 ≤ B.E.eval 0 := by rw [← coeff_zero_eq_eval_zero]; exact B.ew.coeff _
  rw [corner,Data.q]
  linarith only [B.below (le_refl 0),mul_nonneg (mul_pos B.dp hx).le he]

theorem prepaid {f i n w : ℝ} (hr : B.r < f) (hb : f < A.b) (hu : B.u < i)
    (hv : i < B.v) (hm : B.m < n) (hp : n < B.p) (hw : 0 < w)
    (he : ∀ t, high B t = (f - t) * (i - t) * (n - t) * (g (B := B) * t + w)) :
    B.γ * w * amount B f i n B.r ≤ A.ρ * A.L.p * A.weight B.r := by
  have ho : B.γ * w * amount B f i n 0 ≤ A.ρ * A.L.p * A.weight 0 := by
    have h := free (B := B)
    have hd := he 0
    simp only [high,zero_mul,zero_add,mul_zero] at hd
    rw [hd,A.value] at h
    unfold amount
    unfold core Pair.val quad at h
    linarith only [h]
  apply le_of_mul_le_mul_right _ A.ow_pos
  linarith only [mul_le_mul_of_nonneg_right ho A.rw_pos.le,
    mul_le_mul_of_nonneg_left (A.ratio hr hb hu hv hm hp) (mul_pos B.gp hw).le]

theorem paid :
    ∃ f i n, B.r < f ∧ f < A.b ∧ B.u < i ∧ i < B.v ∧ B.m < n ∧ n < B.p ∧
      (A.ρ * B.r + A.ν) * A.weight B.r ≤ B.γ * g (B := B) * amount B f i n B.r := by
  obtain ⟨f,i,n,w,hr,hb,hu,hv,hm,hp,hw,he⟩ := A.roots
  refine ⟨f,i,n,hr,hb,hu,hv,hm,hp,?_⟩
  have hh := (A.value B.r).symm.trans A.hr
  change _ = B.γ * core B.toLayout B.r * high B B.r at hh
  rw [he] at hh
  have h := A.prepaid hr hb hu hv hm hp hw he
  unfold Pair.val quad core at hh
  unfold amount at h ⊢
  unfold ν
  apply le_of_mul_le_mul_right _ B.rpos
  linarith only [hh,h]

end Upper

end
end SPR.N9.Trident

