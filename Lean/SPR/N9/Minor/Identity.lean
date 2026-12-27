import SPR.N9.Minor.Cap
import SPR.N9.Minor.Residue

/-!
# A common rational identity on an open interval containing three marks
-/

namespace SPR.N9.Minor

noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Five (Form)

namespace Frame

variable (L : Frame)

theorem R_eq {t : ℝ} (ht : L.b + t < L.g) : L.tail (L.b + t) * L.R t =
    L.amp * (L.b + t - L.c) * L.W.eval (L.b + t) * ((L.j - (L.b + t)) * (L.z - (L.b + t))) := by
  have hy : 0 < 1 + (L.site.F - t) * L.site.y := by
    apply pos_of_mul_pos_right _ (sub_pos.mpr L.fw).le
    rw [show L.site.y = 1 / (L.w - L.f) from rfl,L.piece L.fw]
    exact sub_pos.mpr (ht.trans L.gw)
  have hp : 0 < L.site.pole 2 (L.site.F - t) := by
    apply pos_of_mul_pos_right _ L.amp_pos.le
    rw [L.tail_eq]
    exact L.tail_pos ht
  rw [R,L.site.ratio_eq hy,L.shift,L.multi,← L.tail_eq]
  field_simp
  ring

theorem odd_gap (t : ℝ) :
    L.Q.eval t = L.S.eval t + t * ((t - L.c) * (t - L.d) * (L.j - t) * (L.z - t)) * L.W.eval t := by
  have ho : (L.D.P true).eval t = (t - L.c) * (t - L.d) * (L.j - t) * (L.z - t) := by
    rw [L.ok.weak_eval,L.weak,one_mul,← neg_sub t L.j,← neg_sub t L.z]
    simp only [mul_neg,neg_mul,neg_neg]
    rfl
  simp only [Q,S,Data.Q,W,Data.W,eval_add,eval_sub,eval_mul,eval_X,ho]
  ring

def Y (t : ℝ) := L.amp * L.Q.eval t / (t * L.tail t)

def shape (a c k h : ℝ) := Site.reduced a c k L.b h (L.d - L.b) L.R

theorem chart : ∃ a c k h : ℝ, 0 < h ∧ ∀ t, 0 < L.b + t → L.b + t < L.g →
    L.shape a c k h t = L.Y (L.b + t) := by
  obtain ⟨a,c,k,h,hh,he⟩ := L.extract
  refine ⟨a,c,k,h,hh,fun t ht hu ↦ ?_⟩
  rw [Y,eq_div_iff (mul_pos ht (L.tail_pos hu)).ne',L.odd_gap,mul_add,he t ht]
  unfold shape Site.reduced Site.linear
  linear_combination (L.b + t) * (t - (L.d - L.b)) * L.R_eq hu
end Frame

end
end SPR.N9.Minor

