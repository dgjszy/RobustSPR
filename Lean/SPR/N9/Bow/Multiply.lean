import SPR.N9.Bow.Apart

/-!
# Close the two secants under multiplication
-/
namespace SPR.N9.Bow
noncomputable section

open Polynomial Set Filter
open scoped Topology
variable {a x y v : ℝ} {F G : ℝ → ℝ}

private theorem product {A B D E a b y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D) (hE : 0 ≤ E) (hy : 0 ≤ y)
    (h₁ : A-D*y ≤ a) (h₂ : B-E*y ≤ b) :
    A*B-(A*E+B*D)*y ≤ a*b := by
  rcases le_or_gt (A-D*y) 0 with hn | hn
  · linarith only [mul_nonneg ha hb,mul_nonpos_of_nonpos_of_nonneg hn hB,
      mul_nonneg (mul_nonneg hA hE) hy]
  linarith only [mul_le_mul_of_nonneg_right h₁ hb,
    mul_le_mul_of_nonneg_left h₂ hn.le,mul_nonneg (mul_nonneg hD hE) (sq_nonneg y)]

theorem falls_out {B G : ℝ → ℝ} (ha : a < x) (hx : x ≤ y) (hy : y < v)
    (hs : (v-a)*F a*B a < G a)
    (he : (v-x)*F x*B x = G x)
    (ht : ∃ e, ∀ t, G t = G x + e*(t-x))
    (hf : ∃ L, ContinuousAt L y ∧ ∀ t, x < t → t < v →
      (v-t)*F t*B t - G t = (t-x)*(t-y)*L t)
    (h : Fall v x F)
    (hp : ∀ t, a ≤ t → t < v → 0 ≤ B t)
    (hB : ∀ t, x < t → t < v →
      B x + (B x-B a)/(x-a)*(t-x) ≤ B t) :
    B a < B x := by
  by_contra! h₀
  obtain ⟨d,hd,hd'⟩ := h.support
  have hv := hx.trans_lt hy
  let A := (v-x)*F x
  let D := ((v-a)*F a - A)/(x-a)
  let E := (B a-B x)/(x-a)
  have hD : d ≤ D := by
    rw [le_div_iff₀ (sub_pos.mpr ha)]
    linarith only [hd' a (ha.trans hv)]
  have hE := div_nonneg (sub_nonneg.mpr h₀) (sub_pos.mpr ha).le
  have h₁ := hp x ha.le hv
  refine separates ha hx hy hs ht hf ?_
  intro t hxt htv
  rcases hxt with rfl | hxt
  · rw [div_mul_cancel₀ _ (sub_ne_zero.mpr ha.ne),add_sub_cancel]
  have h₂ : A-D*(t-x) ≤ (v-t)*F t := by
    linarith only [hd' t htv,mul_le_mul_of_nonneg_right hD (sub_pos.mpr hxt).le]
  have h₃ : B x-E*(t-x) ≤ B t := by
    unfold E
    rw [sub_eq_add_neg,← neg_mul,← neg_div,neg_sub]
    exact hB t hxt htv
  refine le_trans ?_ (product (mul_nonneg (sub_pos.mpr htv).le (h.positive t htv))
    (hp t (ha.trans hxt).le htv) (mul_pos (sub_pos.mpr hv) h.pos).le h₁
    (hd.le.trans hD) hE (sub_pos.mpr hxt).le h₂ h₃)
  have h₄ : (v-a)*F a = A+D*(x-a) := by
    unfold D
    rw [div_mul_cancel₀ _ (sub_pos.mpr ha).ne',add_sub_cancel]
  have h₅ : B a = B x+E*(x-a) := by
    unfold E
    rw [div_mul_cancel₀ _ (sub_pos.mpr ha).ne',add_sub_cancel]
  change A*B x = G x at he
  have hm : ((v-a)*F a*B a-G x)/(a-x) = -(A*E+B x*D)-D*E*(x-a) := by
    apply (div_eq_iff (sub_ne_zero.mpr ha.ne)).mpr
    calc
      _ = (A+D*(x-a))*(B x+E*(x-a))-A*B x := by
        exact congrArg₂ (· - ·) (congrArg₂ (· * ·) h₄ h₅) he.symm
      _ = _ := by ring
  rw [hm,← he]
  change _ ≤ A * B x - (A * E + B x * D) * (t - x)
  linarith only [mul_nonneg (mul_nonneg (mul_nonneg (hd.le.trans hD)
    (show 0 ≤ E from hE)) (sub_pos.mpr ha).le) (sub_pos.mpr hxt).le]

end
end SPR.N9.Bow
