import SPR.General.Recovery.Form

/-!
# Strict directions and the two finite boundary slopes
-/

namespace SPR.General.Recovery

noncomputable section

open Polynomial WideBoxes RadiusBound Split Set Filter
open scoped Topology

variable {n m : ℕ} {K : RawBox n} {a b : ℝ[X]}

variable {t p q : ℝ}

private theorem signs (K : RawBox n) (hn : 1 ≤ n) (ht : 0 < t) (hs : K.Stable) :
    Accept K t 1 0 ∨ Accept K t (-1) 0 ∨ Accept K t 0 1 ∨ Accept K t 0 (-1) := by
  by_contra h
  simp only [← test_pos hn ht,not_or,not_lt] at h
  unfold test at h
  simp only [LinearMap.coe_mk,AddHom.coe_mk,half,ends,abs_neg,abs_one,abs_zero,zero_mul,
    sub_zero,one_mul,neg_one_mul,add_zero,zero_add] at h
  have zero {x r : ℝ} (h₁ : x - r ≤ 0) (h₂ : -x - r ≤ 0) : |0 - x| ≤ r := by
    rw [zero_sub,abs_neg,abs_le]
    constructor <;> linarith only [h₁,h₂]
  obtain ⟨a,ha,he,ho⟩ := realize hn K (t := t) (zero h.1 h.2.1) (zero h.2.2.1 h.2.2.2)
  apply Segment.value_ne_zero (hs a ha) (z := Complex.I * (Real.sqrt t : ℂ)) (by simp)
  apply Complex.ext
  · rw [value_evenAxis,Real.sq_sqrt ht.le,he,Complex.zero_re]
  rw [value_oddAxis,Real.sq_sqrt ht.le,ho,mul_zero,Complex.zero_im]

/-- The rectangle misses the origin even when its interior is empty. -/
theorem pivot (K : RawBox n) (hn : 1 ≤ n) (ht : 0 < t) (hs : K.Stable) :
    ∃ p q : ℝ, p^2 + q^2 = 1 ∧ Accept K t p q := by
  rcases signs K hn ht hs with h | h | h | h
  · exact ⟨1,0,by norm_num,h⟩
  · exact ⟨-1,0,by norm_num,h⟩
  · exact ⟨0,1,by norm_num,h⟩
  exact ⟨0,-1,by norm_num,h⟩

/-- Along any line parallel to a strict direction the minimum goes
from a negative value to a positive one. -/
theorem cut (hn : 1 ≤ n) (ht : 0 < t) (hp : Accept K t p q) (x y : ℝ) :
    ∃ c : ℝ, test n t (x + c * p) (y + c * q) (ends K) = 0 := by
  let f (s : ℝ) := test n t (x + s * p) (y + s * q) (ends K)
  have hc : Continuous f := test_continuous K t (by fun_prop) (by fun_prop)
  let u := test n t p q (ends K)
  let v := test n t x y (ends K)
  have hu : 0 < u := (test_pos hn ht).mpr hp
  let d := |v| / u + 1
  have hd : 0 < d := by unfold d; positivity
  have hh : |v| < d * u := by
    rw [show d = |v| / u + 1 from rfl,add_mul,div_mul_cancel₀ _ hu.ne',one_mul]
    exact lt_add_of_pos_right _ hu
  have hl : f (-d) < 0 := by
    obtain ⟨a,ha,he⟩ := reaches K hn t x y
    have h₁ : v = _ := he
    have h₂ : u ≤ _ := test_le hn ht ha p q
    apply lt_of_le_of_lt (test_le hn ht ha _ _)
    linarith only [h₁,mul_le_mul_of_nonneg_left h₂ hd.le,(le_abs_self v).trans_lt hh]
  have hr : 0 < f d := by
    obtain ⟨a,ha,he⟩ := reaches K hn t (x + d * p) (y + d * q)
    have h₁ : v ≤ _ := test_le hn ht ha x y
    have h₂ : u ≤ _ := test_le hn ht ha p q
    unfold f
    rw [he]
    linarith only [h₁,mul_le_mul_of_nonneg_left h₂ hd.le,(neg_le_abs v).trans_lt hh]
  obtain ⟨c,_,h⟩ := intermediate_value_Icc (neg_le_self hd.le) hc.continuousOn
    (show (0 : ℝ) ∈ Icc (f (-d)) (f d) from ⟨hl.le,hr.le⟩)
  exact ⟨c,h⟩

end
end SPR.General.Recovery
