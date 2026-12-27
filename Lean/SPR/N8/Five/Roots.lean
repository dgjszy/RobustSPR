import SPR.N8.Five.Form

/-!
# Removing ordered simple zeros, without any multiplicity assumption
-/

namespace SPR.N8.Five

open Polynomial

noncomputable section

namespace Form

variable {n : ℕ} {a b x y u v : ℝ} {f g : ℝ → ℝ}

theorem pair (h : Form (n + 2) a f) (hx : f x = 0) (hy : f y = 0) (hxy : x < y) :
    ∃ g, Form n a g ∧ ∀ t, f t = (t - x) * (t - y) * g t := by
  obtain ⟨g,hg,he⟩ := h.cut hx
  rw [he] at hy
  obtain ⟨u,hu,hi⟩ := hg.cut ((mul_eq_zero.mp hy).resolve_left (sub_pos.mpr hxy).ne')
  exact ⟨u,hu,by simp [he,hi,mul_assoc]⟩

theorem three (h : Form (n + 3) a f) (hu : f u = 0) (hx : f x = 0) (hy : f y = 0)
    (hux : u < x) (hxy : x < y) :
    ∃ g, Form n a g ∧ ∀ t, f t = (t - u) * (t - x) * (t - y) * g t := by
  obtain ⟨g,hg,he⟩ := h.cut hu
  rw [he] at hx hy
  obtain ⟨w,hw,hi⟩ := hg.pair ((mul_eq_zero.mp hx).resolve_left (sub_pos.mpr hux).ne')
    ((mul_eq_zero.mp hy).resolve_left (sub_pos.mpr (hux.trans hxy)).ne') hxy
  exact ⟨w,hw,by simp [he,hi,mul_assoc]⟩

theorem cubic (h : Form 3 a f) (hu : f u = 0) (hx : f x = 0) (hy : f y = 0)
    (hux : u < x) (hxy : x < y) :
    ∀ t, f t = a * ((t - u) * (t - x) * (t - y)) := by
  obtain ⟨g,⟨P,hp,rfl,hg⟩,he⟩ := three (n := 0) h hu hx hy hux hxy
  intro t
  rw [he,hg,eval_eq_sum_range' (show P.natDegree < 1 by omega)]
  simp [mul_comm]

theorem four (h : Form (n + 4) a f) (hu : f u = 0) (hv : f v = 0)
    (hx : f x = 0) (hy : f y = 0) (huv : u < v) (hvx : v < x) (hxy : x < y) :
    ∃ g, Form n a g ∧ ∀ t, f t = (t - u) * (t - v) * ((t - x) * (t - y)) * g t := by
  obtain ⟨g,hg,he⟩ := h.pair hu hv huv
  have hz {t : ℝ} (ht : v < t) (hh : f t = 0) : g t = 0 := by
    rw [he] at hh
    exact (mul_eq_zero.mp hh).resolve_left
      (mul_pos (sub_pos.mpr (huv.trans ht)) (sub_pos.mpr ht)).ne'
  obtain ⟨w,hw,hi⟩ := hg.pair (hz hvx hx) (hz (hvx.trans hxy) hy) hxy
  exact ⟨w,hw,by simp [he,hi,mul_assoc]⟩

theorem affine (h : Form 1 a f) : ∀ t, f t = a * t + f 0 := by
  obtain ⟨P,hp,rfl,he⟩ := h
  intro t
  rw [he,he,eval_eq_sum_range' (show P.natDegree < 2 by omega)]
  simp [Finset.sum_range_succ,coeff_zero_eq_eval_zero,add_comm]

theorem root (h : Form n a f) (hxy : x < y) (hx : f x < 0) (hy : 0 < f y) :
    ∃ z, x < z ∧ z < y ∧ f z = 0 := by
  obtain ⟨z,⟨ha,hb⟩,hz⟩ := intermediate_value_Ioo hxy.le h.continuous.continuousOn
    (show 0 ∈ Set.Ioo (f x) (f y) from ⟨hx,hy⟩)
  exact ⟨z,ha,hb,hz⟩

theorem down (h : Form n a f) (hxy : x < y) (hx : 0 < f x) (hy : f y < 0) :
    ∃ z, x < z ∧ z < y ∧ f z = 0 := by
  obtain ⟨z,⟨ha,hb⟩,hz⟩ := intermediate_value_Ioo' hxy.le h.continuous.continuousOn
    (show 0 ∈ Set.Ioo (f y) (f x) from ⟨hy,hx⟩)
  exact ⟨z,ha,hb,hz⟩

end Form

end
end SPR.N8.Five
