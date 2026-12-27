import SPR.N9.PairWidth.Deflate

/-!
# Matching the cubic and the three observations
-/
namespace SPR.N9.PairWidth
noncomputable section

open Polynomial SecPair PairJet

def cubic (x y z t : ℝ) := (t-x)*(t-y)*(t-z)

private theorem same {u v w a b c A B C : ℝ} (hu : u < v) (hv : v < w)
    (h : ∀ x ∈ ({u,v,w} : Set ℝ),
      A+(x-u)*(B+(x-v)*C) = a+(x-u)*(b+(x-v)*c)) :
    ∀ x, A+(x-u)*(B+(x-v)*C) = a+(x-u)*(b+(x-v)*c) := by
  have ha : A = a := by simpa using h u (by simp)
  subst A
  have hb := add_left_cancel (h v (by simp))
  have he : B = b := by simpa using mul_left_cancel₀ (sub_pos.mpr hu).ne' hb
  subst B
  have hc := add_left_cancel (h w (by simp))
  have hf := mul_left_cancel₀ (sub_pos.mpr (hu.trans hv)).ne' hc
  have hg := mul_left_cancel₀ (sub_pos.mpr hv).ne' (add_left_cancel hf)
  subst C
  exact fun _ => rfl

theorem interpolate {u v w ξ K a b c : ℝ} (hu : u < v) (hv : v < w)
    (h : ∀ x ∈ ({u,v,w} : Set ℝ), cubic 0 ξ K x = a+(x-u)*(b+(x-v)*c)) :
    ∀ x, cubic 0 ξ K x - cubic u v w x = a+(x-u)*(b+(x-v)*c) := by
  let B := u^2+u*v+v^2-(ξ+K)*(u+v)+ξ*K
  let C := u+v+w-ξ-K
  have he (x : ℝ) : cubic 0 ξ K x - cubic u v w x =
      cubic 0 ξ K u + (x-u)*(B+(x-v)*C) := by unfold B C cubic; ring
  have hh (x : ℝ) (hx : x ∈ ({u,v,w} : Set ℝ)) :
      cubic 0 ξ K u+(x-u)*(B+(x-v)*C) = a+(x-u)*(b+(x-v)*c) := by
    rw [← he,h x hx]
    have hz : cubic u v w x = 0 := by
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl <;> simp [cubic]
    rw [hz,sub_zero]
  exact fun x => (he x).trans (same hu hv hh x)

end
end SPR.N9.PairWidth
