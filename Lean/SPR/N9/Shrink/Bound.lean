import SPR.N9.Shrink.Comparison
import Mathlib.Analysis.Real.Sqrt

/-!
# Upper bound incompatible with the late convex chord

Scale H by the geometric mean of the two late positions divided by
the square root of the bound on the early quadratic. The alternative
right-hand side with N + B is unnecessary.
-/

namespace SPR.N9.Shrink

variable {B P U V K H N l h : ℝ}

private theorem scaled (hb : 0 < B) (hb' : B < 1)
    (hl : 0 < l) (hl' : l < 1) (hH : l < H) (hn : H < N)
    (he : (1 + 4 * B) * l ^ 2 = H * N) (hq : l * h = H) :
    (1+3*(H+B))*((H-l*B)*(H-l))*(N-H) ≤ l^2*(2*B*(1+B))*N := by
  have hp := hl.trans hH
  have hd := sub_pos.mpr hn
  have ha : 1 < h := (mul_lt_mul_iff_right₀ hl).mp (by rw [mul_one,hq]; exact hH)
  have ha' := zero_lt_one.trans ha
  have hm : H < h := hq ▸ (mul_lt_of_lt_one_left ha' hl')
  have ht : (1+4*B)*(N-H) = N*(1+4*B-h^2) := by
    have hr : N*h^2 = (1+4*B)*H := by
      apply (mul_right_cancel₀ (show l^2 ≠ 0 by positivity))
      calc
        _ = (H*N)*H := by rw [← hq]; ring
        _ = _ := by rw [← he]; ring
    linarith only [hr]
  have hs : h^2 ≤ 1+4*B := by
    apply sub_nonneg.mp
    exact (nonneg_of_mul_nonneg_right (ht ▸ (by positivity : 0 ≤ (1+4*B)*(N-H)))
      (hp.trans hn))
  apply (mul_le_mul_iff_left₀ (show 0 < 1+4*B by positivity)).mp
  calc
    _ ≤ (1+3*(h+B))*((H-l*B)*(H-l))*(N-H)*(1+4*B) := by
      have := sub_pos.mpr ((mul_lt_of_lt_one_right hl hb').trans hH)
      have := sub_pos.mpr hH
      gcongr
    _ = l^2*N*((1+3*(h+B))*(h-B)*(h-1)*(1+4*B-h^2)) := by
      rw [show (H-l*B)*(H-l) = l^2*(h-B)*(h-1) by rw [← hq]; ring]
      rw [mul_assoc _ (N-H),mul_comm (N-H),ht]
      ring
    _ ≤ l^2*N*(2*B*(1+B)*(1+4*B)) :=
      mul_le_mul_of_nonneg_left (scalar hb hb' ha.le hs) (by have := hp.trans hn; positivity)
    _ = _ := by ring

/-- The four scalar constraints coming from the actual head imply a
strict upper bound even after omitting B from its final factor. -/
theorem bound (hb : 0 < B) (hp : B < P) (hp' : P < 1)
    (hu : 0 < U) (hv : V < K) (hh : K < H) (hn : H < N)
    (hk : 1 - P + U < K) (hm : U * V < B) (ha : P * H * N < (1 + 4 * B) * U * V) :
    (1 + 3 * (H + B)) * (H - U) * (H - K) * (N - H) < (B + U) * (B + K) * N := by
  have hH : 0 < H := by linarith only [hu,hp',hk,hh]
  have hN := hH.trans hn
  have hP := hb.trans hp
  have hc : 0 < 1+4*B := by positivity
  let l := Real.sqrt (H*N/(1+4*B))
  have hl : 0 < l := Real.sqrt_pos.mpr (by positivity)
  have he : (1+4*B)*l^2 = H*N := by
    rw [show l^2 = H*N/(1+4*B) from Real.sq_sqrt (by positivity),mul_div_cancel₀ _ hc.ne']
  have hs : P*l^2 < U*V := by
    apply (mul_lt_mul_iff_right₀ hc).mp
    linarith only [ha,congrArg (P * ·) he]
  have hl' : l < 1 := by
    have hw := (mul_lt_mul_iff_right₀ hP).mp
      (show P*l^2 < P*1 by rw [mul_one]; exact hs.trans (hm.trans hp))
    nlinarith only [hw,sq_nonneg (l-1)]
  have hu' := hs.trans (mul_lt_mul_of_pos_left hv hu)
  have hkl := scale_lt hp' hu hl hl' hk hu'
  obtain ⟨h₁,h₂⟩ := compare hb hp hp' hl hl' hkl hh hu'
  have h₃ := scaled hb (hp.trans hp') hl hl' (hkl.trans hh) hn he (mul_div_cancel₀ H hl.ne')
  rw [mul_assoc _ (H-U)]
  exact lt_trans (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h₁ (by positivity))
    (sub_pos.mpr hn)) (h₃.trans_lt (mul_lt_mul_of_pos_right h₂ hN))

end SPR.N9.Shrink

