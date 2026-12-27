import SPR.N8.Five.Roots

/-!
# The sign pattern determining a cubic and all three of its zeros
-/

namespace SPR.N8.Five

open Polynomial

noncomputable section

namespace Form

variable {n : ℕ} {a b x y u v : ℝ} {f g : ℝ → ℝ}

/-- The positions and the simple product expansion follow from four strict tests. -/
structure Rising (f : ℝ → ℝ) (a u v x y : ℝ) where
  i : ℝ
  j : ℝ
  k : ℝ
  ui : u < i
  iv : i < v
  vj : v < j
  jx : j < x
  xk : x < k
  ky : k < y
  pos : 0 < a
  eq : ∀ t, f t = a*((t-i)*(t-j)*(t-k))

theorem rise (h : Form 3 a f) (huv : u < v) (hvx : v < x) (hxy : x < y)
    (hu : f u < 0) (hv : 0 < f v) (hx : f x < 0) (hy : 0 < f y) :
    Nonempty (Rising f a u v x y) := by
  obtain ⟨i,ui,iv,hi⟩ := h.root huv hu hv
  obtain ⟨j,vj,jx,hj⟩ := h.down hvx hv hx
  obtain ⟨k,xk,ky,hk⟩ := h.root hxy hx hy
  have he := h.cubic hi hj hk (iv.trans vj) (jx.trans xk)
  refine ⟨⟨i,j,k,ui,iv,vj,jx,xk,ky,?_,he⟩⟩
  rw [he] at hy
  exact pos_of_mul_pos_left hy (by
    have hi := sub_pos.mpr (iv.trans (hvx.trans hxy))
    have hj := sub_pos.mpr (jx.trans hxy)
    have hk := sub_pos.mpr ky
    positivity)

namespace Rising

variable (R : Rising f a u v x y) {t : ℝ}
include R

theorem left (ht : t ≤ u) : f t < 0 := by
  rw [R.eq]
  exact mul_neg_of_pos_of_neg R.pos (mul_neg_of_pos_of_neg
    (mul_pos_of_neg_of_neg (sub_neg.mpr (ht.trans_lt R.ui))
      (sub_neg.mpr (ht.trans_lt (R.ui.trans (R.iv.trans R.vj)))))
    (sub_neg.mpr (ht.trans_lt (R.ui.trans (R.iv.trans (R.vj.trans (R.jx.trans R.xk)))))))

theorem right (ht : y ≤ t) : 0 < f t := by
  rw [R.eq]
  exact mul_pos R.pos (mul_pos (mul_pos
    (sub_pos.mpr ((R.iv.trans (R.vj.trans (R.jx.trans (R.xk.trans R.ky)))).trans_le ht))
    (sub_pos.mpr ((R.jx.trans (R.xk.trans R.ky)).trans_le ht))) (sub_pos.mpr (R.ky.trans_le ht)))

end Rising

end Form

end
end SPR.N8.Five
