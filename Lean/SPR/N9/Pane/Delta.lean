import SPR.N9.Pane.Budget

/-!
# Solving the second charge for the upper endpoint of δ
-/
namespace SPR.N9.Pane
noncomputable section

open SPR.N8.Dyadic SPR.N8.Scale44 Pole44

theorem shift_root {X b d u y : ℝ} (hx : 0 ≤ X)
    (h : d*u+d^2*b ≤ X) (hb : 0 ≤ b)
    (hy : y^2 ≤ u^2+4*b*X) : d*(u+y) ≤ 2*X := by
  have hr : 0 ≤ 2*X-d*u := by
    linarith only [h,mul_nonneg (sq_nonneg d) hb,hx]
  have he : (d*y)^2 ≤ (2*X-d*u)^2 := by
    linarith only [mul_le_mul_of_nonneg_left h hx,mul_le_mul_of_nonneg_left hy (sq_nonneg d)]
  have hz := (sq_le_sq₀ (abs_nonneg (d*y)) hr).mp (by rwa [sq_abs])
  linarith only [hz,le_abs_self (d*y)]

namespace Fits
variable {G : Geometry} {σ : ℝ} {r : Cell} (h : Fits G σ r)
include h

theorem delta : Hi r.delta G.δ := by
  let X := r.budget
  let u := down X (unit-r.b)
  let v := down r.b X
  have hx : G.t*G.δ ≤ val X := h.budget.le
  have hn : val u ≤ val X*(1-val r.b) :=
    ((Lo.self X).mul (Lo.one.sub (Hi.self r.b) (h.b.le.trans G.b1.le))).le
  have ht : val r.b * G.δ ≤ G.t*(1-(1-val r.b)*G.δ) := by
    linarith only [G.te,mul_nonneg (mul_nonneg (sub_nonneg.mpr h.b.le) G.δp.le) (money G).le]
  have he : G.δ * val u + G.δ^2 * val r.b ≤ val X := by
    have hp : 0 ≤ 1-(1-val r.b)*G.δ := by
      linarith only [G.δ1,mul_nonneg (nn r.b) G.δp.le]
    linarith only [mul_le_mul_of_nonneg_left hn G.δp.le,mul_le_mul_of_nonneg_right ht G.δp.le,
      mul_le_mul_of_nonneg_right hx hp]
  have hy : val (root (down u u+4*v))^2 ≤ val u^2+4*val r.b*val X := by
    apply (floor_sq _).trans
    rw [vadd,vmul]
    norm_num only [Nat.cast_ofNat]
    unfold v
    linarith only [floor_prod u u,floor_prod r.b X]
  apply h.D.best
  apply ((Hi.self X).times 2).cross (Lo.self _) G.δp.le G.δ1.le
  rw [vadd,Nat.cast_ofNat]
  exact shift_root (nn _) he (nn _) hy

end Fits
end
end SPR.N9.Pane
