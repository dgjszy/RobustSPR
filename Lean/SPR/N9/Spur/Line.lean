import SPR.N9.Spur.Data

/-!
# Interpolation with a simple pole in the odd width
-/

namespace SPR.N9.Spur

noncomputable section

open Polynomial SPR.N8
open SPR.N8.Twin (Pair quad)
open SPR.N8.Middle (Width)
open SPR.N8.Five (Layout Form)

/-- The interpolant is minus this affine function times the common quadratic V. -/
structure Line (B : Data) where
  f : ℝ → ℝ
  w : ℝ
  form : Form 1 w f
  u : f B.u * B.V B.u = B.D.eval B.u / B.u
  v : f B.v * B.V B.v = B.D.eval B.v / B.v

namespace Data

variable (B : Data)

theorem Vearly {t : ℝ} (ht : t < B.x) : 0 < B.V t :=
  mul_pos_of_neg_of_neg (sub_neg.mpr ht) (sub_neg.mpr (ht.trans B.xy))

theorem Vlate {t : ℝ} (ht : B.y < t) : 0 < B.V t :=
  mul_pos (sub_pos.mpr (B.xy.trans ht)) (sub_pos.mpr ht)

theorem Uearly {t : ℝ} (ht : t < B.u) : 0 < B.U t :=
  mul_pos_of_neg_of_neg (sub_neg.mpr ht) (sub_neg.mpr (ht.trans B.uv))

theorem Ulate {t : ℝ} (ht : B.v < t) : 0 < B.U t :=
  mul_pos (sub_pos.mpr (B.uv.trans ht)) (sub_pos.mpr ht)

theorem Vform : Form 2 1 B.V := by
  simpa only [one_mul,Layout.V] using! (Form.linear B.x).mul (Form.linear B.y)

theorem Uform : Form 2 1 B.U := by
  simpa only [one_mul,Layout.U] using! (Form.linear B.u).mul (Form.linear B.v)

theorem line : Nonempty (Line B) := by
  let c := B.D.eval B.u / B.u / B.V B.u
  let w := (B.D.eval B.v / B.v / B.V B.v - c) / (B.v - B.u)
  refine ⟨⟨fun t => w * (t - B.u) + c,w,?_,?_,?_⟩⟩
  · have hc : Form 1 0 (fun _ => c) := ⟨C c,by simp, by simp,by simp⟩
    simpa using ((Form.linear B.u).times w).add hc
  · simp only [sub_self,mul_zero,zero_add]
    exact div_mul_cancel₀ _ (B.Vearly B.ux).ne'
  · dsimp only [w]
    rw [div_mul_cancel₀ _ (sub_pos.mpr B.uv).ne',sub_add_cancel,
      div_mul_cancel₀ _ (B.Vearly B.vx).ne']

end Data

namespace Data

variable (B : Data)

theorem Lform : Form 2 1 B.L.val := by
  have ht : Form 1 1 (fun t => t) := by simpa using Form.linear 0
  have hc : Form 2 0 (fun _ => B.L.p) := ⟨C B.L.p, by simp, by simp,by simp⟩
  unfold Pair.val quad
  simpa only [pow_two,mul_one,sub_zero,add_zero]
    using ((ht.mul ht).sub ((ht.times (2 * B.L.m)).raise (show 1 < 2 by decide))).add hc

theorem Rform : Form 4 1 (B.R B.L) := by
  have ht := Form.linear B.τ
  unfold Layout.R
  simpa only [pow_two,mul_one] using (ht.mul ht).mul B.Lform

theorem Tform : Form 4 (-1) B.T := by
  have ht : Form 1 1 (fun t => t) := by simpa using Form.linear 0
  have he : B.T = fun t => -(t * ((t - B.c) * (t - B.d) * (t - B.j))) := by
    funext t
    unfold Layout.T
    ring
  rw [he]
  simpa only [mul_one,neg_one_mul] using
    (ht.mul (((Form.linear B.c).mul (Form.linear B.d)).mul (Form.linear B.j))).times (-1)

open Filter Topology

/-- Cancel a simple linear factor even at its zero. -/
theorem coreForm : Form 3 (-1) (core B.toLayout) := by
  have he : core B.toLayout = fun t => -((t - B.c) * (t - B.d) * (t - B.j)) := by
    funext t
    unfold core
    ring
  rw [he]
  simpa only [mul_one,neg_one_mul] using
    (((Form.linear B.c).mul (Form.linear B.d)).mul (Form.linear B.j)).times (-1)

end Data
end
end SPR.N9.Spur

