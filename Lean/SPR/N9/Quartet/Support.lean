import SPR.N9.Quartet.Spectra
import SPR.N9.Quartet.Degree

/-!
# The two positive quadratics off the marked intervals
-/

namespace SPR.N9.Quartet

noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Five (Form)

namespace Frame

variable (L : Frame)

theorem early {t : ℝ} (h : t < L.u) : 0 < L.U t :=
  mul_pos_of_neg_of_neg (sub_neg.mpr h) (sub_neg.mpr (h.trans L.uv))

theorem late {t : ℝ} (h : L.v < t) : 0 < L.U t :=
  mul_pos (sub_pos.mpr (L.uv.trans h)) (sub_pos.mpr h)

theorem leftV {t : ℝ} (h : t < L.x) : 0 < L.V t :=
  mul_pos_of_neg_of_neg (sub_neg.mpr h) (sub_neg.mpr (h.trans L.xy))

theorem rightV {t : ℝ} (h : L.y < t) : 0 < L.V t :=
  mul_pos (sub_pos.mpr (L.xy.trans h)) (sub_pos.mpr h)

theorem Uf : Form 2 1 L.U := by
  simpa only [one_mul,U] using! (Form.linear L.u).mul (Form.linear L.v)

theorem Vf : Form 2 1 L.V := by
  simpa only [one_mul,V] using! (Form.linear L.x).mul (Form.linear L.y)

theorem Tf : Form 5 1 L.T := by
  simpa only [sub_zero,one_mul,T] using! ((((Form.linear 0).mul (Form.linear L.c)).mul
    (Form.linear L.d)).mul (Form.linear L.j)).mul (Form.linear L.z)

theorem coref (g : ℝ) : Form 5 1 (L.core g) := by
  have ht := Form.linear L.τ
  have hw := Form.linear L.w
  have he : Form 1 1 (fun t ↦ t + g) := by simpa using Form.linear (-g)
  have hr : L.core g = fun t ↦ (t - L.τ) * (t - L.τ) * (t + g) * ((t - L.w) * (t - L.w)) := by
    funext t
    unfold core
    ring
  rw [hr]
  simpa only [mul_one] using ((ht.mul ht).mul he).mul (hw.mul hw)

theorem Hf : Form 4 1 (fun t ↦ L.H.eval t) :=
  ⟨L.H,L.ok.edge _ _,L.monic,fun _ ↦ rfl⟩

theorem hu : L.H.eval L.u + L.W.eval L.u < 0 := by
  rw [W,Data.W,eval_sub,H,add_sub_cancel]
  exact L.ok.second true true L.ξu L.uA

theorem hv : 0 < L.H.eval L.v + L.W.eval L.v := by
  rw [W,Data.W,eval_sub,H,add_sub_cancel]
  exact L.ok.third true true L.Av (L.vy.trans L.yN₁)

theorem hx : L.H.eval L.x < 0 :=
  L.ok.second true false (L.ηu.trans L.ux) L.xB

theorem hy : 0 < L.H.eval L.y :=
  L.ok.third true false L.By (L.ym.trans_le L.mN)

theorem ht : 0 < L.H.eval L.τ := L.ok.first true false L.τη

theorem at_m : 0 ≤ L.H.eval L.m := by
  rcases L.mN.eq_or_lt with e|h
  · rw [e]
    exact (L.ok.root true false 2).ge
  exact (L.ok.third true false L.Bm h).le

theorem upperEq (t : ℝ) : L.H₁.eval t = L.H.eval t + L.W.eval t := by
  rw [W,Data.W,eval_sub,H,H₁,add_sub_cancel]

theorem hp : L.H₁.eval L.p < 0 := by
  have h₁ := L.ξu.trans (L.uv.trans L.vp)
  have h₂ := L.Av.trans L.vp
  rw [H₁,L.ok.edge_eval]
  exact mul_neg_of_pos_of_neg (L.ok.top _ _) (mul_neg_of_pos_of_neg
    (mul_pos (mul_pos (sub_pos.mpr h₁) (sub_pos.mpr h₂)) (sub_pos.mpr L.N₁p))
    (sub_neg.mpr (L.pl.trans L.lo₁)))
end Frame

end
end SPR.N9.Quartet
