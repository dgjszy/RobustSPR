import SPR.N8.Vertical.Peaks
import SPR.N8.Vertical.Bounds
import SPR.N8.Horizontal.LeftTest

/-!
# The three left tests use the same two endpoints
-/

namespace SPR.N8.Vertical

open Polynomial

noncomputable section

open Certificate.Grid

namespace Test

open Horizontal.Test
open Horizontal (cap mix factor loc location)

namespace Inside

variable {F : Full} {b : Cell} (h : Inside F b)

include h

theorem near_lo : Lo (near b) F.v₀ := by
  rw [F.vzero]
  exact l1.div (h1.add (h.kh.div h.slo F.sp)) (by have := F.kp; have := F.sp; positivity)

theorem far_hi : Hi (far b) F.v₀ := by
  rw [F.vzero]
  exact h1.div (l1.add (h.kl.div h.shi F.sp)) (by have := F.kp; have := F.sp; positivity)

def expense (F : Full) (x a v : ℝ) := (1+F.j*x/8)*(1-v)+a/8*v

theorem cost_hi {l u v : Fr} {x : ℝ} (pl : 0 < l.d) (hu : Hi u x) (hp : 0 < v.d)
    (ht : val v ≤ 1) :
    Hi (yCost ((b 0).hi.upper (b 1).hi) l u v) (expense F x (val l) (val v)) := by
  have hv := exact_val v hp
  have hj := F.up.trans_le F.ju
  have H : Hi ((b 0).hi.upper (b 1).hi) F.j :=
    (h.ah.weaken hj.le (min_le_left _ _)).best (h.eh.weaken hj.le (min_le_right _ _))
  have h₈ : Lo 8 8 := by simpa using Lo.nat 8
  have h₁ := (h1.add ((H.mul hu).div h₈ (by norm_num))).mul (h1.sub hv.1 ht)
  exact h₁.add (((exact_val l pl).2.div h₈ (by norm_num)).mul hv.2)

end Inside

theorem adjust {C A D B V : ℝ} (hc : 0 ≤ C) (ha : 0 < A) (hd : A ≤ D)
    (hb : A ≤ 8 * B) (h : C * B ≤ A ^ 3 * A) (hv : V = B + (D - A) / 8) :
    C * V ≤ D ^ 3 * D := by
  have hh : C ≤ 8*A^3 := by
    apply le_of_mul_le_mul_right _ ha
    linarith only [h,mul_le_mul_of_nonneg_left hb hc]
  have ht : C*V ≤ A^3*D := by
    rw [hv]
    linarith only [h,mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hd)]
  exact ht.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le hd 3) (ha.le.trans hd))

end Test

end
end SPR.N8.Vertical
