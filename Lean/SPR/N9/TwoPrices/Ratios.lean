import SPR.N9.TwoPrices.Surplus

/-!
# Exact propagation of both factorizations from the later inner pin
-/
namespace SPR.N9.TwoPrices
noncomputable section

open Polynomial Interval SPR.N8 Fourth Middle Filter

open Relocate
namespace Band
variable (C : Layout)

def grow (x t : ℝ) := 1+(t-C.v)*left x C.v
def fall (x t : ℝ) := 1-(t-C.v)*right x C.v

theorem grow_eq {x : ℝ} (hx : x < C.v) (t : ℝ) :
    grow C x t * (C.v-x) = t-x := by
  have hp := sub_pos.mpr hx
  unfold grow left
  field_simp
  ring

theorem fall_eq {x : ℝ} (hx : C.v < x) (t : ℝ) :
    fall C x t * (C.v-x) = t-x := by
  have hp := sub_pos.mpr hx
  unfold fall right
  rw [show C.v-x = -(x-C.v) by ring]
  field_simp
  ring

def fac (t : ℝ) :=
  grow C C.a t * grow C C.b t * fall C C.p t * fall C C.q t

def frame (t : ℝ) :=
  grow C C.r t * grow C C.s t * fall C C.h t * fall C C.l t

theorem same_square (t : ℝ) :
    (C.sheet false true).eval t = (C.sheet false true).eval C.v * (fac C t)^2 := by
  have he : Vertical.line (source C).layout t =
      Vertical.line (source C).layout C.v * fac C t := by
    change (C.a-t)*(C.b-t)*(C.p-t)*(C.q-t) =
      (C.a-C.v)*(C.b-C.v)*(C.p-C.v)*(C.q-C.v)*fac C t
    have aux {g x : ℝ} (h : g*(C.v-x) = t-x) : x-t = (x-C.v)*g := by linarith only [h]
    rw [aux (grow_eq C (av C) t),aux (grow_eq C (bv C) t),aux (fall_eq C (vp C) t),
      aux (fall_eq C (vq C) t),fac]
    ring
  change (source C).big.eval t = (source C).big.eval C.v * (fac C t)^2
  rw [(source C).square,(source C).square,he,mul_pow,mul_assoc]

theorem same_weak (t : ℝ) : C.Xw.eval t = C.Xw.eval C.v * frame C t := by
  rw [C.high,C.high,frame]
  have hs := C.su.trans C.uv
  rw [← grow_eq C (C.ra.trans (av C)) t,← grow_eq C hs t,← fall_eq C (vh C) t,
    ← fall_eq C ((vq C).trans C.ql) t]
  ring

theorem transfer (t : ℝ) :
    (C.sheet false true).eval t =
      C.Xw.eval C.v * (C.W true C.v * (fac C t)^2) := by
  rw [same_square,C.up_four.1,mul_assoc]

end Band

end
end SPR.N9.TwoPrices
