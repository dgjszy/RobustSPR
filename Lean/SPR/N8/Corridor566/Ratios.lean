import SPR.N8.Corridor566.Distances
import SPR.N8.Corridor566.Widths

/-!
# Normalizing both lower contact equations at zero
-/

namespace SPR.N8.Corridor566

noncomputable section

/-- Fraction of the distance remaining at t. -/
def z (t y : ℝ) := (y-t)/y

theorem z_pos {t y : ℝ} (ht : 0 ≤ t) (hy : t < y) : 0 < z t y :=
  div_pos (sub_pos.mpr hy) (ht.trans_lt hy)

theorem z_lt {t y v : ℝ} (ht : 0 < t) (hy : 0 < y) (hv : y < v) : z t y < z t v := by
  rw [z, z, div_lt_div_iff₀ hy (hy.trans hv)]
  linarith only [mul_pos ht (sub_pos.mpr hv)]

theorem z_one {t y : ℝ} (ht : 0 < t) (hy : 0 < y) : z t y < 1 :=
  (div_lt_one hy).mpr (sub_lt_self _ ht)

namespace Scene

variable (D : Scene)

def μ := D.r*D.s / (D.c*D.η)
def advance (t : ℝ) := ((D.α+t)*D.τ)/((D.τ+t)*D.α)
def late (t : ℝ) := z t D.h * z t D.Y * z t D.l * z t D.O
def before (t : ℝ) := (t-D.r)*(t-D.s) * D.advance t * D.late t
def norm (t : ℝ) := (D.τ+t)*D.g*D.d*D.j*D.k*D.n

theorem μp : 0 < D.μ := div_pos (mul_pos D.rp D.sp) (mul_pos D.cp D.ep)

theorem advance_gt {t : ℝ} (ht : 0 < t) : 1 < D.advance t := by
  rw [advance, one_lt_div (mul_pos (add_pos D.τp ht) D.αp)]
  linarith only [mul_pos ht (sub_pos.mpr D.ατ)]

theorem norm_pos {t : ℝ} (ht : 0 ≤ t) : 0 < D.norm t :=
  mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (add_pos_of_pos_of_nonneg D.τp ht)
    D.gp) D.dp) D.jp') D.kp) D.np

theorem late_pos {t : ℝ} (ht : 0 ≤ t) (hx : t ≤ D.x) : 0 < D.late t :=
  mul_pos (mul_pos (mul_pos (z_pos ht (hx.trans_lt D.xh))
    (z_pos ht (hx.trans_lt D.xY))) (z_pos ht (hx.trans_lt D.xl)))
    (z_pos ht (hx.trans_lt D.xO))

namespace Valid

variable {D : Scene} (V : D.Valid)
include V

theorem amplitude :
    D.α*D.h*D.l*D.i*D.Y*D.O = D.τ*D.g*D.d*D.j*D.k*D.n/D.μ := by
  rw [μ, div_div_eq_mul_div, eq_div_iff (mul_pos D.rp D.sp).ne']
  have h := V.start
  unfold S X f T h₀ at h
  linarith only [h]

theorem coefficient {t : ℝ} (ht : 0 ≤ t) :
    D.norm t / D.μ * D.advance t = (D.α+t)*D.h*D.l*D.i*D.Y*D.O := by
  have ha := D.αp
  have hb := add_pos_of_pos_of_nonneg D.τp ht
  have hc := D.μp
  apply mul_left_cancel₀ ha.ne'
  rw [show D.α*((D.α+t)*D.h*D.l*D.i*D.Y*D.O) =
    (D.α+t)*(D.α*D.h*D.l*D.i*D.Y*D.O) by ring, V.amplitude, norm, advance]
  field_simp

end Valid
end Scene

end
end SPR.N8.Corridor566
