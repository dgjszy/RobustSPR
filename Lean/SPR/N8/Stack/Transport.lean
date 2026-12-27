import SPR.N8.Stack.LengthData
import SPR.N8.Stack.Return
import SPR.N8.Stack.Upper

/-!
# A common comparison for both late real points
-/

namespace SPR.N8.Stack

open Polynomial

noncomputable section

open Central Twin Middle Chord

namespace Model

variable {A : Central.Data} (B : Model A)

def condition (z u t : ℝ) :=
  B.χ u z * (1 + B.α * t) * B.ψ u A.u * B.ψ u A.v < B.ψ u 0 * B.ψ u A.d * B.χ u A.j

theorem sufficient {z u t : ℝ} (hu : A.x < u) (ht : B.X * t = u - A.x) (hp : 0 < t)
    (hn : A.N ≤ z) (hy : u < A.N) (hr : B.χ u z ^ 2 ≤ B.lateR u)
    (hh : B.rel u < B.price u) : B.condition z u t := by
  have he := B.paid hu ht hh
  have hc := B.χpos hu hy
  have hz := hc.trans_le (B.χle hu hy hn)
  have h₁ := B.ψpos hu (A.uv.trans A.vx)
  have h₂ := B.ψpos hu A.vx
  have h₃ := B.αp
  unfold condition
  apply lt_of_mul_lt_mul_right _ hc.le
  refine lt_of_le_of_lt ?_ he
  rw [show ∀ a b c d e : ℝ, a*b*c*d*e = a*e*b*c*d by intros; ring]
  apply mul_le_mul_of_nonneg_right _ h₂.le
  apply mul_le_mul_of_nonneg_right _ h₁.le
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [sq] at hr
  exact (mul_le_mul_of_nonneg_left (B.χle hu hy hn) hz.le).trans hr

theorem rewrite_condition {u t : ℝ} (ht : B.X * t = u - A.x) :
    B.condition B.last u t ↔
      Return.passes B.a B.b B.e B.α (B.X / (A.j - A.x)) (B.X / (B.last - A.x)) t := by
  have hj := (A.xy.trans A.yh).trans A.hj
  rw [condition,B.χeq (hj.trans_le B.jl) ht,B.χeq hj ht,B.ψeq (A.uv.trans A.vx) ht,
    B.ψeq A.vx ht,B.ψeq A.xp ht,B.ψeq A.dx ht,sub_zero]
  rw [show B.X/(A.x-A.d) = 1 from div_self B.Xp.ne',one_mul]
  change (1-_*t)*(1+B.α*t)*(1+B.b*t)*(1+B.a*t) <
    (1+B.e*t)*(1+t)*(1-_*t) ↔ _
  unfold Return.passes
  constructor <;> intro h <;> linarith only [h]

theorem pass : B.condition B.top A.y B.t := by
  rcases max_choice B.last (A.d+B.rad) with hr|hr
  · rw [top,hr,B.rewrite_condition B.xt]
    have hh := B.sufficient (A.xy.trans A.yh) B.xh' B.hp B.nl A.hN B.last_point B.at_h
    rw [B.rewrite_condition B.xh'] at hh
    have hj := (A.xy.trans A.yh).trans A.hj
    have hd := sub_pos.mpr hj
    have hv := div_pos B.Xp (sub_pos.mpr (hj.trans_le B.jl))
    have he := div_le_div_of_nonneg_left B.Xp.le hd (sub_le_sub_right B.jl A.x)
    have ht := B.χpos (A.xy.trans A.yh) B.hl
    rw [B.χeq (hj.trans_le B.jl) B.xh'] at ht
    exact Return.shorter B.ep B.eb (B.eb.trans B.ba) B.αp B.αt hv he B.tp B.th ht hh
  · exact B.sufficient A.xy B.xt B.tp (B.nl.trans B.lt') A.yN
      (B.real_point (A.yN.trans_le (B.nl.trans B.lt')) hr) B.at_y

end Model

end
end SPR.N8.Stack
