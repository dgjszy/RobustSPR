import SPR.N9.Diagonal.Tail

/-!
# Pairing off the other six factors without differentiation
-/

namespace SPR.N9.Diagonal.Layout

open Polynomial Bands Ratio Normal

noncomputable section

variable (L : Layout)


def slope (a b x : ℝ) := (x-b)/(x-a)

def net (x : ℝ) := L.tail x * slope L.r L.a x * slope 0 L.a x *
  slope 0 L.b x * slope 0 L.b x * slope L.s L.w x * slope L.h L.w x

private theorem pair {f : ℝ → ℝ} {x a b : ℝ} (hx : L.z < x) (ha : a < b) (hb : b < L.z)
    (h : 0 < f L.z ∧ f L.z < f x) :
    0 < f L.z * slope a b L.z ∧ f L.z * slope a b L.z < f x * slope a b x := by
  have hp : 0 < slope a b L.z := div_pos (sub_pos.mpr hb) (sub_pos.mpr (ha.trans hb))
  refine ⟨mul_pos h.1 hp,strict_prod h.2 ?_ h.1 hp⟩
  apply (div_lt_div_iff₀ (sub_pos.mpr (ha.trans hb)) (sub_pos.mpr (ha.trans (hb.trans hx)))).mpr
  linarith only [mul_pos (sub_pos.mpr ha) (sub_pos.mpr hx)]

theorem net_lt (t : Pin L.D 8 false) : L.net L.z < L.net t.t := by
  have ht : L.z < t.t := t.left 8 (by decide) (by decide)
  have h₀ := L.pair (f := L.tail) ht L.ra L.az ⟨L.tail_pos,L.tail_lt t⟩
  have h₁ := L.pair (f := fun x ↦ L.tail x * slope L.r L.a x) ht L.low.pos L.az h₀
  let f x := L.tail x * slope L.r L.a x * slope 0 L.a x
  have h₂ := L.pair (f := f) ht L.high.pos L.bz h₁
  let g x := f x * slope 0 L.b x
  have h₃ := L.pair (f := g) ht L.high.pos L.bz h₂
  let k x := g x * slope 0 L.b x
  have h₄ := L.pair (f := k) ht (L.sv.trans L.vw) L.wz h₃
  exact (L.pair (f := fun x ↦ k x * slope L.s L.w x) ht L.hw L.wz h₄).2

theorem weak_pos {x : ℝ} (hx : L.z ≤ x) : 0 < (L.D.P false).eval x := by
  rw [L.valid.weak_eval]
  have hr := sub_pos.mpr ((L.ra.trans L.az).trans_le hx)
  have hs := sub_pos.mpr (((L.sv.trans L.vw).trans L.wz).trans_le hx)
  have hh := sub_pos.mpr ((L.hw.trans L.wz).trans_le hx)
  have hl := sub_pos.mpr (L.lz.trans_le hx)
  exact mul_pos (L.valid.lead _) (mul_pos (mul_pos (mul_pos hr hs) hh) hl)

theorem read_net (x : ℝ) :
    L.B / (L.D.P false).coeff 4 * L.net x =
    (L.D.Q true false).eval x / ((L.D.P false).eval x * x^4) := by
  rw [L.left_square,L.valid.weak_eval]
  change _ = _ / ((L.D.P false).coeff 4*((x-L.r)*(x-L.s)*(x-L.h)*(x-L.l))*x^4)
  unfold net slope tail
  simp only [sub_zero,div_mul_div_comm,sq,show x^4 = (x*x)*(x*x) by ring]
  congr 1 <;> ac_rfl

end
end SPR.N9.Diagonal.Layout

