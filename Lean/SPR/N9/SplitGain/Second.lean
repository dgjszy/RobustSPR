import SPR.N9.SplitGain.Combined

/-!
# Exact fee at the second mark of a 123 prefix
-/

namespace SPR.N9.SplitGain

noncomputable section

open Polynomial Bands Ratio Normal

namespace Frame

variable (L : Frame)


variable (b : Pin L.D 2 true)

theorem πb : L.π < b.t := b.after false true 1 (by decide) (by decide)
theorem bs : b.t < L.s := b.right 3 (by decide) (by decide)
theorem cb : L.c < b.t := L.cπ.trans (L.πb b)
theorem ξb : L.ξ < b.t := L.ξπ.trans (L.πb b)
theorem ab : L.a < b.t := L.ac.trans (L.cb b)
theorem rb : L.r < b.t := L.ra.trans (L.ab b)
theorem bu : b.t < L.u := (L.bs b).trans L.su
theorem bv : b.t < L.v := (L.bu b).trans L.uv
theorem bk : b.t < L.k := (L.bv b).trans L.vk
theorem bh : b.t < L.h := (L.bv b).trans L.vh
theorem bd : b.t < L.d := (L.bv b).trans L.vd
theorem bA : b.t < L.A := (L.bu b).trans (L.ui.trans L.iA)

def fee : ℝ := (b.t - L.r) / b.t * (L.s - b.t) * L.J b.t * L.Λ b.t

theorem fee_pos : 0 < L.fee b :=
  mul_pos (mul_pos (mul_pos (div_pos (sub_pos.mpr (L.rb b)) b.pos)
    (sub_pos.mpr (L.bs b))) (L.J_pos (L.bd b))) (L.Λ_pos (L.bk b))

theorem second_fee :
    L.Y * (L.A - b.t) * (b.t - L.c) * (b.t - L.ξ) <
      L.fee b * ((b.t - L.ρ) * (b.t - L.π)) := by
  have h₀ := b.zero true true (by decide) (by decide)
  rw [L.sheet,L.weakX,L.weakC,L.readF₁,L.readH₁,← neg_sub L.s,← neg_sub L.z,
    ← neg_sub L.A] at h₀
  simp only [neg_mul,mul_neg,neg_neg] at h₀
  rw [neg_add_eq_sub] at h₀
  have he := sub_eq_zero.mp h₀
  apply lt_of_lt_of_eq (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_right (div_lt_div_of_pos_left (div_pos L.θp L.κp)
      (L.R_pos (L.bh b)) (L.R_mono (L.bv b) L.vh))
      (sub_pos.mpr (L.bA b))) (sub_pos.mpr (L.cb b))) (sub_pos.mpr (L.ξb b)))
  have hp := b.pos
  have hd := sub_pos.mpr (L.bd b)
  have hj := sub_pos.mpr ((L.bh b).trans L.hj)
  have hz := sub_pos.mpr ((L.bh b).trans (L.hj.trans L.jz))
  have hN := sub_pos.mpr ((L.bh b).trans L.hN)
  have hn := sub_pos.mpr ((L.bh b).trans (L.hN.trans L.Nn))
  have hw := sub_pos.mpr ((L.bh b).trans (L.hN.trans (L.Nn.trans L.nW₄)))
  have hl := sub_pos.mpr ((L.bh b).trans (L.hj.trans L.jl))
  have hk := sub_pos.mpr (L.bk b)
  have hκ := L.κp
  rw [R,fee,J,Λ]
  field_simp
  convert he using 1 <;> simp only [sub_eq_add_neg] <;> ac_rfl

end Frame

end
end SPR.N9.SplitGain

