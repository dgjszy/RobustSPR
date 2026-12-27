import SPR.N9.Quartet.Reduction

/-!
# The second corner brings a strictly positive remainder
-/

namespace SPR.N9.Quartet

noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Five (Form)

namespace Remainder

variable {L : Frame} {I : Plot L} {P : Bridge I} (K : Remainder P)


def J (t : ℝ) := I.reduced t * (L.W.eval t * K.C t)

def amount := L.W.eval L.p * K.C L.p / (I.b L.p ^ 2 * I.Y L.p)

theorem right_product (t : ℝ) (hv : L.v < t) (hl : t < L.l) :
    L.density t * (I.G t * I.b t ^ 2 + K.J t) = L.Q.eval t := by
  have ha := I.apos (I.βv.trans hv) (hl.trans (L.lw.trans I.wW))
  apply mul_left_cancel₀ (sq_pos_of_pos ha).ne'
  rw [K.square,I.split hv hl,←I.reduce hv hl,J]
  ring

theorem amount_eq : K.J L.p = I.G L.p * I.b L.p ^ 2 * K.amount := by
  have hp := I.corepos L.pp (L.τy.trans L.yp).ne' L.pw.ne
  have hb := I.bp
  rw [I.split L.vp L.pl,J,amount]
  field_simp

theorem cp : 0 < K.C L.p := by
  obtain ⟨R⟩ := P.roots
  have h₁ := I.corepos L.pp (L.τy.trans L.yp).ne' L.pw.ne
  have h₂ := I.qp
  unfold Plot.q at h₂
  exact pos_of_mul_pos_right
    ((mul_pos (mul_pos (mul_pos h₂ (sq_pos_of_pos (sub_pos.mpr L.vp))) R.chord.cost)
      (mul_pos I.bp h₁)).trans (R.gain K)) (L.late L.vp).le

theorem amount_pos : 0 < K.amount :=
  div_pos (mul_pos (L.positive L.pp) K.cp)
    (mul_pos (sq_pos_of_pos I.bp) (I.corepos L.pp (L.τy.trans L.yp).ne' L.pw.ne))

theorem jp [L.Active] : 0 < K.J L.p := K.amount_eq.symm ▸
  mul_pos (mul_pos I.gp' (sq_pos_of_pos I.bp)) K.amount_pos

end Remainder

end
end SPR.N9.Quartet

