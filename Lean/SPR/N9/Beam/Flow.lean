import SPR.N9.Beam.Four
import SPR.N9.Beam.DriftWidth
import SPR.N9.Beam.Mix

/-!
# Both summands of the same cross-corner difference at the later third contact
-/

namespace SPR.N9.Beam

noncomputable section

open SplitGain Normal

namespace View

variable (P : View)


open Polynomial Filter Topology

def even (t : ℝ) := P.L.X.eval t * P.L.E.eval t
def odd (t : ℝ) := -(t * P.L.C.eval t) * P.L.W.eval t
def whole (t : ℝ) := P.L.P.eval t
def up (τ : ℝ) := (1 + τ * P.z) *
    ((1 - P.z) * P.loss P.b * P.cost P.w * P.cost P.y) ^ 2
def direction (τ : ℝ) := τ + 2 * (-1 + -P.k P.b + P.r P.w + P.r P.y)
def ev := (1 + P.e * P.z) * (P.loss P.L.r * P.loss P.L.s * P.cost P.L.h * P.cost P.L.l)
    * P.amount false
def eu := P.e + (-P.k P.L.r + -P.k P.L.s + P.r P.L.h + P.r P.L.l) + P.debt false
def ov := (P.loss P.L.c * P.cost P.L.d * P.cost P.L.j * P.cost P.L.z) * P.amount true
def ou := -P.k P.L.c + P.r P.L.d + P.r P.L.j + P.r P.L.z + P.debt true

theorem even_pos : 0 < P.even P.L.v :=
  mul_pos (show 0 < P.L.X.eval P.L.v from P.L.high.sign false)
    (P.L.ok.pos _ _ P.L.vp)
theorem odd_pos : 0 < P.odd P.L.v :=
  mul_pos (neg_pos.mpr (mul_neg_of_pos_of_neg P.L.vp (show P.L.C.eval P.L.v < 0 from
    P.L.high.sign true))) (P.L.ok.pos _ _ P.L.vp)

theorem sheet (t : ℝ) : P.whole t - (P.even t + P.odd t) = P.L.Q.eval t := by
  simp only [whole,even,odd,Frame.P,Frame.Q,Frame.X,Frame.C,Frame.E,Frame.W,
    Data.W,Data.Q,eval_mul,eval_sub,eval_add,eval_X]
  ring

theorem fo : P.whole P.L.v = P.even P.L.v + P.odd P.L.v :=
  sub_eq_zero.mp ((P.sheet _).trans (P.L.high.zero false true (by decide) (by decide)))

theorem so : P.whole P.L.u = P.even P.L.u + P.odd P.L.u :=
  sub_eq_zero.mp ((P.sheet _).trans (P.L.low.zero false true (by decide) (by decide)))

theorem weak :
    IsLocalMin (fun t => P.whole t - (P.even t + P.odd t)) P.L.v := by
  filter_upwards [lt_mem_nhds P.L.vp] with t ht
  rw [P.fo,sub_self,P.sheet]
  exact (P.L.ok.sheet false true).nonneg t (le_of_lt ht)

theorem flow : ∃ τ, 0 ≤ τ ∧ τ ≤ P.e ∧ Jet P.drift 9 P.whole (P.up τ) (P.direction τ) := by
  obtain ⟨k,d,hk,hd,hf⟩ := P.four
  have hh : 0 < P.whole P.L.v := P.fo.symm ▸ add_pos P.even_pos P.odd_pos
  rw [whole,hf] at hh
  obtain ⟨τ,hτ,ht,hjet⟩ := P.affine hk hd (pos_of_mul_pos_left hh (sq_nonneg _))
  refine ⟨τ,hτ,ht,?_⟩
  have hj := hjet.mul ((((P.driftLow P.av).mul (P.driftLow P.bv)).mul
    (P.driftLine P.vw.ne')).mul (P.driftLine P.vy.ne')).power
  have he : P.loss P.L.a = 1 - P.z := by rw [loss,P.ka,one_mul]
  rw [he,P.ka] at hj
  have he' : P.whole = fun t => (k * t + d) *
        ((t - P.L.a) * (t - P.b) * (t - P.w) * (t - P.y)) ^ 2 := funext hf
  rw [he']
  exact hj

end View

end
end SPR.N9.Beam

