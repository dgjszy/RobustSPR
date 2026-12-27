import SPR.N9.LongPair.Allocate
import SPR.N9.LongPair.Scale

/-!
# A strictly decreasing factor supplied by the negative root
-/
namespace SPR.N9.LongPair
noncomputable section

open Polynomial Bands Ratio Shift

namespace Chart
variable (C : Chart)

open SecPair PairWidth

def amount := C.move.k*C.scale
def loss := (C.S C.negRoot)⁻¹*const C.amount
def numerator := (-C.S C.l)*const C.amount*C.head*(-C.S C.farPole)
def paid := C.others*(-C.S C.W)

theorem extra : Terminal.Paired (-C.S C.farPole) (-C.S C.W) := by
  rcases C.move.wo.eq_or_lt with h|h
  · unfold farPole
    rw [h]
    exact ⟨fun i => ((C.span.finalFactor C.qW).pos i).ne',1,by
      simpa only [const_one] using Down.constant (show (0:ℝ) < 1 from one_pos),one_mul _⟩
  exact far_pair C.span C.move.pw h

theorem negp : C.negRoot < C.p := C.neg_lt.trans C.zp

theorem decline : Down C.loss ∧ val C.loss true < val C.loss false := by
  have h := C.span.pole C.negp
  have k := Down.constant (mul_pos C.move.pos C.scale_pos)
  exact ⟨h.mul k,h.strict_mul k (C.span.pole_strict C.negp)⟩

theorem restore :
    C.S C.δ * C.numerator*C.pack.det =
      const C.leadL * (C.S C.first*C.S C.last) * C.paid := by
  calc
    _ = C.full*(-C.S C.W) := by
      rw [C.tension,C.determinant,evenW,C.jetX]
      unfold numerator head amount scale frontF
      rw [const_mul,const_mul,const_mul,const_mul,const_mul]
      ring
    _ = _ := by rw [C.by_roots,paid]; ring

theorem nonzero (b : Bool) : val C.paid b ≠ 0 := by
  rw [paid,val_mul]
  refine mul_ne_zero ?_ (C.extra.nonzero b)
  have h := C.complete.nonzero b
  rw [val_mul] at h
  rw [others,val_mul,val_mul]
  exact mul_ne_zero (mul_ne_zero (left_ne_zero_of_mul h) (C.span.away C.negp b).ne')
    (right_ne_zero_of_mul h)

include C in
/-- The comparison and both original contacts cannot coexist. -/
theorem impossible : False := by
  obtain ⟨G,hg,hs,he⟩ := (C.complete.mul C.extra).strictly C.decline.1 C.decline.2
  have eq : G*C.paid = C.numerator*C.pack.Q := by
    calc
      _ = G * (jet C.span C.prior * (-C.S C.remote)*(-C.S C.W)) * C.S C.negRoot := by
        unfold paid others
        ring
      _ = (C.S C.negRoot * (C.S C.negRoot)⁻¹) * (C.numerator*C.pack.Q) := by
        rw [he]
        unfold loss numerator
        ring
      _ = _ := by rw [C.span.inverse C.negp,one_mul]
  exact C.pack.impossible C.nonzero hg hs eq C.restore

end Chart

end
end SPR.N9.LongPair
