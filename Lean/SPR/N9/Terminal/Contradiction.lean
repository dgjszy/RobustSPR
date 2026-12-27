import SPR.N9.Terminal.Allocate
import SPR.N9.Terminal.Scale

/-!
# The quadratic remaining after the same fourteen roots
-/
namespace SPR.N9.Terminal
noncomputable section

open Polynomial Bands Ratio Shift

namespace Chart
variable (C : Chart)

open SecPair PairWidth Frame

def loss := (-C.S C.l)*const C.scale

theorem decline : Down C.loss ∧ val C.loss true < val C.loss false := by
  have h := C.B.finalFactor C.ql
  have k := Down.constant C.scale_pos
  exact ⟨h.mul k,h.strict_mul k (C.B.finalStrict C.l)⟩

theorem restore :
    C.S C.δ * (C.loss*C.head)*C.pack.det =
      const C.leadL * (C.S C.first*C.S C.last) * jet C.B C.prior := by
  calc
    _ = C.full := by
      rw [C.tension,C.determinant,evenW,C.jetX,topF,C.jetF]
      unfold loss head scale
      rw [const_mul,const_mul,const_mul]
      change _ = _*(const (C.focus true)*(C.evenCore*C.S C.δ))*_
      ring
    _ = _ := by rw [C.by_roots]; ring

include C in
/-- No layout with the nine designated pin types exists. -/
theorem impossible : False := by
  obtain ⟨G,hg,hs,he⟩ := C.pairing.strictly C.decline.1 C.decline.2
  have eq : G*jet C.B C.prior = C.loss*C.head*C.pack.Q := by
    rw [he,mul_assoc]
  exact C.pack.impossible C.pairing.nonzero hg hs eq C.restore

end Chart

end
end SPR.N9.Terminal
