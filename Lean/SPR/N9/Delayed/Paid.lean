import SPR.N9.Delayed.Shares

/-!
# The full odd quartic is paid without moving its zeros
-/
namespace SPR.N9.Delayed
noncomputable section

open SecPair PairWidth Terminal

namespace Chart
variable (C : Chart)

def basis := C.head*(C.S C.ρ*C.S C.π*C.S C.Y*C.S C.i*C.B.X^4)

theorem forBasis : Paired C.basis (jet C.B C.prior) := by
  have h := (C.allocate 0 0 le_rfl).mul (
    (C.allocate 1 0 C.αpos.le).mul (
    (C.allocate 2 0 (C.αpos.trans C.αz).le).mul (
    (C.allocate 3 C.r C.ra.le).mul (
    (C.allocate 4 C.ρ C.ρη.le).mul (
    (C.allocate 5 C.ρ (C.ρη.trans C.ηb).le).mul (
    (C.allocate 6 0 (C.αpos.trans (C.αz.trans (C.zr.trans (C.ra.trans
      (C.aρ.trans (C.ρη.trans (C.ηb.trans C.bw))))))).le).mul (
    (C.allocate 7 C.π le_rfl).mul (
    (C.allocate 8 C.π C.πK.le).mul (
    (C.allocate 9 C.s (C.sK.trans C.Kv).le).mul (
    (C.allocate 10 C.i (C.iK.trans (C.Kv.trans (C.vd.trans C.dx))).le).mul (
    (C.allocate 11 C.Y le_rfl).mul (
    (C.allocate 12 C.h C.hn.le).mul (
    (C.allocate 13 C.γ (C.γn.trans C.ny).le))))))))))))))
  have hz : C.S 0 = C.B.X := by simp [S,Span.shift]
  rw [hz] at h
  rw [C.prior_eq]
  convert h using 1
  unfold basis head evenCore
  ring

theorem forD : Paired (C.head*Reprice.coverD C.pack) (jet C.B C.prior) := by
  obtain ⟨F,hf,h⟩ := C.forBasis.pay
  have hm := C.normal false
  have hd := scaledDown (B := C.B) C.zp hm.coeff hm.degree hm.pos
  refine ⟨C.forBasis.nonzero,_,hd.mul hf,?_⟩
  rw [mul_assoc,h,basis]
  have he : C.B.X*C.B.X⁻¹ = 1 := C.pack.Xi
  change _ = C.head*(C.S C.ρ*C.S C.π*C.S C.Y*C.S C.i*jet C.B (C.normWidth false))
  calc
    _ = (C.B.X*C.B.X⁻¹)^4 *
        (C.head*(C.S C.ρ*C.S C.π*C.S C.Y*C.S C.i*jet C.B (C.normWidth false))) := by ring
    _ = _ := by rw [he,one_pow,one_mul]

end Chart

end
end SPR.N9.Delayed
