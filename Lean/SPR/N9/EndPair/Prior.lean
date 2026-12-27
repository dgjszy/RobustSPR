import SPR.N9.EndPair.Forms
import SPR.N9.EndPair.Jets
import SPR.N9.Terminal.Rate

/-!
# Thirteen factors before the two knots and the affine remainder
-/
namespace SPR.N9.EndPair
noncomputable section

open Polynomial Bands Normal SPR.General.RadiusBound SPR.N8.View

namespace Chart
variable (C : Chart)

open SecPair PairWidth Terminal

def Z (x : ℝ) := (C.q-x)⁻¹
def total := C.Z (C.earlyRoots 0)+
  (C.Z (C.earlyRoots 1)+
  (C.Z (C.earlyRoots 2)+
  (C.Z (C.earlyRoots 3)+
  (C.Z (C.earlyRoots 4)+
  (C.Z (C.earlyRoots 5)+
  (C.Z (C.earlyRoots 6)+
  (C.Z (C.earlyRoots 7)+
  (C.Z (C.earlyRoots 8)+
  (C.Z (C.earlyRoots 9)+
  (C.Z (C.earlyRoots 10)+
  (C.Z (C.earlyRoots 11)+
  (C.Z (C.earlyRoots 12)))))))))))))

theorem prior_eq : jet C.span C.prior =
    C.S (C.earlyRoots 0)*
    (C.S (C.earlyRoots 1)*
    (C.S (C.earlyRoots 2)*
    (C.S (C.earlyRoots 3)*
    (C.S (C.earlyRoots 4)*
    (C.S (C.earlyRoots 5)*
    (C.S (C.earlyRoots 6)*
    (C.S (C.earlyRoots 7)*
    (C.S (C.earlyRoots 8)*
    (C.S (C.earlyRoots 9)*
    (C.S (C.earlyRoots 10)*
    (C.S (C.earlyRoots 11)*
    (C.S (C.earlyRoots 12))))))))))))) := by
  unfold prior nodeProduct
  simp only [Fin.prod_univ_succ,Fin.prod_univ_zero,mul_one,map_mul,map_sub,jet_X,jet_C]
  rfl

theorem shift_rate (x : ℝ) (h : x < C.q) : Exact (C.S x) (C.Z x) := by
  unfold Exact S Z
  rw [Span.dot_shift,Span.val_shift,Span.high]
  exact (mul_inv_cancel₀ (sub_pos.mpr h).ne').symm

theorem one_rate (x : ℝ) (h : x < C.q) : Cost (C.S x) (C.Z x) :=
  ⟨sub_pos.mpr h,(C.shift_rate x h).le⟩

theorem early_rate (i : Fin 13) : Exact (C.S (C.earlyRoots i)) (C.Z (C.earlyRoots i)) :=
  C.shift_rate _ ((C.early i).trans C.pq)

theorem exact_prior : Exact (jet C.span C.prior) C.total := by
  rw [C.prior_eq]
  exact (C.early_rate 0).mul (
    (C.early_rate 1).mul (
    (C.early_rate 2).mul (
    (C.early_rate 3).mul (
    (C.early_rate 4).mul (
    (C.early_rate 5).mul (
    (C.early_rate 6).mul (
    (C.early_rate 7).mul (
    (C.early_rate 8).mul (
    (C.early_rate 9).mul (
    (C.early_rate 10).mul (
    (C.early_rate 11).mul (
    (C.early_rate 12)))))))))))))

theorem right_exact (x : ℝ) (h : C.q < x) : Exact (-C.S x) (C.Z x) := by
  unfold Exact S Z
  rw [dot_neg,val_neg,Span.dot_shift,Span.val_shift,Span.high,neg_mul,show C.span.q = C.q from rfl,
    mul_inv_cancel₀ (sub_ne_zero.mpr h.ne)]

theorem right_cost (x : ℝ) (h : C.q < x) : Cost (-C.S x) (C.Z x) :=
  ⟨(C.span.finalFactor h).pos true,(C.right_exact x h).le⟩

theorem pFirstLast : C.first < C.q := C.firstN.trans (C.Nδ.trans C.δq)
theorem posq : 0 < C.q := C.pp.trans C.pq

theorem val_rem (i : Bool) : val C.remainder i =
    -(C.rem.coeff 0 + C.rem.coeff 1 * C.span.node i) := by
  rw [remainder,val_neg,(PairWidth.reads ..).1,C.affine_eval]

theorem dot_rem (i : Bool) : dot C.remainder i = -C.rem.coeff 1 := by
  rw [remainder,dot_neg,(PairWidth.reads ..).2]
  conv => lhs; rw [C.affine]
  simp

theorem neg_q : C.rem.eval C.q < 0 := C.rem_after le_rfl C.signq

def tilt := C.rem.coeff 1 / C.rem.eval C.q

theorem exact_L : Exact C.full
    (C.total+C.tilt+(C.Z C.first+C.Z C.last)) := by
  have h : Exact C.remainder C.tilt := by
    rw [Exact,C.dot_rem,remainder,val_neg,(PairWidth.reads ..).1,Span.high,tilt,neg_mul]
    exact congrArg Neg.neg (mul_div_cancel₀ _ C.neg_q.ne).symm
  have he : C.full = jet C.span C.prior*C.remainder*(C.S C.first*C.S C.last) := by
    rw [full,C.allRoots]
    simp only [map_mul,map_sub,jet_C,jet_X]
    unfold remainder S Span.shift
    ring
  rw [he]
  exact (C.exact_prior.mul h).mul ((C.shift_rate C.first C.pFirstLast).mul
    (C.shift_rate C.last C.lastQ))

end Chart

end
end SPR.N9.EndPair
