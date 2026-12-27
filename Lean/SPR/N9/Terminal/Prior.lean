import SPR.N9.Terminal.WeakJets
import SPR.N9.Terminal.Rate

/-!
# The first fourteen factors retained without changing any root
-/
namespace SPR.N9.Terminal
noncomputable section

open Polynomial Bands Ratio Shift

namespace Chart
variable (C : Chart)

open SecPair PairWidth

open SPR.General.RadiusBound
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
  (C.Z (C.earlyRoots 12)+
  (C.Z (C.earlyRoots 13))))))))))))))

theorem prior_eq : jet C.B C.prior =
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
    (C.S (C.earlyRoots 12)*
    (C.S (C.earlyRoots 13)))))))))))))) := by
  unfold prior nodeProduct
  simp only [Fin.prod_univ_succ,Fin.prod_univ_zero,mul_one,map_mul,map_sub,jet_X,jet_C]
  rfl

theorem shift_rate (x : ℝ) (h : x < C.q) : Exact (C.S x) (C.Z x) := by
  unfold Exact S Z
  rw [Span.dot_shift,Span.val_shift,Span.high]
  exact (mul_inv_cancel₀ (sub_pos.mpr h).ne').symm

theorem one_rate (x : ℝ) (h : x < C.q) : Cost (C.S x) (C.Z x) :=
  ⟨sub_pos.mpr h,(C.shift_rate x h).le⟩

theorem early_rate (i : Fin 14) : Exact (C.S (C.earlyRoots i)) (C.Z (C.earlyRoots i)) :=
  C.shift_rate _ ((C.early i).trans C.pq)

theorem exact_prior : Exact (jet C.B C.prior) C.total := by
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
    (C.early_rate 12).mul (
    (C.early_rate 13))))))))))))))

end Chart

end
end SPR.N9.Terminal
