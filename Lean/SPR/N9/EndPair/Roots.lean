import SPR.N9.EndPair.Windows
import SPR.N9.EndPair.Highest

/-!
# Divide by the fifteen physical zeros and leave an affine factor
-/
namespace SPR.N9.EndPair
noncomputable section

open Polynomial Bands Normal SPR.General.RadiusBound SPR.N8.View

namespace Chart
variable (C : Chart)

def rootAt (j : Fin 15) := Classical.choose (C.locate j)
theorem lower (j : Fin 15) : C.lowEnd j < C.rootAt j :=
  (Classical.choose_spec (C.locate j)).1.1
theorem upper (j : Fin 15) : C.rootAt j < C.highEnd j :=
  (Classical.choose_spec (C.locate j)).1.2
theorem vanishes (j : Fin 15) : C.Lp.eval (C.rootAt j) = 0 :=
  (Classical.choose_spec (C.locate j)).2

theorem ordered : StrictMono C.rootAt := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  exact ((C.upper _).trans_le (C.separate i)).trans (C.lower _)

def earlyRoots (i : Fin 13) := C.rootAt i.castSucc.castSucc
def first := C.rootAt 13
def last := C.rootAt 14
def prior := nodeProduct C.earlyRoots

theorem pFirst : C.p < C.first := C.lower 13
theorem firstN : C.first < C.N := C.upper 13
theorem δLast : C.δ < C.last := C.lower 14
theorem lastQ : C.last < C.q := C.upper 14
theorem early (i : Fin 13) : C.earlyRoots i < C.p := by
  exact (C.ordered.monotone (show i.castSucc.castSucc ≤ (12 : Fin 15) from by
    change i.val ≤ 12; omega)).trans_lt (C.upper 12)

theorem factor_exists : ∃ A : ℝ[X], C.Lp = nodeProduct C.rootAt * A :=
  nodeProduct_dvd C.ordered.injective C.vanishes

def rem := Classical.choose C.factor_exists

theorem rem_id : C.Lp = nodeProduct C.rootAt * C.rem :=
  Classical.choose_spec C.factor_exists

theorem linear : C.rem.natDegree ≤ 1 := Ratio.quotient_degree C.bound C.rem_id

theorem allRoots : C.Lp = (C.prior * (X-Polynomial.C C.first) *
    (X-Polynomial.C C.last)) * C.rem := by
  have h := C.rem_id
  unfold nodeProduct at h
  rw [Fin.prod_univ_castSucc,Fin.prod_univ_castSucc] at h
  exact h

theorem slope : C.Lp.coeff 16 = C.rem.coeff 1 := by
  have hd : (nodeProduct C.rootAt).natDegree = 15 := by
    rw [nodeProduct_degree,Fintype.card_fin]
  have hm := (nodeProduct_monic C.rootAt).coeff_natDegree
  rw [hd] at hm
  erw [C.rem_id,coeff_mul_add_eq_of_natDegree_le hd.le C.linear,hm,one_mul]

theorem affine : C.rem = Polynomial.C (C.rem.coeff 0) + Polynomial.C (C.rem.coeff 1)*X := by
  ext k
  rcases k with _|_|k
  · simp
  · simp
  rw [coeff_eq_zero_of_natDegree_lt (C.linear.trans_lt (by omega))]
  simp

end Chart

end
end SPR.N9.EndPair
