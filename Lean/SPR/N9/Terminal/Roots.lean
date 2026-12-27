import SPR.N9.Terminal.Windows

/-!
# A single ordered spectrum for both terminal tests
-/
namespace SPR.N9.Terminal
noncomputable section

open Polynomial Bands Ratio Shift

namespace Chart
variable (C : Chart)

open SPR.General.RadiusBound

def rootAt (j : Fin 16) := Classical.choose (C.root j)
theorem lower (j : Fin 16) : C.lowEnd j < C.rootAt j :=
  (Classical.choose_spec (C.root j)).1.1
theorem upper (j : Fin 16) : C.rootAt j < C.highEnd j :=
  (Classical.choose_spec (C.root j)).1.2
theorem vanishes (j : Fin 16) : C.L.eval (C.rootAt j) = 0 :=
  (Classical.choose_spec (C.root j)).2

theorem ordered : StrictMono C.rootAt := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  exact ((C.upper _).trans_le (C.separate i)).trans (C.lower _)

def earlyRoots (i : Fin 14) := C.rootAt i.castSucc.castSucc
def first := C.rootAt 14
def last := C.rootAt 15
def leadL := C.L.coeff 16
def prior := nodeProduct C.earlyRoots

theorem pFirst : C.p < C.first := C.lower 14
theorem firstN : C.first < C.N := C.upper 14
theorem δLast : C.δ < C.last := C.lower 15
theorem lastQ : C.last < C.q := C.upper 15

theorem early (i : Fin 14) : C.earlyRoots i < C.p := by
  exact (C.ordered.monotone (show i.castSucc.castSucc ≤ (13 : Fin 16) from by
    change i.val ≤ 13; omega)).trans_lt
    (C.upper 13)

theorem allRoots : C.L = Polynomial.C C.leadL *
    ((C.prior * (X-Polynomial.C C.first)) * (X-Polynomial.C C.last)) := by
  have h := Shift.factor C.ordered.injective C.bound C.vanishes
  unfold nodeProduct at h
  rw [Fin.prod_univ_castSucc,Fin.prod_univ_castSucc] at h
  exact h

theorem lead_ne : C.leadL ≠ 0 := by
  intro he
  have hv := C.sign0.ne
  rw [C.allRoots,he,map_zero,zero_mul,eval_zero] at hv
  exact hv rfl

end Chart

end
end SPR.N9.Terminal
