import SPR.N9.LongPair.Negative
import SPR.N9.LongPair.Windows
import SPR.N9.Residues.Prepend

/-!
# Seventeen factors of the physical comparison
-/
namespace SPR.N9.LongPair
noncomputable section

open Polynomial Bands Ratio Shift

namespace Chart
variable (C : Chart)

open SPR.General.RadiusBound

def rootAt (j : Fin 16) := Classical.choose (C.locate j)
theorem lower (j : Fin 16) : C.lowEnd j < C.rootAt j :=
  (Classical.choose_spec (C.locate j)).1.1
theorem upper (j : Fin 16) : C.rootAt j < C.highEnd j :=
  (Classical.choose_spec (C.locate j)).1.2
theorem vanishes (j : Fin 16) : C.Lp.eval (C.rootAt j) = 0 :=
  (Classical.choose_spec (C.locate j)).2

theorem ordered : StrictMono C.rootAt := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  exact ((C.upper _).trans_le (C.separate i)).trans (C.lower _)

def earlyRoots (i : Fin 13) := C.rootAt i.castSucc.castSucc.castSucc
def first := C.rootAt 13
def last := C.rootAt 14
def remote := C.rootAt 15
def negRoot := Classical.choose C.leftRoot
theorem neg_lt : C.negRoot < 0 := (Classical.choose_spec C.leftRoot).1
def leadL := C.Lp.coeff 17
def prior := nodeProduct C.earlyRoots

theorem pFirst : C.p < C.first := C.lower 13
theorem firstN : C.first < C.N := C.upper 13
theorem δLast : C.δ < C.last := C.lower 14
theorem lastQ : C.last < C.q := C.upper 14
theorem eremote : C.e < C.remote :=
  C.lower 15

theorem early (i : Fin 13) : C.earlyRoots i < C.p := by
  exact (C.ordered.monotone (show i.castSucc.castSucc.castSucc ≤ (12 : Fin 16) from by
    change i.val ≤ 12; omega)).trans_lt (C.upper 12)

theorem allRoots : C.Lp = Polynomial.C C.leadL *
    ((X-Polynomial.C C.negRoot) *
      (((C.prior * (X-Polynomial.C C.first)) * (X-Polynomial.C C.last)) *
        (X-Polynomial.C C.remote))) := by
  have h₀ : C.negRoot < C.rootAt 0 :=
    C.neg_lt.trans (C.origin.trans (C.lower 0))
  have ho : StrictMono (Fin.cons C.negRoot C.rootAt : Fin (16+1) → ℝ) := by
    intro i j
    induction i using Fin.cases <;> induction j using Fin.cases
    · exact fun h => False.elim (lt_irrefl _ h)
    · intro _
      simpa using h₀.trans_le (C.ordered.monotone (Fin.zero_le _))
    · exact fun h => False.elim (not_lt_of_ge (Fin.zero_le _) h)
    · intro hij
      simpa using C.ordered (Fin.succ_lt_succ_iff.mp hij)
  have hz : ∀ i : Fin (16+1), C.Lp.eval ((Fin.cons C.negRoot C.rootAt :
      Fin (16+1) → ℝ) i) = 0 := by
    intro i
    induction i using Fin.cases with
    | zero => exact (Classical.choose_spec C.leftRoot).2
    | succ i => rw [Fin.cons_succ]; exact C.vanishes i
  have h := Shift.factor ho.injective C.bound hz
  rw [Residues.cons_product] at h
  unfold nodeProduct at h
  rw [Fin.prod_univ_castSucc,Fin.prod_univ_castSucc,Fin.prod_univ_castSucc] at h
  exact h

end Chart

end
end SPR.N9.LongPair
