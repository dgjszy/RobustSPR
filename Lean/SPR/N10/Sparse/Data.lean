import SPR.General.Pole.Obstruction
import SPR.General.Interlacing

/-!
# An integer monic decic box on five powers

The squared-frequency scales are separated by 10^12. Frozen coefficients
are shared verbatim by the endpoint lists, including the monic term.
-/

namespace SPR.N10.Sparse

open Polynomial General General.RadiusBound

noncomputable section

/-- Only powers 0, 1, 4, 5 and 8 use the upper/lower switch. -/
def endpoints (u v : Bool) : Fin 11 → ℝ :=
  let mid : ℝ := 4111058885195 * 10^27
  let high : ℝ := 657769411148 * 10^29
  ![if u then 1052389948235 * 10^30 else 4111058823529 * 10^25,
    if v then 2862612068894 * 10^32 else 1893968911059 * 10^31,
    1118208 * 10^36, 1894375905882 * 10^31,
    if u then high else mid, if v then high else mid,
    6966317301038 * 10^16, 4126173010381 * 10^15,
    if u then 3887231830551 * 10^3 else 5280590431516 * 10^2, 15114186851210, 1]

theorem ordered (u v : Bool) (i : Fin 11) :
    endpoints false false i ≤ endpoints u v i ∧ endpoints u v i ≤ endpoints true true i := by
  cases u <;> cases v <;> fin_cases i <;> simp [endpoints] <;> norm_num

/-- Each of the five intervals varies independently of the others. -/
def box : Box 10 where
  lower i := endpoints false false i.castSucc
  upper i := endpoints true true i.castSucc
  ordered i := (ordered true true i.castSucc).1

/-- The exact set of moving powers. -/
def moving : Finset (Fin 10) := {0, 1, 4, 5, 8}

private theorem widths (i : Fin 11) :
    endpoints false false i < endpoints true true i ↔
      (i : ℕ) = 0 ∨ (i : ℕ) = 1 ∨ (i : ℕ) = 4 ∨ (i : ℕ) = 5 ∨ (i : ℕ) = 8 := by
  fin_cases i <;> simp [endpoints] <;> norm_num

theorem support (i : Fin 10) : box.lower i < box.upper i ↔ i ∈ moving := by
  change endpoints false false i.castSucc < endpoints true true i.castSucc ↔ _
  rw [widths]
  fin_cases i <;> decide

theorem bounds {a : ℝ[X]} (ha : box.Contains a) (i : Fin 11) :
    endpoints false false i ≤ a.coeff i ∧ a.coeff i ≤ endpoints true true i := by
  induction i using Fin.lastCases with
  | last =>
    have hc : a.coeff 10 = 1 := by rw [← ha.2.1, coeff_natDegree, ha.1.leadingCoeff]
    change 1 ≤ a.coeff 10 ∧ a.coeff 10 ≤ 1
    simp [hc]
  | cast j => exact ha.2.2 j

/-- Physical coefficient vector through degree ten. -/
def vec (a : ℝ[X]) (i : Fin 11) : ℝ := a.coeff i

theorem member (u v : Bool) : ∃ a, box.Contains a ∧ vec a = endpoints u v := by
  let a := monicPoly (n := 10) (fun i ↦ endpoints u v i.castSucc)
  have ha : box.Contains a := box.contains_monicPoly _ (fun i ↦ ordered u v i.castSucc)
  refine ⟨a, ha, ?_⟩
  funext i
  induction i using Fin.lastCases with
  | last =>
    change a.coeff 10 = 1
    rw [← ha.2.1, coeff_natDegree, ha.1.leadingCoeff]
  | cast i => exact coeff_monicPoly (fun j : Fin 10 ↦ endpoints u v j.castSucc) i

/-- Even block in squared frequency. -/
def realPart (c : Fin 11 → ℝ) (t : ℝ) : ℝ :=
  c 0 - c 2*t + c 4*t^2 - c 6*t^3 + c 8*t^4 - c 10*t^5

/-- Odd block after removing the frequency. -/
def imagPart (c : Fin 11 → ℝ) (t : ℝ) : ℝ :=
  c 1 - c 3*t + c 5*t^2 - c 7*t^3 + c 9*t^4

theorem eval_even {a : ℝ[X]} (ha : a.natDegree ≤ 10) (t : ℝ) :
    (evenAxis a).eval t = realPart (vec a) t := by
  have hd : (evenAxis a).natDegree < 6 := Nat.lt_succ_of_le (evenAxis_degree_le ha)
  rw [eval_eq_sum_range' hd]
  norm_num [Finset.sum_range_succ, coeff_evenAxis, realPart, vec]
  ring

theorem eval_odd {a : ℝ[X]} (ha : a.natDegree ≤ 10) (t : ℝ) :
    (oddAxis a).eval t = imagPart (vec a) t := by
  have hd : (oddAxis a).natDegree < 5 := Nat.lt_succ_of_le (oddAxis_degree_le ha)
  rw [eval_eq_sum_range' hd]
  norm_num [Finset.sum_range_succ, coeff_oddAxis, imagPart, vec]
  ring

end
end SPR.N10.Sparse
