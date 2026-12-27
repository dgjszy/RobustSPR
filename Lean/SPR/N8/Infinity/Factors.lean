import SPR.N8.Infinity.Joint

/-!
# Grouping the two infinity cases before the scalar estimates

The four residual budgets in the common order are 1, 3, 5 and 3.
In particular the two low polynomials have the required affine and cubic
remainders. No nonvanishing degree-seven coefficient is assumed.
-/

namespace SPR.N8.Infinity

open Polynomial SPR.General SPR.General.RadiusBound View

noncomputable section

/-- Actual groups in the common order a, b, c, d, e, f, s, z. -/
def group (j i : Bool) : Finset (Fin 8) :=
  match j, i with
  | false, false => {0,5,6}
  | true, false => {1,2}
  | false, true => {4}
  | true, true => {3,7}

theorem groups_correct : ∀ (j i : Bool) (r : Fin 8),
    r ∈ group j i ↔ first r = j ∧ second r = i := by decide +kernel

variable {K : Box 8} {b : ℝ[X]} {p q : ℕ} (S : FiniteSystem K b .infinity p q)

include S

/-- In reverse order the original constant makes the seventh coefficient positive. -/
theorem reversed_top (j i : Bool) : 0 < (sheet K b true j i).coeff 7 := by
  have ha : (A K true j).natDegree ≤ 3 := by
    simpa only [A, od, ↓reduceIte] using od_degree true (end_degree K (!j)).2
  have he : (G b true * A K true j).natDegree ≤ 6 :=
    natDegree_mul_le.trans (Nat.add_le_add (cubics (seven S) true).1 ha)
  have ht : (T K true i).natDegree ≤ 4 := by
    rw [T,if_pos rfl,natDegree_neg]
    exact natDegree_reflect_le.trans (max_le le_rfl (end_degree K _).1)
  have hh : (B b true * T K true i).coeff 7 =
      (B b true).coeff 3 * (T K true i).coeff 4 :=
    coeff_mul_add_eq_of_natDegree_le (cubics (seven S) true).2 ht
  rw [sheet,coeff_add,coeff_eq_zero_of_natDegree_lt (he.trans_lt (by decide : 6 < 7)),
    zero_add,hh]
  have hp := evenEnd_at_zero_pos S.bands.stable (!i)
  rw [← coeff_zero_eq_eval_zero] at hp
  simp only [B,T,↓reduceIte,coeff_neg,coeff_reflect,revAt_le le_rfl,Nat.sub_self,
    neg_mul_neg]
  exact mul_pos (by simpa [coeff_evenAxis] using S.constant) hp

theorem nonzero (d j i : Bool) : sheet K b d j i ≠ 0 := by
  cases d
  · rw [direct]
    exact S.nonzero j i
  · intro he
    have hp := reversed_top S j i
    simp [he] at hp

/-- Joint deflation on the shared grid. The result applies also in the
case of a constant or a vanishing top coefficient of a remainder. -/
theorem factors (j i : Bool) :
    ∃ r : ℝ[X], sheet K b (turnGrid p) j i = contactSquares (point S) (group j i) * r ∧
      2*(group j i).card + r.natDegree ≤ 7 ∧ Ray r.natDegree r := by
  have h (n) (hn : n ∈ group j i) : 0 < point S n ∧
      (sheet K b (turnGrid p) j i).eval (point S n) = 0 := by
    obtain ⟨rfl,rfl⟩ := (groups_correct j i n).mp hn
    exact ⟨point_pos S n,zero S n⟩
  obtain ⟨r,he,hd,hp⟩ := deflate_contacts (ordered S).injective (group j i)
    (nonneg S (turnGrid p) j i) (nonzero S _ _ _) h
  exact ⟨r,he,hd.trans_le (degree K (seven S) _ _ _),hp⟩

/-- The common lower pair has only one affine and one cubic residual. -/
theorem low_pair :
    ∃ L R : ℝ[X],
      sheet K b (turnGrid p) false false = contactSquares (point S) {0,5,6} * L ∧
      sheet K b (turnGrid p) true false = contactSquares (point S) {1,2} * R ∧
      L.natDegree ≤ 1 ∧ R.natDegree ≤ 3 ∧ Ray L.natDegree L ∧ Ray R.natDegree R := by
  obtain ⟨L,hL,hl,ha⟩ := factors S false false
  obtain ⟨R,hR,hr,hb⟩ := factors S true false
  rw [show (group false false).card = 3 by decide] at hl
  rw [show (group true false).card = 2 by decide] at hr
  exact ⟨L,R,hL,hR,by omega,by omega,ha,hb⟩

end
end SPR.N8.Infinity
