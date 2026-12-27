import SPR.N8.Reverse567.Pattern

/-!
# The two common weak scales
-/

namespace SPR.N8.Reverse567

open Polynomial

noncomputable section

open General General.RadiusBound Middle View

variable {K : Box 8} {W : Witness K}
  {z a b u v x y p q : Fin W.chart.rows}
  (R : W.Regular) (h : Pattern W.chart W.left W.right z a b u v x y p q)

def scale (W : Witness K) :=
  (ev true (evenAxis W.poly)).leadingCoeff * (View.E K true false).leadingCoeff

theorem amplitudes :
    let A := place R h
    let P := ev true (evenAxis W.poly)
    0 < P.leadingCoeff ∧ 0 < scale W ∧
    (∀ e, (View.spectrum K W.poly true false e).coeff 8 = scale W) ∧
      ∀ z, P.eval z = P.leadingCoeff * A.X z := by
  let P := ev true (evenAxis W.poly)
  have hs : startLoss W.chart true = 0 := by simp [startLoss,h.2.1]
  have hp : 0 < P.eval 0 := W.positive_at_start _ hs
  have hn : P ≠ 0 := by intro he; simp [he] at hp
  obtain ⟨h₁,h₂⟩ := (R.four true).top hp (R.root_pos _ _)
  obtain ⟨h₃,h₄⟩ := (W.even_four true false).top (E_zero W.stable _ _) (W.band_pos _ _ _)
  refine ⟨h₁,mul_pos h₁ h₃,fun e => ?_,fun z => ?_⟩
  · rw [W.spectrum_top,h₂,h₄]
    rfl
  · rw [(R.four true).factor hn]
    simp only [Layout.X,place,mul_assoc]

theorem oddAmplitude :
    let A := place R h
    ∃ k : ℝ, 0 < k ∧ ∀ z, z * (od true (oddAxis W.poly)).eval z = k * A.T z := by
  let A := place R h
  let Q := od true (oddAxis W.poly)
  have qt := W.weak_odd true z
  rw [h.2.2.1] at qt
  change 0 < Q.eval A.z at qt
  have hq : Q ≠ 0 := by intro hz; simp [hz] at qt
  have he (z : ℝ) : z*Q.eval z = -Q.leadingCoeff*A.T z := by
    let f : Fin 3 → ℝ := ![A.c,A.d,A.j]
    have hm : StrictMono f := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      fin_cases i
      · exact A.cd
      · exact A.dj
    have hz (i : Fin 3) : Q.eval (f i) = 0 := by
      fin_cases i
      · exact R.root_odd true 1 rfl
      · exact R.root_odd true 3 rfl
      · exact R.root_odd true 5 rfl
    have hd : Q.natDegree ≤ 3 := od_degree _ (oddAxis_degree_le (natDegree_numeratorPoly_le _))
    conv_lhs => rw [factor_of_distinct_roots hq hd _ hm.injective hz,Fin.prod_univ_three]
    simp [f,Layout.T]
    ring
  refine ⟨_,?_,he⟩
  have ht := mul_pos A.zp qt
  rw [he] at ht
  exact pos_of_mul_pos_left ht (mul_pos A.zp (mul_pos (mul_pos (sub_pos.mpr A.zc)
    (sub_pos.mpr (A.zc.trans A.cd))) (sub_pos.mpr (A.zc.trans (A.cd.trans A.dj))))).le


end
end SPR.N8.Reverse567
