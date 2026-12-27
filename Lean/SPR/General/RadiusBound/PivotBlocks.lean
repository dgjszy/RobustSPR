import SPR.General.RadiusBound.PivotWeights
import SPR.General.RadiusBound.AxisMoments

/-!
# Polynomial blocks of a reflected pivot

Two exact divisibilities remove all reflected poles. Their top
coefficients and values at zero determine the physical numerator order.
-/
namespace SPR.General.RadiusBound

open Polynomial
noncomputable section

theorem natDegree_euler_le (p : ℝ[X]) : (euler p).natDegree ≤ p.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [coeff_euler,coeff_eq_zero_of_natDegree_lt hj,zero_mul]

private theorem top_coeff_after_monic_division {D B Q : ℝ[X]} {p k : ℕ}
    (hD : D.Monic) (hDp : D.natDegree = p) (hB : B = D*Q) (hBdeg : B.natDegree ≤ p + k) :
    Q.natDegree ≤ k ∧ Q.coeff k=B.coeff (p+k) := by
  have hQ : Q.natDegree ≤ k := by
    by_cases hQ₀ : Q=0
    · simp [hQ₀]
    · rw [hB,natDegree_mul hD.ne_zero hQ₀,hDp] at hBdeg
      omega
  refine ⟨hQ,?_⟩
  rw [hB,coeff_mul_add_eq_of_natDegree_le hDp.le hQ, ← hDp, coeff_natDegree,hD.leadingCoeff,
    one_mul]

/-- Polynomials obtained after dividing the two axis blocks by the common critical factors. -/
structure PivotBlocks {K : ℝ[X]} {Δ : ℝ → ℝ} {q₀ qInf : ℝ}
    (W : PivotWeights K Δ q₀ qInf) (G : ℝ[X]) (σ : ℝ) where
  own : ℝ[X]
  cross : ℝ[X]
  own_bound : own.natDegree ≤ K.natDegree
  cross_bound : cross.natDegree ≤ G.natDegree+1
  cross_top : cross.coeff (G.natDegree+1) =
    ((G.natDegree : ℝ)-(K.natDegree : ℝ)+σ*qInf)*(reflectAxis K).leadingCoeff*G.leadingCoeff
  own_zero : own.eval 0=0
  cross_zero : cross.eval 0=σ*q₀*K.eval 0*G.eval 0/W.D.eval 0
  own_eq : W.D*own = reflectAxis K*euler K-euler (reflectAxis K)*K
  cross_eq : W.D*cross = reflectAxis K*euler G-euler (reflectAxis K)*G+C σ*W.T*G

/-- A critical point of the pivot removes both reflected denominators
when its weight is the signed slope difference. -/
def pivotBlocks {K G : ℝ[X]} {q₀ qInf σ : ℝ} (hσ : σ^2=1)
    (W : PivotWeights K (fun x ↦ σ * (reflectedEuler K x - reflectedEuler G x)) q₀ qInf)
    (hrefK : ∀ x, 0 ≤ x → 0 < K.eval (-x))
    (hrefG : ∀ x, 0 ≤ x → 0 < G.eval (-x)) : PivotBlocks W G σ := by
  classical
  let A := reflectAxis K
  let D := W.D
  let O := A*euler K-euler A*K
  let P := A*euler G-euler A*G+C σ*W.T*G
  let a (i : Fin W.factors) := -W.point i
  have hDe : D=nodeProduct a := W.D_eq
  have hD : D.Monic := by rw [hDe]; exact nodeProduct_monic a
  have hp : D.natDegree=W.factors := by rw [hDe,nodeProduct_degree,Fintype.card_fin]
  have han : Function.Injective a := neg_injective.comp W.point_inj
  have heval (i : Fin W.factors) :
      (euler A).eval (a i) =
        (reflectedEuler K (W.point i))*A.eval (a i) := by
    have hc := W.critical i
    have hpos := W.point_pos i
    have hKn := W.K_off i
    have hA := hrefK _ hpos.le
    dsimp only [a,A]
    rw [eval_euler,derivative_reflectAxis_eval,eval_reflectAxis,neg_neg,
      reflectedEuler]
    rw [derivative_reflectAxis_eval,eval_reflectAxis] at hc
    field_simp [hA.ne']
    linear_combination hc
  have hevalG (i : Fin W.factors) (B : ℝ[X]) (hB : 0 < B.eval (a i)) :
      (euler B).eval (a i)=reflectedEuler B (W.point i)*B.eval (a i) := by
    dsimp only [a]
    rw [eval_euler,reflectedEuler]
    have he : B.eval (-W.point i) ≠ 0 := hB.ne'
    field_simp [he]
  have hO (i : Fin W.factors) : O.eval (a i)=0 := by
    simp only [O,eval_sub,eval_mul,heval,hevalG i K (hrefK _ (W.point_pos i).le)]
    ring
  have hP (i : Fin W.factors) : P.eval (a i)=0 := by
    have hT : W.T.eval (a i) =
        σ*(reflectedEuler K (W.point i)-reflectedEuler G (W.point i))*A.eval (a i) :=
      W.interp i
    simp only [P,eval_add,eval_sub,eval_mul,eval_C,heval,hT,
      hevalG i G (hrefG _ (W.point_pos i).le)]
    linear_combination
      (reflectedEuler K (W.point i)-reflectedEuler G (W.point i))*A.eval (a i)*G.eval (a i)*hσ
  have hexO : D ∣ O := by rw [hDe]; exact nodeProduct_dvd han hO
  have hexP : D ∣ P := by rw [hDe]; exact nodeProduct_dvd han hP
  let o := Classical.choose hexO
  let p := Classical.choose hexP
  have ho : O=D*o := Classical.choose_spec hexO
  have hq : P=D*p := Classical.choose_spec hexP
  have hAd : A.natDegree=K.natDegree := natDegree_reflectAxis K
  have hOdeg₁ : O.natDegree ≤ K.natDegree+K.natDegree :=
    (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans (by
      rw [hAd]; exact Nat.add_le_add_left (natDegree_euler_le _) _))
      (natDegree_mul_le.trans (by rw [← hAd]; exact Nat.add_le_add_right (natDegree_euler_le _) _)))
  have hOtop : O.coeff (K.natDegree+K.natDegree)=0 := by
    dsimp only [O]
    rw [coeff_sub,coeff_mul_add_eq_of_natDegree_le hAd.le (natDegree_euler_le K),
      coeff_mul_add_eq_of_natDegree_le ((natDegree_euler_le A).trans hAd.le) le_rfl,
      coeff_euler,coeff_euler]
    ring
  have hOdeg : O.natDegree ≤ W.factors+K.natDegree := by
    have h := W.degree
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rcases eq_or_lt_of_le (show K.natDegree+K.natDegree ≤ j by omega) with he | he
    · rwa [← he]
    · exact coeff_eq_zero_of_natDegree_lt (hOdeg₁.trans_lt he)
  have hPdeg : P.natDegree ≤ W.factors+(G.natDegree+1) := by
    have h := W.degree
    have ha : (A*euler G).natDegree ≤ K.natDegree+G.natDegree :=
      natDegree_mul_le.trans (by rw [hAd]; exact Nat.add_le_add_left (natDegree_euler_le _) _)
    have hb : (euler A*G).natDegree ≤ K.natDegree+G.natDegree :=
      natDegree_mul_le.trans (Nat.add_le_add_right ((natDegree_euler_le A).trans hAd.le) _)
    have ht : (C σ*W.T*G).natDegree ≤ K.natDegree+G.natDegree :=
      natDegree_mul_le.trans (Nat.add_le_add_right
        ((natDegree_C_mul_le _ _).trans W.T_bound) _)
    exact ((natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le ha hb)) ht)).trans
      (by omega)
  obtain ⟨hoDeg,_⟩ := top_coeff_after_monic_division hD hp ho hOdeg
  obtain ⟨hpDeg,hpTop⟩ := top_coeff_after_monic_division hD hp hq hPdeg
  have hzero := (W.positive 0 le_rfl).1.ne'
  refine ⟨o,p,hoDeg,hpDeg,?_,?_,?_,ho.symm,hq.symm⟩
  · rw [hpTop,show W.factors+(G.natDegree+1)=K.natDegree+G.natDegree by
      have := W.degree; omega]
    dsimp only [P]
    rw [coeff_add,coeff_sub,coeff_mul_add_eq_of_natDegree_le hAd.le (natDegree_euler_le G),
      coeff_mul_add_eq_of_natDegree_le ((natDegree_euler_le A).trans hAd.le) le_rfl,
      coeff_mul_add_eq_of_natDegree_le ((natDegree_C_mul_le _ _).trans W.T_bound) le_rfl,
      coeff_C_mul,coeff_euler,coeff_euler,W.T_top, ← hAd,coeff_natDegree,coeff_natDegree]
    ring
  · apply (mul_eq_zero.mp ?_).resolve_left hzero
    rw [← eval_mul,← ho]
    simp [O,eval_euler]
  · apply (eq_div_iff hzero).mpr
    rw [mul_comm,← eval_mul,← hq]
    simp only [P,eval_add,eval_sub,eval_mul,eval_C,eval_euler,zero_mul,mul_zero,sub_zero,
      zero_add,W.T_zero]
    ring

end
end SPR.General.RadiusBound
