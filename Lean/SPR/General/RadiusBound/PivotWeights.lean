import SPR.General.RadiusBound.NominalAxes
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-!
# Positive interpolation weights at the reflected critical points

Rolle's theorem chooses one critical point between each two adjacent
positive roots. The interlacing makes the residues at its reflection
negative. This gives a positive expansion on the nonnegative axis.
-/
namespace SPR.General.RadiusBound

open Polynomial Set
noncomputable section

/-- Reflection in the squared-frequency variable. -/
def reflectAxis (K : ℝ[X]) : ℝ[X] := K.comp (-X)

@[simp] theorem eval_reflectAxis (K : ℝ[X]) (x : ℝ) :
    (reflectAxis K).eval x = K.eval (-x) := by simp [reflectAxis]

@[simp] theorem derivative_reflectAxis_eval (K : ℝ[X]) (x : ℝ) :
    (reflectAxis K).derivative.eval x = -K.derivative.eval (-x) := by
  simp [reflectAxis,derivative_comp]

@[simp] theorem natDegree_reflectAxis (K : ℝ[X]) :
    (reflectAxis K).natDegree = K.natDegree := by
  simp [reflectAxis,natDegree_comp]

private structure CriticalPoints {p : ℕ} (K : ℝ[X]) (a : Fin (p + 1) → ℝ) where
  point : Fin p → ℝ
  left : ∀ j, a j.castSucc < point j
  right : ∀ j, point j < a j.succ
  critical : ∀ j, K.derivative.eval (point j)*(reflectAxis K).eval (point j) =
    K.eval (point j)*(reflectAxis K).derivative.eval (point j)

private def criticalPoints {p : ℕ} {K : ℝ[X]} {a : Fin (p + 1) → ℝ}
    (hK : K = C K.leadingCoeff * nodeProduct a) (ha : StrictMono a)
    (ha₀ : ∀ j, 0 < a j) (href : ∀ x : ℝ, 0 ≤ x → 0 < (reflectAxis K).eval x) :
    CriticalPoints K a := by
  have hex (j : Fin p) :
      ∃ u ∈ Ioo (a j.castSucc) (a j.succ),
        K.derivative.eval u*(reflectAxis K).eval u =
          K.eval u*(reflectAxis K).derivative.eval u := by
    have hmon : a j.castSucc < a j.succ := ha j.castSucc_lt_succ
    have hcont : ContinuousOn (fun x ↦ K.eval x/(reflectAxis K).eval x)
        (Icc (a j.castSucc) (a j.succ)) :=
      K.continuous.continuousOn.div (reflectAxis K).continuous.continuousOn
        (fun x hx ↦ (href x ((ha₀ _).le.trans hx.1)).ne')
    have he : K.eval (a j.castSucc)/(reflectAxis K).eval (a j.castSucc) =
        K.eval (a j.succ)/(reflectAxis K).eval (a j.succ) := by
      rw [eval_at_node_eq_zero hK,eval_at_node_eq_zero hK,zero_div,zero_div]
    obtain ⟨u,hu,hd⟩ := exists_hasDerivAt_eq_zero hmon hcont he
      (fun x hx ↦ (K.hasDerivAt x).div ((reflectAxis K).hasDerivAt x)
        (href x ((ha₀ _).le.trans hx.1.le)).ne')
    refine ⟨u,hu,?_⟩
    have he := (div_eq_zero_iff.mp hd).resolve_right
      (pow_ne_zero _ (href u ((ha₀ _).le.trans hu.1.le)).ne')
    exact sub_eq_zero.mp he
  exact ⟨fun j ↦ Classical.choose (hex j),
    fun j ↦ (Classical.choose_spec (hex j)).1.1,
    fun j ↦ (Classical.choose_spec (hex j)).1.2,
    fun j ↦ (Classical.choose_spec (hex j)).2⟩

private theorem CriticalPoints.mono {p : ℕ} {K : ℝ[X]} {a : Fin (p + 1) → ℝ}
    (P : CriticalPoints K a) (ha : StrictMono a) : StrictMono P.point := by
  intro i j hij
  exact (P.right i).trans_le ((ha.monotone (Fin.succ_le_castSucc_iff.mpr hij)).trans
    (P.left j).le)

private theorem CriticalPoints.off {p : ℕ} {K : ℝ[X]} {a : Fin (p + 1) → ℝ}
    (P : CriticalPoints K a) (ha : StrictMono a) (i : Fin p) (j : Fin (p + 1)) :
    P.point i ≠ a j := by
  by_cases h : j ≤ i.castSucc
  · exact ne_of_gt ((ha.monotone h).trans_lt (P.left i))
  · exact ne_of_lt ((P.right i).trans_le (ha.monotone ((Fin.succ_le_or_le_castSucc j i).resolve_right h)))

private theorem eval_reflect_at_negative {p : ℕ} {K : ℝ[X]} {a : Fin (p + 1) → ℝ}
    (hK : K = C K.leadingCoeff * nodeProduct a) (hKn : K ≠ 0) (x : ℝ) :
    (reflectAxis K).eval (-x) = (reflectAxis K).leadingCoeff*∏ j, (a j-x) := by
  have hD := degree_of_node_factor hK hKn
  have hL : (reflectAxis K).leadingCoeff = (-1)^(p+1)*K.leadingCoeff := by
    rw [leadingCoeff,natDegree_reflectAxis,hD,reflectAxis,WideBoxes.coeff_reflect_argument,
      ← hD, coeff_natDegree]
  rw [eval_reflectAxis,neg_neg,hL]
  conv_lhs => rw [hK]
  simp only [eval_mul,eval_C,eval_nodeProduct]
  have h (j : Fin (p+1)) : x-a j = (-1)*(a j-x) := by ring
  simp_rw [h, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

private theorem negative_residues {p : ℕ} {K D : ℝ[X]} {a : Fin (p + 1) → ℝ}
    (hK : K = C K.leadingCoeff * nodeProduct a) (hKn : K ≠ 0)
    (hL : 0 < (reflectAxis K).leadingCoeff) (ha : StrictMono a)
    (P : CriticalPoints K a) (hD : D = nodeProduct (fun j ↦ -P.point j)) (i : Fin p) :
    residue D (reflectAxis K) (fun j ↦ -P.point j) i < 0 := by
  let v (j : Fin p) := -P.point j
  have hDmon : D.Monic := hD ▸ nodeProduct_monic v
  have hDfac : D = C D.leadingCoeff*nodeProduct v := by
    rw [hDmon.leadingCoeff,map_one,one_mul]
    exact hD
  let M := Finset.univ.erase i
  let g (j : Fin p) := a (i.castSucc.succAbove j)-P.point i
  let f (j : Fin p) := P.point j-P.point i
  have hsign (j : Fin p) (hj : j ∈ M) : 0 < g j/f j := by
    have hn : j ≠ i := (Finset.mem_erase.mp hj).1
    rcases lt_or_gt_of_ne hn with h | h
    · dsimp only [g,f]
      rw [Fin.succAbove_castSucc_of_lt _ _ h]
      exact div_pos_of_neg_of_neg (sub_neg.mpr ((P.left j).trans (P.mono ha h)))
        (sub_neg.mpr (P.mono ha h))
    · dsimp only [g,f]
      rw [Fin.succAbove_castSucc_of_le _ _ h.le]
      exact div_pos (sub_pos.mpr ((P.mono ha h).trans (P.right j)))
        (sub_pos.mpr (P.mono ha h))
  have hder : D.derivative.eval (v i)=∏ j ∈ M, f j := by
    rw [derivative_at_node hDfac,hDmon.leadingCoeff,one_mul,eval_nodeOmit]
    apply Finset.prod_congr rfl
    intro j _
    dsimp [v,f]
    ring
  have hnum : (reflectAxis K).eval (v i) =
      (reflectAxis K).leadingCoeff*(a i.castSucc-P.point i)*
        (a i.succ-P.point i)*(∏ j ∈ M, g j) := by
    dsimp only [v]
    rw [eval_reflect_at_negative hK hKn,Fin.prod_univ_succAbove _ i.castSucc]
    have hg : (∏ j, g j)=g i*(∏ j ∈ M, g j) :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
    rw [show (∏ j, (a (i.castSucc.succAbove j)-P.point i)) = ∏ j, g j from rfl, hg]
    simp only [g,Fin.succAbove_castSucc_self]
    ring
  rw [residue,hnum,hder,mul_div_assoc,← Finset.prod_div_distrib]
  exact mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg hL (sub_neg.mpr (P.left i))) (sub_pos.mpr (P.right i)))
    (Finset.prod_pos hsign)

/-- The polynomial pair defining the pivot and its numerator on the reflected axis. -/
structure PivotWeights (K : ℝ[X]) (Δ : ℝ → ℝ) (q₀ qInf : ℝ) where
  factors : ℕ
  point : Fin factors → ℝ
  point_pos : ∀ i, 0 < point i
  point_inj : Function.Injective point
  D : ℝ[X]
  T : ℝ[X]
  D_eq : D = nodeProduct (fun i ↦ -point i)
  degree : K.natDegree = factors+1
  T_bound : T.natDegree ≤ K.natDegree
  T_top : T.coeff K.natDegree = qInf*(reflectAxis K).leadingCoeff
  T_zero : T.eval 0 = q₀*K.eval 0
  interp : ∀ i, T.eval (-point i) = Δ (point i)*(reflectAxis K).eval (-point i)
  K_off : ∀ i, K.eval (point i) ≠ 0
  critical : ∀ i, K.derivative.eval (point i)*(reflectAxis K).eval (point i) =
    K.eval (point i)*(reflectAxis K).derivative.eval (point i)
  positive : ∀ x : ℝ, 0 ≤ x → 0 < D.eval x ∧ 0 ≤ T.eval x ∧ T.eval x ≤ (reflectAxis K).eval x

/-- Construct the polynomial weights from one critical point in each adjacent root interval. -/
def pivotWeights {p : ℕ} {K : ℝ[X]} {a : Fin (p + 1) → ℝ}
    (hK : K = C K.leadingCoeff * nodeProduct a) (hKn : K ≠ 0)
    (ha : StrictMono a) (ha₀ : ∀ j, 0 < a j)
    (href : ∀ x : ℝ, 0 ≤ x → 0 < (reflectAxis K).eval x)
    (hL : 0 < (reflectAxis K).leadingCoeff)
    (Δ : ℝ → ℝ) (hΔ : ∀ x, 0 < x → 0 ≤ Δ x ∧ Δ x ≤ 1)
    (q₀ qInf : ℝ) (hq₀ : 0 ≤ q₀ ∧ q₀ ≤ 1) (hqInf : 0 ≤ qInf ∧ qInf ≤ 1) :
    PivotWeights K Δ q₀ qInf := by
  classical
  let P := criticalPoints hK ha ha₀ href
  let l := P.point
  let v (i : Fin p) := -l i
  let D := nodeProduct v
  let A := reflectAxis K
  have hd := degree_of_node_factor hK hKn
  have hp (i : Fin p) : 0 < l i := (ha₀ _).trans (P.left i)
  have hv : Function.Injective v := fun i j h ↦ (P.mono ha).injective (neg_injective h)
  have hDM := nodeProduct_monic v
  have hDD : D.natDegree=p := by simp [D,nodeProduct_degree]
  have hDf : D = C D.leadingCoeff*nodeProduct v := by
    rw [hDM.leadingCoeff,map_one,one_mul]
  have hAD : A.natDegree=p+1 := (natDegree_reflectAxis K).trans hd
  have hpos (x : ℝ) (hx : 0 ≤ x) : 0 < D.eval x := by
    rw [show D.eval x = ∏ j, (x-v j) from eval_nodeProduct v x]
    exact Finset.prod_pos fun j _ ↦ sub_pos.mpr ((neg_neg_of_pos (hp j)).trans_le hx)
  let r (i : Fin p) := residue D A v i
  let w (i : Fin p) := -(r i)/(l i)
  have hw (i : Fin p) : 0 < w i :=
    div_pos (neg_pos.mpr (negative_residues hK hKn hL ha P rfl i)) (hp i)
  let b₀ := A.eval 0/D.eval 0
  let b₁ := A.leadingCoeff
  have hb₀ : 0 < b₀ := div_pos (href 0 le_rfl) (hpos 0 le_rfl)
  have hb₁ : 0 < b₁ := hL
  have ex := real_affine_fractions hDf hDM.ne_zero hv hAD.le
  let d₀ := Classical.choose ex
  let d₁ := Classical.choose (Classical.choose_spec ex)
  have ⟨hs,_,hfrac⟩ := Classical.choose_spec (Classical.choose_spec ex)
  change D.leadingCoeff*d₁ = A.coeff (p+1) at hs
  change ∀ x : ℝ, (∀ j, x ≠ v j) →
    A.eval x/D.eval x = d₀+d₁*x+∑ i, r i/(x-v i) at hfrac
  have hs' : d₁=b₁ := by
    rw [hDM.leadingCoeff,one_mul,← hAD,coeff_natDegree] at hs
    exact hs
  have hnn (x : ℝ) (hx : 0 ≤ x) (i : Fin p) : x ≠ v i :=
    ne_of_gt ((neg_neg_of_pos (hp i)).trans_le hx)
  have hb₀' : b₀=d₀+∑ i, r i/l i := by
    simpa [b₀,r,v] using hfrac 0 (hnn 0 le_rfl)
  have hA (x : ℝ) (hx : 0 ≤ x) :
      A.eval x/D.eval x = b₀+b₁*x+∑ i, w i*x/(x+l i) := by
    rw [hfrac x (hnn x hx),hs',hb₀']
    change d₀+b₁*x+(∑ i, r i/(x-(-l i))) = _
    simp only [sub_neg_eq_add]
    have he (i : Fin p) : r i/(x+l i) = r i/l i+w i*x/(x+l i) := by
      dsimp only [w]
      field_simp [(hp i).ne', (add_pos_of_nonneg_of_pos hx (hp i)).ne']
      ring
    simp only [he,Finset.sum_add_distrib]
    ring
  let S : ℝ[X] := ∑ i, C (w i*Δ (l i))*X*nodeOmit v i
  let T : ℝ[X] := C (b₀*q₀)*D+C (b₁*qInf)*X*D+S
  have hSdeg : S.natDegree ≤ p := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    rw [mul_assoc]
    apply (natDegree_C_mul_le _ _).trans
    have he := nodeOmit_degree_lt v i
    exact natDegree_mul_le.trans (by rw [natDegree_X]; omega)
  have hTlow : (C (b₀*q₀)*D+S).natDegree ≤ p :=
    (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans hDD.le) hSdeg)
  have hTdeg : T.natDegree ≤ p+1 := by
    have htop : (C (b₁*qInf)*X*D).natDegree ≤ p+1 := by
      rw [mul_assoc]
      exact (natDegree_C_mul_le _ _).trans
        (natDegree_mul_le.trans (by rw [natDegree_X,hDD]; omega))
    have he : T = (C (b₀*q₀)*D+S)+C (b₁*qInf)*X*D := by dsimp only [T]; ring
    rw [he]
    exact (natDegree_add_le _ _).trans (max_le (hTlow.trans (by omega)) htop)
  refine ⟨p,l,hp,(P.mono ha).injective,D,T,rfl,hd,hd.symm ▸ hTdeg,
    ?_,?_,?_,?_,P.critical,?_⟩
  · rw [hd]
    have he : T = (C (b₀*q₀)*D+S)+C (b₁*qInf)*(D*X) := by dsimp only [T]; ring
    rw [he,coeff_add,coeff_eq_zero_of_natDegree_lt (hTlow.trans_lt (by omega)),
      zero_add,coeff_C_mul,coeff_mul_X,← hDD,coeff_natDegree,hDM.leadingCoeff,mul_one]
    exact mul_comm _ _
  · have hS₀ : S.eval 0 = 0 := by simp [S,eval_finsetSum]
    simp only [T,eval_add,eval_mul,eval_C,eval_X,mul_zero,zero_mul,add_zero,hS₀]
    dsimp only [b₀,A]
    rw [eval_reflectAxis,neg_zero]
    field_simp [(hpos 0 le_rfl).ne']
  · intro i
    have hn : D.eval (-l i)=0 := eval_at_node_eq_zero hDf i
    have he : S.eval (-l i) = (w i*Δ (l i))*(-l i)*(nodeOmit v i).eval (-l i) := by
      dsimp only [S]
      rw [eval_finsetSum,Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        have ho : (nodeOmit v j).eval (-l i)=0 := eval_nodeOmit_other (x := v) hj
        simp [ho]
      · simp
    simp only [T,eval_add,eval_mul,eval_C,eval_X,hn,mul_zero,zero_add,he]
    have hder : D.derivative.eval (-l i) = (nodeOmit v i).eval (-l i) := by
      rw [show -l i=v i from rfl,derivative_at_node hDf,hDM.leadingCoeff,one_mul]
    have hne : (nodeOmit v i).eval (-l i) ≠ 0 := nodeOmit_eval_ne_zero hv i
    change _ = Δ (l i)*A.eval (-l i)
    dsimp only [w,r,residue,v]
    rw [hder]
    field_simp [(hp i).ne',hne]
    change A.eval (-l i)*Δ (l i)*(nodeOmit v i).eval (-l i) =
      A.eval (-l i)*(nodeOmit v i).eval (-l i)*Δ (l i)
    ring
  · intro i
    exact eval_ne_of_node_factor hK hKn (P.off ha i)
  · intro x hx
    have hdpos := hpos x hx
    have hT : T.eval x/D.eval x =
        b₀*q₀+b₁*x*qInf+∑ i, w i*Δ (l i)*x/(x+l i) := by
      have hf (i : Fin p) : (nodeOmit v i).eval x/D.eval x = (x+l i)⁻¹ := by
        apply (div_eq_iff hdpos.ne').mpr
        dsimp only [D]
        rw [← nodeOmit_factor v i,eval_mul,eval_sub,eval_X,eval_C]
        dsimp only [v]
        rw [sub_neg_eq_add]
        field_simp [(add_pos_of_nonneg_of_pos hx (hp i)).ne']
      simp only [T,S,eval_add,eval_mul,eval_C,eval_X,eval_finsetSum,add_div,Finset.sum_div,
        mul_div_cancel_right₀ _ hdpos.ne',mul_div_assoc _ ((nodeOmit v _).eval x),hf]
      have he (i : Fin p) : w i*Δ (l i)*x*(x+l i)⁻¹ = w i*Δ (l i)*x/(x+l i) := by ring
      simp only [he]
      ring
    have hp₀ : 0 ≤ b₀*q₀ := mul_nonneg hb₀.le hq₀.1
    have hp₁ : 0 ≤ b₁*x*qInf := mul_nonneg (mul_nonneg hb₁.le hx) hqInf.1
    have hs₀ : 0 ≤ ∑ i, w i*Δ (l i)*x/(x+l i) :=
      Finset.sum_nonneg fun i _ ↦ div_nonneg
        (mul_nonneg (mul_nonneg (hw i).le (hΔ _ (hp i)).1) hx)
        (add_nonneg hx (hp i).le)
    have he₀ : 0 ≤ T.eval x/D.eval x := by rw [hT]; exact add_nonneg (add_nonneg hp₀ hp₁) hs₀
    have hs₁ : (∑ i, w i*Δ (l i)*x/(x+l i)) ≤ ∑ i, w i*x/(x+l i) := by
      apply Finset.sum_le_sum
      intro i _
      apply div_le_div_of_nonneg_right _ (add_nonneg hx (hp i).le)
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (hw i).le (hΔ _ (hp i)).2) hx
    have he₁ : T.eval x/D.eval x ≤ A.eval x/D.eval x := by
      rw [hT,hA x hx]
      exact add_le_add (add_le_add (mul_le_of_le_one_right hb₀.le hq₀.2)
        (mul_le_of_le_one_right (mul_nonneg hb₁.le hx) hqInf.2)) hs₁
    exact ⟨hdpos,by simpa using (le_div_iff₀ hdpos).mp he₀,
      (div_le_div_iff_of_pos_right hdpos).mp he₁⟩

end
end SPR.General.RadiusBound
