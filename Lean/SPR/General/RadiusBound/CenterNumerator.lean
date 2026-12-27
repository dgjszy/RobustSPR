import SPR.General.RadiusBound.PivotBlocks

/-!
# A single center-dependent numerator from both pivots

The even pivot supplies the constant term. The leading term is supplied
by the even pivot at even order and by the odd pivot at odd order.
Both polynomials used in the sum depend only on the Hurwitz center.
-/
namespace SPR.General.RadiusBound

open Polynomial
noncomputable section

private def pivotWeightsAt {p : ℕ} {K : ℝ[X]} {a : Fin p → ℝ}
    (hp : 1 ≤ p) (hK : K = C K.leadingCoeff * nodeProduct a) (hKn : K ≠ 0)
    (ha : StrictMono a) (ha₀ : ∀ j, 0 < a j)
    (href : ∀ x : ℝ, 0 ≤ x → 0 < (reflectAxis K).eval x)
    (hL : 0 < (reflectAxis K).leadingCoeff)
    (Δ : ℝ → ℝ) (hΔ : ∀ x, 0 < x → 0 ≤ Δ x ∧ Δ x ≤ 1)
    (q₀ qInf : ℝ) (hq₀ : 0 ≤ q₀ ∧ q₀ ≤ 1) (hqInf : 0 ≤ qInf ∧ qInf ≤ 1) :
    PivotWeights K Δ q₀ qInf := by
  cases p with
  | zero => omega
  | succ p => exact pivotWeights hK hKn ha ha₀ href hL Δ hΔ q₀ qInf hq₀ hqInf

private theorem shrink_degree {P : ℝ[X]} {m : ℕ} (h : P.natDegree ≤ m+1)
    (hP : P.coeff (m + 1)=0) : P.natDegree ≤ m := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rcases eq_or_lt_of_le (show m+1 ≤ j by omega) with he | he
  · rwa [← he]
  · exact coeff_eq_zero_of_natDegree_lt (h.trans_lt he)

private theorem assemble_degree_le {P Q : ℝ[X]} {n : ℕ}
    (hP : P.natDegree ≤ n / 2) (hQ : Q.natDegree ≤ (n - 1)/2) (hn : 1 ≤ n) :
    (assemble P Q).natDegree ≤ n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  by_cases he : i%2=0
  · rw [show i=2*(i/2) by omega,coeff_assemble_even,
      coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < i/2),mul_zero]
  · rw [show i=2*(i/2)+1 by omega,coeff_assemble_odd,
      coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < i/2),mul_zero]

private theorem eval_reflected_euler (K : ℝ[X]) (x : ℝ)
    (hK : K.eval (-x) ≠ 0) :
    (euler (reflectAxis K)).eval x = reflectedEuler K x*(reflectAxis K).eval x := by
  rw [eval_euler,derivative_reflectAxis_eval,reflectedEuler,eval_reflectAxis]
  field_simp [hK]

private theorem eval_own_block {K G : ℝ[X]} {s q₀ qInf : ℝ} {Δ : ℝ → ℝ}
    {W : PivotWeights K Δ q₀ qInf} (B : PivotBlocks W G s) {x : ℝ}
    (hx : 0 ≤ x) (hK : K.eval (-x) ≠ 0) :
    B.own.eval x = ((reflectAxis K).eval x/W.D.eval x)*
      ((euler K).eval x-reflectedEuler K x*K.eval x) := by
  have h := congrArg (eval x) B.own_eq
  simp only [eval_mul,eval_sub,eval_reflected_euler K x hK] at h
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff (W.positive x hx).1.ne').mpr
  linarith only [h]

private theorem eval_cross_block {K G : ℝ[X]} {s q₀ qInf : ℝ} {Δ : ℝ → ℝ}
    {W : PivotWeights K Δ q₀ qInf} (B : PivotBlocks W G s) {x : ℝ}
    (hx : 0 ≤ x) (hK : K.eval (-x) ≠ 0) :
    B.cross.eval x = ((reflectAxis K).eval x/W.D.eval x)*
      ((euler G).eval x-reflectedEuler K x*G.eval x+
        s*(W.T.eval x/(reflectAxis K).eval x)*G.eval x) := by
  have h := congrArg (eval x) B.cross_eq
  simp only [eval_add,eval_mul,eval_sub,eval_C,eval_reflected_euler K x hK] at h
  have hD := (W.positive x hx).1.ne'
  have hr : (reflectAxis K).eval x ≠ 0 := by simpa using hK
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff hD).mpr
  field_simp [hr]
  linear_combination h

private theorem eval_divX_mul {B : ℝ[X]} (hb : B.eval 0 = 0) (x : ℝ) :
    x*B.divX.eval x=B.eval x := by
  have he : B.coeff 0=0 := B.coeff_zero_eq_eval_zero.trans hb
  have h := B.X_mul_divX_add
  rw [he,map_zero,add_zero] at h
  simpa only [eval_mul,eval_X] using congrArg (eval x) h

/-- Normalized pointwise components of the two center pivots. -/
structure PivotPairingData (F J P Q : ℝ[X]) (e : ℝ) : Prop where
  eval : ∀ x, 0 < x → ∃ L q : ℝ, 0 < L ∧ 0 ≤ q ∧ q ≤ 1 ∧
    P.eval x = L*((euler J).eval x-reflectedEuler J x*J.eval x+
      e*(q-delta F J x)*J.eval x) ∧
    x*Q.eval x = L*(-((euler F).eval x-reflectedEuler F x*F.eval x)+
      (1-e)*(q-delta F J x)*F.eval x)

/-- The center produces two polynomial pivots whose sum has the exact degree
and positive endpoint coefficients required for monic normalization. -/
theorem center_numerator_axes {n : ℕ} {c : ℝ[X]} (hc : c.Monic)
    (hd : c.natDegree = n) (hn : 3 ≤ n) (hs : IsHurwitz c) :
    ∃ Pe Qe Po Qo : ℝ[X],
      PivotPairingData (evenAxis c) (oddAxis c) Pe Qe 1 ∧
      PivotPairingData (evenAxis c) (oddAxis c) Po Qo 0 ∧
      (assemble (Pe+Po) (Qe+Qo)).natDegree=n ∧
      0 < (assemble (Pe+Po) (Qe+Qo)).leadingCoeff ∧
      0 < (assemble (Pe+Po) (Qe+Qo)).coeff 0 := by
  let F := evenAxis c
  let J := oddAxis c
  let m := n/2
  let d := (n-1)/2
  have hfd : F.natDegree=m := by simp [F,m,evenAxis_degree hc hs,hd]
  have hjd : J.natDegree=d := by simp [J,d,oddAxis_degree hc hs (by omega : 0<c.natDegree),hd]
  have hm : 1 ≤ m := by dsimp [m]; omega
  have hd₁ : 1 ≤ d := by dsimp [d]; omega
  have hmd : d ≤ m ∧ m ≤ d+1 := by dsimp [m,d]; omega
  have hcpos (j : ℕ) (hj : j ≤ n) : 0 < c.coeff j :=
    Hurwitz.hurwitz_coeff_pos hs (by rw [hc.leadingCoeff]; norm_num) j (hd ▸ hj)
  have hf₀ : 0 < F.coeff 0 := evenAxis_coeff_zero_pos hc hs
  have hj₀ : 0 < J.coeff 0 := oddAxis_coeff_zero_pos hc hs (by omega)
  have hf : F ≠ 0 := fun h ↦ hf₀.ne' (by simp [h])
  have hj : J ≠ 0 := fun h ↦ hj₀.ne' (by simp [h])
  have hFR (x : ℝ) (hx : 0 ≤ x) : 0 < F.eval (-x) :=
    (reflected_axes_pos hc hs (by omega : 1 ≤ c.natDegree) hx).1
  have hJR (x : ℝ) (hx : 0 ≤ x) : 0 < J.eval (-x) :=
    (reflected_axes_pos hc hs (by omega : 1 ≤ c.natDegree) hx).2
  have hFL : (reflectAxis F).leadingCoeff = c.coeff (2*m) := by
    rw [leadingCoeff,natDegree_reflectAxis,hfd,reflectAxis,WideBoxes.coeff_reflect_argument,
      coeff_evenAxis,← mul_assoc,← mul_pow]
    norm_num
  have hJL : (reflectAxis J).leadingCoeff = c.coeff (2*d+1) := by
    rw [leadingCoeff,natDegree_reflectAxis,hjd,reflectAxis,WideBoxes.coeff_reflect_argument,
      coeff_oddAxis,← mul_assoc,← mul_pow]
    norm_num
  have hFlead := hFL.symm ▸ hcpos (2*m) (by dsimp [m]; omega)
  have hJlead := hJL.symm ▸ hcpos (2*d+1) (by dsimp [d]; omega)
  have hFs : 0 < (-1 : ℝ)^m*F.leadingCoeff := by
    rw [leadingCoeff,hfd,coeff_evenAxis,← mul_assoc,← mul_pow]
    norm_num
    exact hcpos _ (by dsimp [m]; omega)
  have hJs : 0 < (-1 : ℝ)^d*J.leadingCoeff := by
    rw [leadingCoeff,hjd,coeff_oddAxis,← mul_assoc,← mul_pow]
    norm_num
    exact hcpos _ (by dsimp [d]; omega)
  let roots := axisRoots (by omega : 1 ≤ n) hc hd hs
  let Wₑ := pivotWeightsAt hm roots.even_factor hf roots.even_order roots.even_pos
    (fun x hx ↦ by simpa using hFR x hx) hFlead
    (fun x ↦ (1:ℝ)*(reflectedEuler F x-reflectedEuler J x))
    (fun _ hx ↦ by simpa only [one_mul,delta] using delta_mem_unit hc hd (by omega) hs hx)
    (1/2) 0 (by norm_num) (by norm_num)
  let Wₒ := pivotWeightsAt hd₁ roots.odd_factor hj roots.odd_order roots.odd_pos
    (fun x hx ↦ by simpa using hJR x hx) hJlead
    (fun x ↦ (-1:ℝ)*(reflectedEuler J x-reflectedEuler F x))
    (fun x hx ↦ by
      have he : (-1:ℝ)*(reflectedEuler J x-reflectedEuler F x)=delta F J x := by
        unfold delta
        ring
      change 0 ≤ (-1:ℝ)*(reflectedEuler J x-reflectedEuler F x) ∧
        (-1:ℝ)*(reflectedEuler J x-reflectedEuler F x) ≤ 1
      rw [he]
      exact delta_mem_unit hc hd (by omega) hs hx)
    0 1 (by norm_num) (by norm_num)
  let E := pivotBlocks (by norm_num : (1:ℝ)^2=1) Wₑ hFR hJR
  let O := pivotBlocks (by norm_num : (-1:ℝ)^2=1) Wₒ hJR hFR
  let Pe := E.cross
  let Qe := -E.own.divX
  let Po := O.own
  let Qo := -O.cross.divX
  have ho₀ : O.cross.eval 0=0 := by rw [O.cross_zero]; simp
  have hqₑ (x : ℝ) : x*Qe.eval x=-E.own.eval x := by
    simp only [Qe,eval_neg,mul_neg,eval_divX_mul E.own_zero]
  have hqₒ (x : ℝ) : x*Qo.eval x=-O.cross.eval x := by
    simp only [Qo,eval_neg,mul_neg,eval_divX_mul ho₀]
  have hPₑ : Pe.natDegree ≤ d+1 := E.cross_bound.trans (by rw [hjd])
  have hPₒ : Po.natDegree ≤ d := O.own_bound.trans hjd.le
  have hQₑ : Qe.natDegree ≤ m-1 := by
    dsimp only [Qe]; rw [natDegree_neg,natDegree_divX_eq_natDegree_tsub_one]
    exact Nat.sub_le_sub_right (E.own_bound.trans hfd.le) 1
  have heTop : Pe.coeff (d+1)=((d:ℝ)-(m:ℝ))*(reflectAxis F).leadingCoeff*J.leadingCoeff := by
    have he := E.cross_top
    rw [hfd,hjd,mul_zero,add_zero] at he
    exact he
  have hoTop : O.cross.coeff (m+1)=
      ((m:ℝ)-(d:ℝ)-1)*(reflectAxis J).leadingCoeff*F.leadingCoeff := by
    have he := O.cross_top
    rw [hfd,hjd,mul_one] at he
    convert he using 1 <;> ring
  let B := assemble (Pe+Po) (Qe+Qo)
  have hbe : B.natDegree ≤ n ∧ 0 < B.coeff n := by
    rcases eq_or_lt_of_le hmd.1 with he | he
    · have hn' : n=2*m+1 := by dsimp [m,d] at *; omega
      have hE : Pe.natDegree ≤ m := by
        rw [he] at heTop hPₑ
        apply shrink_degree hPₑ
        simpa using heTop
      have hO : Qo.natDegree ≤ m := by
        dsimp only [Qo]; rw [natDegree_neg,natDegree_divX_eq_natDegree_tsub_one]
        have hh := O.cross_bound
        rw [hfd] at hh
        omega
      refine ⟨assemble_degree_le ((natDegree_add_le _ _).trans (max_le hE (by omega : Po.natDegree ≤ m)))
        ((natDegree_add_le _ _).trans (max_le (by omega) (by omega : Qo.natDegree ≤ d))) (by omega),?_⟩
      dsimp only [B]
      rw [hn',coeff_assemble_odd,coeff_add,coeff_eq_zero_of_natDegree_lt (by omega :
        Qe.natDegree < m),zero_add]
      simp only [Qo,coeff_neg,coeff_divX,hoTop,he,sub_self,zero_sub,neg_one_mul,neg_mul,neg_neg,one_mul]
      rw [mul_left_comm ((-1:ℝ)^m)]
      exact mul_pos hJlead hFs
    · have hem : m=d+1 := by omega
      have hn' : n=2*m := by dsimp [m,d] at *; omega
      have hO : Qo.natDegree ≤ d := by
        dsimp only [Qo]; rw [natDegree_neg,natDegree_divX_eq_natDegree_tsub_one]
        have hh := O.cross_bound
        rw [hfd] at hh
        have hO : O.cross.natDegree ≤ m := by
          apply shrink_degree hh
          rw [hoTop,hem,Nat.cast_add,Nat.cast_one]
          ring
        omega
      refine ⟨assemble_degree_le ((natDegree_add_le _ _).trans (max_le (by omega : Pe.natDegree ≤ m)
        (hPₒ.trans hmd.1))) ((natDegree_add_le _ _).trans (max_le (by omega) hO)) (by omega),?_⟩
      dsimp only [B]
      rw [hn',coeff_assemble_even,coeff_add,coeff_eq_zero_of_natDegree_lt (by omega :
        Po.natDegree < m),add_zero,hem,heTop,pow_succ,
        show (m : ℝ)=(d : ℝ)+1 by exact_mod_cast hem]
      convert mul_pos hFlead hJs using 1 <;> ring
  have hBd : B.natDegree=n := hbe.1.antisymm (le_natDegree_of_ne_zero hbe.2.ne')
  have hBlead : 0 < B.leadingCoeff := by rw [leadingCoeff,hBd]; exact hbe.2
  have hBc : 0 < B.coeff 0 := by
    have hpₑ : 0 < Pe.eval 0 := by
      change 0 < E.cross.eval 0
      rw [E.cross_zero]
      have hf' : 0 < F.eval 0 := by
        rw [← coeff_zero_eq_eval_zero]
        exact hf₀
      have hj' : 0 < J.eval 0 := by
        rw [← coeff_zero_eq_eval_zero]
        exact hj₀
      exact div_pos (mul_pos (mul_pos (mul_pos zero_lt_one (by norm_num)) hf') hj')
        (Wₑ.positive 0 le_rfl).1
    change 0 < (assemble (Pe+Po) (Qe+Qo)).coeff (2*0)
    rw [coeff_assemble_even,pow_zero,one_mul,coeff_add,coeff_zero_eq_eval_zero,
      coeff_zero_eq_eval_zero]
    change 0 < Pe.eval 0+O.own.eval 0
    rwa [O.own_zero,add_zero]
  refine ⟨Pe,Qe,Po,Qo,⟨?_⟩,⟨?_⟩,hBd,hBlead,hBc⟩
  · intro x hx
    let L := (reflectAxis F).eval x/Wₑ.D.eval x
    let q := Wₑ.T.eval x/(reflectAxis F).eval x
    have hR := hFR x hx.le
    have hP := Wₑ.positive x hx.le
    have hR' : 0 < (reflectAxis F).eval x := by simpa using hR
    refine ⟨L,q,div_pos hR' hP.1,div_nonneg hP.2.1 hR'.le,(div_le_one hR').mpr hP.2.2,?_,?_⟩
    · have he := eval_cross_block E hx.le hR.ne'
      change Pe.eval x=L*((euler J).eval x-reflectedEuler F x*J.eval x+1*q*J.eval x) at he
      rw [he]
      unfold delta
      ring
    · rw [hqₑ,eval_own_block E hx.le hR.ne']
      change -(L*((euler F).eval x-reflectedEuler F x*F.eval x)) = _
      ring
  · intro x hx
    let L := (reflectAxis J).eval x/Wₒ.D.eval x
    let q := Wₒ.T.eval x/(reflectAxis J).eval x
    have hR := hJR x hx.le
    have hP := Wₒ.positive x hx.le
    have hR' : 0 < (reflectAxis J).eval x := by simpa using hR
    refine ⟨L,q,div_pos hR' hP.1,div_nonneg hP.2.1 hR'.le,(div_le_one hR').mpr hP.2.2,?_,?_⟩
    · dsimp only [Po]; rw [eval_own_block O hx.le hR.ne']
      ring
    · have he := eval_cross_block O hx.le hR.ne'
      change O.cross.eval x=L*((euler F).eval x-reflectedEuler J x*F.eval x+(-1)*q*F.eval x) at he
      rw [hqₒ,he]
      unfold delta
      ring

end
end SPR.General.RadiusBound
