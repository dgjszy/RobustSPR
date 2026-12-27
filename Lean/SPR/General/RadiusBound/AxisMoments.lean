import SPR.General.RadiusBound.Boundary
import SPR.General.RadiusBound.ResidueBudget
import SPR.General.RadiusBound.ReciprocalMoments

/-!
# Reciprocal moments of the actual center axes

Each finite even root contributes its physical residue at the reflected
point, and the affine constant is an atom with coordinate one. These
weights identify the moment inequality with the nominal Wronskians.
-/
namespace SPR.General.RadiusBound

open Polynomial
noncomputable section

/-- The reflected Euler slope difference of the two axes. -/
def delta (F J : ℝ[X]) (x : ℝ) : ℝ := reflectedEuler F x-reflectedEuler J x

/-- The exact nominal pairing for a pivot fraction between zero and one. -/
def pivotPairing (F J : ℝ[X]) (q x : ℝ) : ℝ :=
  (1-q)*(axisWronskian F J).eval x+q*(axisWronskianOne F J).eval x

private structure MomentData (F J : ℝ[X]) (x : ℝ) where
  a : ℝ
  b : ℝ
  z : ℝ
  zm : -1 ≤ z
  zp : z ≤ 1
  abs_a : |a| ≤ b
  varPlus : (1+z)*max 1 (a^2) ≤ b+a
  varMinus : (1-z)*max 1 (a^2) ≤ b-a
  cauchyPlus : (a-1)^2 ≤ (1-z)*(b-a)
  cauchyMinus : (a+1)^2 ≤ (1+z)*(b+a)
  odd_axis : J.eval x/J.eval (-x) = F.eval x/F.eval (-x)*a
  delta_eq : delta F J x = (1-z)/2
  W0_eq : (axisWronskian F J).eval x =
    (F.eval x)^2*(J.eval (-x)/F.eval (-x))/2*(b-a)

private def momentData {n : ℕ} {c : ℝ[X]} (hc : c.Monic) (hd : c.natDegree=n)
    (hn : 1 ≤ n) (hs : IsHurwitz c) {x : ℝ} (hx : 0 < x)
    (hF : (evenAxis c).eval x ≠ 0) : MomentData (evenAxis c) (oddAxis c) x := by
  let F := evenAxis c
  let J := oddAxis c
  let m := n/2
  let roots := axisRoots hn hc hd hs
  let e := roots.even
  let R := oddOverEven hc hd hn hs roots
  let r := J.eval (-x)/F.eval (-x)
  have hRf := reflected_axes_pos hc hs (by omega : 1 ≤ c.natDegree) hx.le
  have hFP : 0 < F.eval (-x) := hRf.1
  have hJP : 0 < J.eval (-x) := hRf.2
  have hr : 0 < r := div_pos hJP hFP
  have hnx (j : Fin m) : -x ≠ e j := ne_of_lt (by linarith only [hx,roots.even_pos j])
  have hpx (j : Fin m) : x ≠ e j := fun h ↦ hF (h ▸ eval_at_node_eq_zero roots.even_factor j)
  have hep (j : Fin m) : 0 < e j+x := add_pos (roots.even_pos j) hx
  have hsem (j : Fin m) : e j-x ≠ 0 := sub_ne_zero.mpr (hpx j).symm
  let w (j : Fin m) := (R.mass j/(e j+x))/r
  let p : Fin (m+1) → ℝ := Fin.cons (R.constant/r) w
  let y (j : Fin m) := (e j+x)/(e j-x)
  let Y : Fin (m+1) → ℝ := Fin.cons 1 y
  have hp (j : Fin (m+1)) : 0 ≤ p j := by
    cases j using Fin.cases with
    | zero => exact div_nonneg R.constant_nonneg hr.le
    | succ j => exact div_nonneg (div_nonneg (R.mass_pos j).le (hep j).le) hr.le
  have hy (j : Fin (m+1)) : 1 ≤ |Y j| := by
    cases j using Fin.cases with
    | zero => norm_num [Y]
    | succ j =>
      change 1 ≤ |(e j+x)/(e j-x)|
      rw [abs_div, abs_of_pos (hep j), le_div_iff₀ (abs_pos.mpr (hsem j)),one_mul]
      exact abs_le.mpr ⟨by linarith only [roots.even_pos j], by linarith only [hx]⟩
  have hT : ∑ j, p j=1 := by
    rw [Fin.sum_univ_succ]
    change R.constant/r+(∑ j, (R.mass j/(e j+x))/r)=1
    rw [← Finset.sum_div, ← add_div]
    have hh : r=R.constant+∑ j, R.mass j/(e j+x) := by
      simpa only [sub_neg_eq_add] using R.eval_ratio (-x) hnx
    rw [← hh,div_self hr.ne']
  let A := expectation Finset.univ p Y
  let B := expectation Finset.univ p (fun j ↦ (Y j)^2)
  let Z := expectation Finset.univ p (fun j ↦ (Y j)⁻¹)
  have h := reciprocal_moment_inputs Finset.univ p Y (fun j _ ↦ hp j) hT (fun j _ ↦ hy j)
  obtain ⟨⟨hzm,hzp⟩,hAb,hV₁,hV₂,hC₁,hC₂⟩ := h
  refine ⟨A,B,Z,hzm,hzp,hAb,hV₁,hV₂,hC₁,hC₂,?_,?_,?_⟩
  · have he (j : Fin m) : w j*y j = (R.mass j/(e j-x))/r := by
      dsimp [w,y]
      field_simp [(hep j).ne',hsem j,hr.ne']
    have hA : A = (J.eval x/F.eval x)/r := by
      unfold A expectation
      rw [Fin.sum_univ_succ]
      simp only [p,Y,Fin.cons_zero,Fin.cons_succ,mul_one,he,← Finset.sum_div,← add_div]
      rw [← R.eval_ratio x hpx]
    change J.eval x/J.eval (-x) = F.eval x/F.eval (-x)*A
    rw [hA]
    dsimp only [r]
    field_simp [hF,hFP.ne',hJP.ne']
    exact (mul_div_cancel_right₀ _ hF).symm
  · have he (j : Fin m) : w j*(1-(y j)⁻¹) =
        (2*x/r)*(R.mass j/(-x-e j)^2) := by
      have hh : -x-e j ≠ 0 := sub_ne_zero.mpr (hnx j)
      dsimp [w,y]
      field_simp [(hep j).ne',hsem j,hr.ne',hh]
      ring
    have hZ : 1-Z = (2*x/r)*(∑ j, R.mass j/(-x-e j)^2) := by
      rw [← hT]
      unfold Z expectation
      rw [← Finset.sum_sub_distrib]
      have he₀ (j : Fin (m+1)) : p j-p j*(Y j)⁻¹ = p j*(1-(Y j)⁻¹) := by ring
      simp only [he₀]
      rw [Fin.sum_univ_succ]
      simp only [p,Y,Fin.cons_zero,Fin.cons_succ,inv_one,sub_self,mul_zero,zero_add,he,
        ← Finset.mul_sum]
      rfl
    change delta F J x = (1-Z)/2
    rw [hZ,← R.deriv_ratio (-x) hnx]
    change delta F J x = (2*x/r*((J.derivative.eval (-x)*F.eval (-x)-
      J.eval (-x)*F.derivative.eval (-x))/(F.eval (-x))^2))/2
    unfold delta reflectedEuler
    dsimp only [r]
    field_simp [hFP.ne',hJP.ne']
    <;> ring
  · have he (j : Fin m) : w j*((y j)^2-y j) = (2*x/r)*(R.mass j/(x-e j)^2) := by
      dsimp [w,y]
      field_simp [(hep j).ne',hsem j,hr.ne',sub_ne_zero.mpr (hpx j)]
      ring
    have hB : B-A = (2*x/r)*(∑ j, R.mass j/(x-e j)^2) := by
      unfold B A expectation
      rw [← Finset.sum_sub_distrib]
      simp only [← mul_sub]
      rw [Fin.sum_univ_succ]
      simp only [p,Y,Fin.cons_zero,Fin.cons_succ,one_pow,sub_self,mul_zero,zero_add,he,
        ← Finset.mul_sum]
      rfl
    rw [hB,← R.deriv_ratio x hpx]
    change (axisWronskian F J).eval x = (F.eval x)^2*r/2*_
    simp only [axisWronskian,eval_sub,eval_mul,eval_euler]
    field_simp [hF,hr.ne']
    <;> ring

private theorem delta_continuousAt {F J : ℝ[X]} {x : ℝ}
    (hF : F.eval (-x) ≠ 0) (hJ : J.eval (-x) ≠ 0) :
    ContinuousAt (delta F J) x := by
  unfold delta reflectedEuler
  apply ContinuousAt.sub
  · exact ((continuous_id.mul (F.derivative.continuous.comp continuous_neg)).continuousAt.div
      (F.continuous.comp continuous_neg).continuousAt hF).neg
  · exact ((continuous_id.mul (J.derivative.continuous.comp continuous_neg)).continuousAt.div
      (J.continuous.comp continuous_neg).continuousAt hJ).neg

/-- The reflected Euler slope difference always lies in the unit interval. -/
theorem delta_mem_unit {n : ℕ} {c : ℝ[X]} (hc : c.Monic) (hd : c.natDegree=n)
    (hn : 1 ≤ n) (hs : IsHurwitz c) {x : ℝ} (hx : 0 < x) :
    0 ≤ delta (evenAxis c) (oddAxis c) x ∧ delta (evenAxis c) (oddAxis c) x ≤ 1 := by
  let F := evenAxis c
  let J := oddAxis c
  have hF : F ≠ 0 := by
    intro e
    have h := evenAxis_coeff_zero_pos hc hs
    change 0 < F.coeff 0 at h
    simp [e] at h
  have hpos := reflected_axes_pos hc hs (by omega : 1 ≤ c.natDegree) hx.le
  have hcont := delta_continuousAt hpos.1.ne' hpos.2.ne'
  have hmain (y : ℝ) (hy : 0 < y) (hn : y ∉ {x | F.IsRoot x}) :
      0 ≤ delta F J y ∧ delta F J y ≤ 1 := by
    let M := momentData hc hd (by omega) hs hy hn
    rw [M.delta_eq]
    exact ⟨by linarith only [M.zp],by linarith only [M.zm]⟩
  exact ⟨le_at_positive_of_off_finite (finite_setOf_isRoot hF) hx continuousAt_const hcont
      (fun y hy hny ↦ (hmain y hy hny).1),
    le_at_positive_of_off_finite (finite_setOf_isRoot hF) hx hcont continuousAt_const
      (fun y hy hny ↦ (hmain y hy hny).2)⟩

private theorem moment_budget_off_even {n : ℕ} {c : ℝ[X]} (hc : c.Monic)
    (hd : c.natDegree = n) (hn : 1 ≤ n) (hs : IsHurwitz c) {x : ℝ} (hx : 0 < x)
    (hF : (evenAxis c).eval x ≠ 0) {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) :
    let F := evenAxis c
    let J := oddAxis c
    let f := F.eval x/F.eval (-x)
    let j := J.eval x/J.eval (-x)
    |q-delta F J x| *(2*min ((axisWronskian F J).eval x) ((axisWronskianOne F J).eval x)+
      F.eval (-x)*J.eval (-x)*max (f^2) (j^2)) ≤ (9/4)*pivotPairing F J q x := by
  dsimp only
  let F := evenAxis c
  let J := oddAxis c
  let M := momentData hc hd hn hs hx hF
  let f := F.eval x/F.eval (-x)
  let j := J.eval x/J.eval (-x)
  let S := F.eval (-x)*J.eval (-x)*f^2/2
  obtain ⟨hF₀,hJ₀⟩ := reflected_axes_pos hc hs (by omega : 1 ≤ c.natDegree) hx.le
  have hS : 0 ≤ S := div_nonneg (mul_nonneg (mul_nonneg hF₀.le hJ₀.le) (sq_nonneg _))
    (by norm_num)
  have hW₀ : (axisWronskian F J).eval x = S*(M.b-M.a) := by
    rw [M.W0_eq]
    change (F.eval x)^2*(J.eval (-x)/F.eval (-x))/2*(M.b-M.a)=S*(M.b-M.a)
    dsimp only [S,f]
    field_simp [hF₀.ne']
  have hW₁ : (axisWronskianOne F J).eval x = S*(M.b+M.a) := by
    have he : F.eval x*J.eval x = 2*S*M.a := by
      have ho : j=f*M.a := M.odd_axis
      have h := (div_eq_iff hJ₀.ne').mp ho
      rw [h]
      dsimp only [S,f]
      field_simp [hF₀.ne']
      rfl
    simp only [axisWronskianOne,eval_add,eval_mul,hW₀,he]
    ring
  have hm : min ((axisWronskian F J).eval x) ((axisWronskianOne F J).eval x) =
      S*(M.b-|M.a|) := by
    rw [hW₀,hW₁,← mul_min_of_nonneg _ _ hS]
    congr 1
    rcases le_total 0 M.a with ha | ha
    · rw [abs_of_nonneg ha,min_eq_left (by linarith)]
    · rw [abs_of_nonpos ha,min_eq_right (by linarith)]
      ring
  have hmax : F.eval (-x)*J.eval (-x)*max (f^2) (j^2) =
      2*S*max 1 (M.a^2) := by
    have hj : j=f*M.a := M.odd_axis
    rw [hj,mul_pow,show max (f^2) (f^2*M.a^2)=f^2*max 1 (M.a^2) by
      rw [mul_max_of_nonneg _ _ (sq_nonneg f),mul_one]]
    dsimp only [S]
    ring
  have hP : pivotPairing F J q x = S*(M.b+(2*q-1)*M.a) := by
    rw [pivotPairing,hW₀,hW₁]
    ring
  have hb := pivot_moment_bound M.zm M.zp M.abs_a hq₀ hq₁ M.varPlus M.varMinus
    M.cauchyPlus M.cauchyMinus
  change |q-delta F J x| *(2*min ((axisWronskian F J).eval x) ((axisWronskianOne F J).eval x)+
      F.eval (-x)*J.eval (-x)*max (f^2) (j^2)) ≤ (9/4)*pivotPairing F J q x
  rw [hm,hmax,hP,M.delta_eq]
  have hf := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2*S)
  linarith only [hf]

/-- The moment inequality holds at every positive point, including both sets of axis roots. -/
theorem moment_budget {n : ℕ} {c : ℝ[X]} (hc : c.Monic) (hd : c.natDegree=n)
    (hn : 1 ≤ n) (hs : IsHurwitz c) {x : ℝ} (hx : 0 < x) {q : ℝ}
    (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) :
    let F := evenAxis c
    let J := oddAxis c
    let f := F.eval x/F.eval (-x)
    let j := J.eval x/J.eval (-x)
    |q-delta F J x| *(2*min ((axisWronskian F J).eval x) ((axisWronskianOne F J).eval x)+
      F.eval (-x)*J.eval (-x)*max (f^2) (j^2)) ≤ (9/4)*pivotPairing F J q x := by
  let F := evenAxis c
  let J := oddAxis c
  have hF : F ≠ 0 := by
    intro e
    have h := evenAxis_coeff_zero_pos hc hs
    change 0 < F.coeff 0 at h
    simp [e] at h
  have hp := reflected_axes_pos hc hs (by omega : 1 ≤ c.natDegree) hx.le
  have hf : ContinuousAt (fun x ↦ F.eval x/F.eval (-x)) x :=
    F.continuous.continuousAt.div (F.continuous.comp continuous_neg).continuousAt hp.1.ne'
  have hj : ContinuousAt (fun x ↦ J.eval x/J.eval (-x)) x :=
    J.continuous.continuousAt.div (J.continuous.comp continuous_neg).continuousAt hp.2.ne'
  have hdel := delta_continuousAt hp.1.ne' hp.2.ne'
  let L (x : ℝ) := |q-delta F J x| *
    (2*min ((axisWronskian F J).eval x) ((axisWronskianOne F J).eval x)+F.eval (-x)*J.eval (-x)*
      max ((F.eval x/F.eval (-x))^2) ((J.eval x/J.eval (-x))^2))
  let R (x : ℝ) := (9/4)*pivotPairing F J q x
  have hL : ContinuousAt L x := by
    unfold L
    apply (continuousAt_const.sub hdel).abs.fun_mul
    apply ContinuousAt.fun_add
    · exact continuousAt_const.mul
        ((axisWronskian F J).continuous.continuousAt.min
          (axisWronskianOne F J).continuous.continuousAt)
    · exact ((F.continuous.comp continuous_neg).continuousAt.mul
        (J.continuous.comp continuous_neg).continuousAt).mul ((hf.pow 2).max (hj.pow 2))
  have hR : ContinuousAt R x := by
    unfold R pivotPairing
    fun_prop
  exact le_at_positive_of_off_finite (finite_setOf_isRoot hF) hx hL hR
    (fun y hy hey ↦ moment_budget_off_even hc hd hn hs hy hey hq₀ hq₁)

end
end SPR.General.RadiusBound
