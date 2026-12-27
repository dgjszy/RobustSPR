import SPR.General.RadiusBound.ResidueBudget
import SPR.General.RadiusBound.Boundary

/-!
# Four actual endpoint quotients

Each quotient is obtained by changing precisely one parity block of the
ordinary box. Both Wronskians pay the same derivative and reflection
costs after the extra factor of squared frequency has been canceled.
-/
namespace SPR.General.RadiusBound

open Polynomial
noncomputable section

/-- The smaller of the two nominal Wronskian values. -/
def minWronskian (F J : ℝ[X]) (x : ℝ) : ℝ :=
  min ((axisWronskian F J).eval x) ((axisWronskianOne F J).eval x)

/-- Both ordinary parity widths obey the derivative and reflected-magnitude budgets. -/
structure AxisBudgets (F J H V : ℝ[X]) (r C x : ℝ) : Prop where
  even_derivative : r*H.eval x*|(euler J).eval x-reflectedEuler J x*J.eval x| ≤
    C*minWronskian F J x
  odd_derivative : r*V.eval x*|(euler F).eval x-reflectedEuler F x*F.eval x| ≤
    C*minWronskian F J x
  even_reflection : r*H.eval x*|J.eval x| * (1-|J.eval x|/J.eval (-x)) ≤
    2*minWronskian F J x
  odd_reflection : r*V.eval x*|F.eval x| * (1-|F.eval x|/F.eval (-x)) ≤
    2*minWronskian F J x

private theorem factor_X_axis {N : ℕ} {J : ℝ[X]} {a : Fin N → ℝ}
    (hJ : J = C J.leadingCoeff * nodeProduct a) :
    X*J = C (X*J).leadingCoeff*nodeProduct (Fin.cons 0 a) := by
  have h : nodeProduct (Fin.cons (0 : ℝ) a)=X*nodeProduct a := by
    simp [nodeProduct, Fin.prod_univ_succ]
  rw [h, leadingCoeff_mul, leadingCoeff_X, one_mul]
  conv_lhs => rw [hJ]
  ring

private theorem X_axis_cancel {A : ℝ[X]} {x : ℝ} (hx : 0 < x)
    (hA : A.eval (-x) ≠ 0) :
    ((euler (X*A)).eval x-reflectedEuler (X*A) x*(X*A).eval x) =
      x*((euler A).eval x-reflectedEuler A x*A.eval x) := by
  simp [reflectedEuler, eval_euler, derivative_mul]
  field_simp [hx.ne',hA]
  ring

private theorem X_quotient_identities (F J : ℝ[X]) (x : ℝ) :
    x*quotientNumerator (X*J) F x = -x*(axisWronskianOne F J).eval x ∧
    x*quotientNumerator F (X*J) x = x*(axisWronskianOne F J).eval x := by
  constructor <;>
    simp only [axisWronskianOne,axisWronskian,quotientNumerator,eval_euler,derivative_mul,
      derivative_X,one_mul,eval_add,eval_sub,eval_mul,eval_X] <;> ring

private theorem quotient_identities (F J : ℝ[X]) (x : ℝ) :
    x*quotientNumerator J F x = -(axisWronskian F J).eval x ∧
    x*quotientNumerator F J x = (axisWronskian F J).eval x := by
  constructor <;> simp [axisWronskian,quotientNumerator,eval_euler] <;> ring

private theorem axis_budget_off_nodes {C : ℝ} (hC₀ : 0 ≤ C)
    (hC : ∀ {N : ℕ} {A U : ℝ[X]} {a : Fin N → ℝ},
      A = Polynomial.C A.leadingCoeff * nodeProduct a → Function.Injective a →
      (∀ j, 0 ≤ a j) → (∀ j, 0 ≤ U.coeff j) → U.natDegree ≤ N →
      ∀ {x : ℝ}, 0 < x → A.eval x ≠ 0 →
        U.eval x / |A.eval x| * |reflectedSlope A x| ≤
          C * x*∑ j, U.eval (a j) / (|A.derivative.eval (a j)| * (x - a j)^2))
    {n : ℕ} {c : ℝ[X]} (hc : c.Monic) (hd : c.natDegree = n) (hn : 3 ≤ n)
    (hs : IsHurwitz c) (h : Direction n) {r x : ℝ} (hr : 0 ≤ r)
    (hrR : r < hurwitzRadius c h) (hx : 0 < x)
    (hFx : (evenAxis c).eval x ≠ 0) (hJx : (oddAxis c).eval x ≠ 0) :
    AxisBudgets (evenAxis c) (oddAxis c) h.evenWidth h.oddWidth r C x := by
  let F := evenAxis c
  let J := oddAxis c
  let H := h.evenWidth
  let V := h.oddWidth
  let m := n/2
  let d := (n-1)/2
  let roots := axisRoots (by omega : 1 ≤ n) hc hd hs
  let a := roots.even
  let b := roots.odd
  let b₀ : Fin (d+1) → ℝ := Fin.cons 0 b
  have hm : F.natDegree=m := by simp [F,m,evenAxis_degree hc hs,hd]
  have hd' : J.natDegree=d := by dsimp only [J,d]; rw [oddAxis_degree hc hs (by omega),hd]
  have hFG : F ≠ 0 := fun e ↦ hFx (by rw [show evenAxis c=0 from e]; simp)
  have hJG : J ≠ 0 := fun e ↦ hJx (by rw [show oddAxis c=0 from e]; simp)
  have hXJ : X*J ≠ 0 := mul_ne_zero X_ne_zero hJG
  have hXfac : X*J = Polynomial.C (X*J).leadingCoeff*nodeProduct b₀ :=
    factor_X_axis roots.odd_factor
  have ha (j : Fin m) : x ≠ a j := fun e ↦ hFx (e ▸ eval_at_node_eq_zero roots.even_factor j)
  have hb (j : Fin d) : x ≠ b j := fun e ↦ hJx (e ▸ eval_at_node_eq_zero roots.odd_factor j)
  have hb₀ (j : Fin (d+1)) : x ≠ b₀ j := by
    cases j using Fin.cases with
    | zero => exact hx.ne'
    | succ i => exact hb i
  have hb₀pos (j : Fin (d+1)) : 0 ≤ b₀ j := by
    cases j using Fin.cases with
    | zero => exact le_rfl
    | succ i => exact (roots.odd_pos i).le
  have hb₀inj : Function.Injective b₀ := by
    intro i j he
    cases i using Fin.cases <;> cases j using Fin.cases
    · rfl
    · exact False.elim ((roots.odd_pos _).ne' he.symm)
    · exact False.elim ((roots.odd_pos _).ne' he)
    · exact congrArg Fin.succ (roots.odd_order.injective he)
  have hHdeg : H.natDegree ≤ d := h.evenWidth_degree_le
  have hVdeg : V.natDegree ≤ m := h.oddWidth_degree_le.trans (by dsimp [m]; omega)
  have hXVdeg : (X*V).natDegree ≤ m := by
    apply natDegree_mul_le.trans
    rw [natDegree_X]
    have he := h.oddWidth_degree_le
    dsimp [V,m]
    omega
  have hH₀ (j : ℕ) : 0 ≤ H.coeff j := by dsimp only [H]; rw [h.evenWidth_coeff]; exact h.coeff_nonneg _
  have hV₀ (j : ℕ) : 0 ≤ V.coeff j := by dsimp only [V]; rw [h.oddWidth_coeff]; exact h.coeff_nonneg _
  have hXV₀ (j : ℕ) : 0 ≤ (X*V).coeff j := by
    cases j with
    | zero => simp
    | succ j => rw [mul_comm X,coeff_mul_X]; exact hV₀ j
  have hstable : (box c h r hr).Stable :=
    ((mem_stableRadii_iff hc hd hs).2 ⟨hr,hrR⟩).choose_spec
  have hE (s : ℝ) (hσ : |s| ≤ 1) :
      ∃ p : ℝ[X], IsHurwitz p ∧ p.Monic ∧ p.natDegree=n ∧
        evenAxis p=F+Polynomial.C (r*s)*H ∧ oddAxis p=J := by
    let p := axisEndpoint c h r s 0
    have he := axisEndpoint_mem c h hr hσ (by norm_num : |(0:ℝ)|≤1)
    have haxes := axisEndpoint_axes hc hd h r s 0
    refine ⟨p,hstable p he,he.1,he.2.1,haxes.1,?_⟩
    simpa using haxes.2
  have hO (s : ℝ) (hσ : |s| ≤ 1) :
      ∃ p : ℝ[X], IsHurwitz p ∧ p.Monic ∧ p.natDegree=n ∧
        evenAxis p=F ∧ oddAxis p=J+Polynomial.C (r*s)*V := by
    let p := axisEndpoint c h r 0 s
    have ho := axisEndpoint_mem c h hr (by norm_num : |(0:ℝ)|≤1) hσ
    have haxes := axisEndpoint_axes hc hd h r 0 s
    refine ⟨p,hstable p ho,ho.1,ho.2.1,?_,haxes.2⟩
    simpa using haxes.1
  have hEres (s : ℝ) (hs' : |s| ≤ 1) (j : Fin d) :
      0 ≤ residue J (F+Polynomial.C (r*s)*H) b j := by
    obtain ⟨p,hp,_,hpn,he,ho⟩ := hE s hs'
    have hz : (oddAxis p).eval (b j)=0 := ho.symm ▸ eval_at_node_eq_zero roots.odd_factor j
    have hsign := residue_even_odd_pos hp (by omega : 1 ≤ p.natDegree) (roots.odd_pos j) hz
    rw [he,ho] at hsign
    exact hsign.le
  have hEXres (s : ℝ) (hs' : |s| ≤ 1) (j : Fin (d+1)) :
      0 ≤ residue (X*J) (F+Polynomial.C (r*s)*H) b₀ j := by
    obtain ⟨p,hp,hpm,hpn,he,ho⟩ := hE s hs'
    cases j using Fin.cases with
    | zero =>
      have hF := evenAxis_coeff_zero_pos hpm hp
      have hJ := oddAxis_coeff_zero_pos hpm hp (by omega : 1 ≤ p.natDegree)
      rw [he] at hF
      rw [ho] at hJ
      change 0 ≤ (F+Polynomial.C (r*s)*H).eval 0/(X*J).derivative.eval 0
      have hder : (X*J).derivative.eval 0 = J.eval 0 := by simp [derivative_mul]
      rw [hder]
      exact div_nonneg (by rw [← coeff_zero_eq_eval_zero]; exact hF.le)
        (by rw [← coeff_zero_eq_eval_zero]; exact hJ.le)
    | succ j =>
      have hz : J.eval (b j)=0 := eval_at_node_eq_zero roots.odd_factor j
      have h := hEres s hs' j
      change 0 ≤ (F+Polynomial.C (r*s)*H).eval (b j)/(X*J).derivative.eval (b j)
      have hder : (X*J).derivative.eval (b j) = b j*J.derivative.eval (b j) := by
        simp [derivative_mul,hz]
      rw [hder]
      rw [div_mul_eq_div_div_swap]
      exact div_nonneg h (roots.odd_pos j).le
  have hOres (s : ℝ) (hs' : |s| ≤ 1) (j : Fin m) :
      residue F (J+Polynomial.C (r*s)*V) a j ≤ 0 := by
    obtain ⟨p,hp,_,hpn,he,ho⟩ := hO s hs'
    have hz : (evenAxis p).eval (a j)=0 := he.symm ▸ eval_at_node_eq_zero roots.even_factor j
    have hsign := residue_odd_even_neg hp (by omega : 1 ≤ p.natDegree) (roots.even_pos j) hz
    rw [he,ho] at hsign
    exact hsign.le
  have hOXres (s : ℝ) (hs' : |s| ≤ 1) (j : Fin m) :
      residue F (X*J+Polynomial.C (r*s)*(X*V)) a j ≤ 0 := by
    have he : X*J+Polynomial.C (r*s)*(X*V)=X*(J+Polynomial.C (r*s)*V) := by ring
    rw [he,residue,eval_mul,eval_X,mul_div_assoc]
    exact mul_nonpos_of_nonneg_of_nonpos (roots.even_pos j).le (hOres s hs' j)
  have hminus (B U : ℝ[X]) : B+Polynomial.C (r*(-1))*U=B-Polynomial.C r*U := by
    rw [mul_neg_one, map_neg, neg_mul, sub_eq_add_neg]
  have hWr := nominal_wronskians_pos hc hd (by omega) hs hx
  have hR := reflected_axes_pos hc hs (by omega : 1 ≤ c.natDegree) hx.le
  have hsJ : 1*(F.coeff (d+1)/J.leadingCoeff) ≤ 0 := by
    have hJlead : J.leadingCoeff=(-1)^d*c.coeff (2*d+1) := by
      rw [leadingCoeff,hd',coeff_oddAxis]
    dsimp only [F]
    rw [hJlead,coeff_evenAxis,pow_succ,mul_neg_one,neg_mul,neg_div]
    have hh := Hurwitz.hurwitz_coeff_pos hs (by rw [hc.leadingCoeff]; norm_num) (2*d+1)
      (by dsimp [d]; omega)
    rw [mul_div_mul_left _ _ (pow_ne_zero _ (by norm_num : (-1:ℝ)≠0)), one_mul]
    exact neg_nonpos.mpr (div_nonneg (hurwitz_coeff_nonneg hc hs _) hh.le)
  have hsF : -1*((X*J).coeff (m+1)/F.leadingCoeff) ≤ 0 := by
    have hFlead : F.leadingCoeff=(-1)^m*c.coeff (2*m) := by
      rw [leadingCoeff,hm,coeff_evenAxis]
    dsimp only [J]
    rw [hFlead,mul_comm X,coeff_mul_X,coeff_oddAxis,
      mul_div_mul_left _ _ (pow_ne_zero _ (by norm_num : (-1:ℝ)≠0)), neg_one_mul]
    exact neg_nonpos.mpr (div_nonneg (hurwitz_coeff_nonneg hc hs _) (hurwitz_coeff_nonneg hc hs _))
  have hmB : F.natDegree ≤ d+1 := by rw [hm]; dsimp [m,d]; omega
  have hdB : J.natDegree ≤ m := by rw [hd']; dsimp [m,d]; omega
  have hXD : (X*J).natDegree ≤ m+1 :=
    natDegree_mul_le.trans (by rw [natDegree_X]; omega)
  have e₀ := endpoint_width_budgets hC hC₀ roots.odd_factor hJG roots.odd_order.injective
    (fun j ↦ (roots.odd_pos j).le) hmB hHdeg hH₀ hx hb hr (Or.inl rfl) hsJ
    (fun j ↦ by simpa using hEres 1 (by norm_num) j)
    (fun j ↦ by simpa only [hminus,one_mul] using hEres (-1) (by norm_num) j)
  have e₁ := endpoint_width_budgets hC hC₀ hXfac hXJ hb₀inj hb₀pos
    (hmB.trans (by omega)) (hHdeg.trans (by omega)) hH₀ hx hb₀ hr (Or.inl rfl)
    (by rw [coeff_eq_zero_of_natDegree_lt (by omega : F.natDegree < d+1+1),zero_div,mul_zero])
    (fun j ↦ by simpa using hEXres 1 (by norm_num) j)
    (fun j ↦ by simpa only [hminus,one_mul] using hEXres (-1) (by norm_num) j)
  have o₀ := endpoint_width_budgets hC hC₀ roots.even_factor hFG roots.even_order.injective
    (fun j ↦ (roots.even_pos j).le) (hdB.trans (by omega)) hVdeg hV₀ hx ha hr (Or.inr rfl)
    (by rw [coeff_eq_zero_of_natDegree_lt (by omega : J.natDegree < m+1),zero_div,mul_zero])
    (fun j ↦ by simpa using hOres 1 (by norm_num) j)
    (fun j ↦ by simpa only [hminus,neg_one_mul,neg_nonneg] using hOres (-1) (by norm_num) j)
  have o₁ := endpoint_width_budgets hC hC₀ roots.even_factor hFG roots.even_order.injective
    (fun j ↦ (roots.even_pos j).le) hXD hXVdeg hXV₀ hx ha hr (Or.inr rfl) hsF
    (fun j ↦ by simpa using hOXres 1 (by norm_num) j)
    (fun j ↦ by simpa only [hminus,neg_one_mul,neg_nonneg] using hOXres (-1) (by norm_num) j)
  let W₀ := (axisWronskian F J).eval x
  let W₁ := (axisWronskianOne F J).eval x
  have hW₀ : 0 < W₀ := hWr.1
  have hW₁ : 0 < W₁ := hWr.2
  have hjR : 0 < J.eval (-x) := hR.2
  have hfR : 0 < F.eval (-x) := hR.1
  have hqE₀ : x*|quotientNumerator J F x|=W₀ := by
    calc
      x*|quotientNumerator J F x| = |x*quotientNumerator J F x| := by
        rw [abs_mul,abs_of_pos hx]
      _ = _ := by
        rw [show x*quotientNumerator J F x = -W₀ from
      (quotient_identities F J x).1, abs_neg, abs_of_pos hW₀]
  have hqO₀ : x*|quotientNumerator F J x|=W₀ := by
    calc
      x*|quotientNumerator F J x| = |x*quotientNumerator F J x| := by
        rw [abs_mul,abs_of_pos hx]
      _ = _ := by
        rw [show x*quotientNumerator F J x = W₀ from
      (quotient_identities F J x).2, abs_of_pos hW₀]
  have hqE₁ : x*|quotientNumerator (X*J) F x|=x*W₁ := by
    calc
      x*|quotientNumerator (X*J) F x| = |x*quotientNumerator (X*J) F x| := by
        rw [abs_mul,abs_of_pos hx]
      _ = _ := by
        rw [show x*quotientNumerator (X*J) F x = -x*W₁ from
      (X_quotient_identities F J x).1, abs_mul, abs_neg, abs_of_pos hx, abs_of_pos hW₁]
  have hqO₁ : x*|quotientNumerator F (X*J) x|=x*W₁ := by
    calc
      x*|quotientNumerator F (X*J) x| = |x*quotientNumerator F (X*J) x| := by
        rw [abs_mul,abs_of_pos hx]
      _ = _ := by
        rw [show x*quotientNumerator F (X*J) x = x*W₁ from
      (X_quotient_identities F J x).2, abs_mul, abs_of_pos hx, abs_of_pos hW₁]
  have hJrat : |(X*J).eval x|/|(X*J).eval (-x)| = |J.eval x|/J.eval (-x) := by
    simp only [eval_mul,eval_X,abs_mul,abs_neg,abs_of_pos hx,abs_of_pos hjR]
    exact mul_div_mul_left _ _ hx.ne'
  have e₁a := e₁.1
  rw [X_axis_cancel hx hjR.ne', abs_mul,abs_of_pos hx, mul_assoc C, hqE₁] at e₁a
  have e₁b := e₁.2
  have hXJabs : |(X*J).eval x| = x*|J.eval x| := by rw [eval_mul,eval_X,abs_mul,abs_of_pos hx]
  rw [hJrat,hXJabs, mul_assoc (2:ℝ),hqE₁] at e₁b
  have o₁a := o₁.1
  rw [eval_mul,eval_X,mul_assoc C,hqO₁] at o₁a
  have o₁b := o₁.2
  rw [eval_mul,eval_X,mul_assoc (2:ℝ),hqO₁,abs_of_pos hfR] at o₁b
  refine ⟨?_,?_,?_,?_⟩
  · rw [minWronskian,mul_min_of_nonneg _ _ hC₀]
    apply le_min
    · have hh := e₀.1
      change r*H.eval x*|(euler J).eval x-reflectedEuler J x*J.eval x| ≤
        C*x*|quotientNumerator J F x| at hh
      rw [mul_assoc C x,hqE₀] at hh
      exact hh
    · apply le_of_mul_le_mul_left _ hx
      nlinarith only [e₁a]
  · rw [minWronskian,mul_min_of_nonneg _ _ hC₀]
    apply le_min
    · have hh := o₀.1
      change r*V.eval x*|(euler F).eval x-reflectedEuler F x*F.eval x| ≤
        C*x*|quotientNumerator F J x| at hh
      rw [mul_assoc C x,hqO₀] at hh
      exact hh
    · apply le_of_mul_le_mul_left _ hx
      nlinarith only [o₁a]
  · rw [minWronskian,mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
    apply le_min
    · have hh := e₀.2
      change r*H.eval x*|J.eval x| * (1-|J.eval x|/|J.eval (-x)|) ≤
        2*x*|quotientNumerator J F x| at hh
      rw [abs_of_pos hjR,mul_assoc (2:ℝ),hqE₀] at hh
      exact hh
    · apply le_of_mul_le_mul_left _ hx
      nlinarith only [e₁b]
  · rw [minWronskian,mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
    apply le_min
    · have hh := o₀.2
      change r*V.eval x*|F.eval x| * (1-|F.eval x|/|F.eval (-x)|) ≤
        2*x*|quotientNumerator F J x| at hh
      rw [abs_of_pos hfR,mul_assoc (2:ℝ),hqO₀] at hh
      exact hh
    · apply le_of_mul_le_mul_left _ hx
      nlinarith only [o₁b]

/-- A common constant below 131 / 50 pays the two derivative costs for
all actual ordinary widths, including at the supremal stable radius. -/
theorem axis_budgets :
    ∃ C : ℝ, 0 < C ∧ C < 131/50 ∧
      ∀ {n : ℕ} {c : ℝ[X]}, c.Monic → c.natDegree=n → 3 ≤ n → IsHurwitz c →
        ∀ (h : Direction n) {x : ℝ}, 0 < x →
          AxisBudgets (evenAxis c) (oddAxis c) h.evenWidth h.oddWidth (hurwitzRadius c h) C x := by
  obtain ⟨C,hC₀,hC₁,hC⟩ := reflectedSlope_residue_bound
  refine ⟨C,hC₀,hC₁,?_⟩
  intro n c hc hd hn hs h x hx
  let F := evenAxis c
  let J := oddAxis c
  let H := h.evenWidth
  let V := h.oddWidth
  let W (x : ℝ) := minWronskian F J x
  have hf : F ≠ 0 := by
    intro e
    have hh := evenAxis_coeff_zero_pos hc hs
    change 0 < F.coeff 0 at hh
    simp [e] at hh
  have hj : J ≠ 0 := by
    intro e
    have hh := oddAxis_coeff_zero_pos hc hs (by omega : 1 ≤ c.natDegree)
    change 0 < J.coeff 0 at hh
    simp [e] at hh
  let S := {y : ℝ | F.IsRoot y} ∪ {y : ℝ | J.IsRoot y}
  have hS : S.Finite := (finite_setOf_isRoot hf).union (finite_setOf_isRoot hj)
  have ho (r : ℝ) (hr : 0 ≤ r) (hrR : r < hurwitzRadius c h)
      (y : ℝ) (hy : 0 < y) (hyS : y ∉ S) : AxisBudgets F J H V r C y := by
    have hh : F.eval y ≠ 0 ∧ J.eval y ≠ 0 := by
      simpa [S, Polynomial.IsRoot] using hyS
    exact axis_budget_off_nodes hC₀.le hC hc hd hn hs h hr hrR hy hh.1 hh.2
  let E (y : ℝ) := H.eval y*|(euler J).eval y-reflectedEuler J y*J.eval y|
  let O (y : ℝ) := V.eval y*|(euler F).eval y-reflectedEuler F y*F.eval y|
  let HE (y : ℝ) := H.eval y*|J.eval y| * (1-|J.eval y|/J.eval (-y))
  let VO (y : ℝ) := V.eval y*|F.eval y| * (1-|F.eval y|/F.eval (-y))
  have hp := reflected_axes_pos hc hs (by omega : 1 ≤ c.natDegree) hx.le
  have hf' : F.eval (-x) ≠ 0 := hp.1.ne'
  have hj' : J.eval (-x) ≠ 0 := hp.2.ne'
  have hcontW : ContinuousAt W x := by
    unfold W minWronskian
    exact (axisWronskian F J).continuous.continuousAt.min
      (axisWronskianOne F J).continuous.continuousAt
  have hre (A : ℝ[X]) (hA : A.eval (-x) ≠ 0) :
      ContinuousAt (reflectedEuler A) x := by
    unfold reflectedEuler
    exact ((continuous_id.mul (A.derivative.continuous.comp continuous_neg)).continuousAt.div
      (A.continuous.comp continuous_neg).continuousAt hA).neg
  have hE : ContinuousAt E x := H.continuous.continuousAt.mul
    ((euler J).continuous.continuousAt.sub ((hre J hj').mul J.continuous.continuousAt)).abs
  have hO : ContinuousAt O x := V.continuous.continuousAt.mul
    ((euler F).continuous.continuousAt.sub ((hre F hf').mul F.continuous.continuousAt)).abs
  have hHE : ContinuousAt HE x := (H.continuous.continuousAt.mul J.continuous.continuousAt.abs).mul
    (continuousAt_const.sub (J.continuous.continuousAt.abs.div
      (J.continuous.comp continuous_neg).continuousAt hj'))
  have hVO : ContinuousAt VO x := (V.continuous.continuousAt.mul F.continuous.continuousAt.abs).mul
    (continuousAt_const.sub (F.continuous.continuousAt.abs.div
      (F.continuous.comp continuous_neg).continuousAt hf'))
  have hh₀ : 0 ≤ H.eval x := (abs_nonneg _).trans (eval_abs_neg_le (U := H)
    (fun j ↦ by rw [h.evenWidth_coeff]; exact h.coeff_nonneg _) hx.le)
  have hv₀ : 0 ≤ V.eval x := (abs_nonneg _).trans (eval_abs_neg_le (U := V)
    (fun j ↦ by rw [h.oddWidth_coeff]; exact h.coeff_nonneg _) hx.le)
  have ha := axes_abs_le_reflected hc hs hx.le
  have hf₁ : 0 ≤ 1-|F.eval x|/F.eval (-x) := sub_nonneg.mpr ((div_le_one hp.1).mpr ha.1)
  have hj₁ : 0 ≤ 1-|J.eval x|/J.eval (-x) := sub_nonneg.mpr ((div_le_one hp.2).mpr ha.2)
  have finish (L : ℝ → ℝ) (k : ℝ) (hL : ContinuousAt L x) (hx₀ : 0 ≤ L x)
      (hLk : ∀ r, 0 ≤ r → r < hurwitzRadius c h → ∀ y,
        0 < y → y ∉ S → r*L y ≤ k*W y) : hurwitzRadius c h*L x ≤ k*W x := by
    apply mul_hurwitzRadius_le hc hd hs hx₀
    intro r hr hrR
    exact le_at_positive_of_off_finite hS hx (continuousAt_const.mul hL)
      (continuousAt_const.mul hcontW) (hLk r hr hrR)
  refine ⟨?_,?_,?_,?_⟩
  · have he := finish E C hE (mul_nonneg hh₀ (abs_nonneg _))
      (fun r hr hrR y hy hyS ↦ by simpa only [E,← mul_assoc] using
        (ho r hr hrR y hy hyS).even_derivative)
    simpa only [E,← mul_assoc] using he
  · have he := finish O C hO (mul_nonneg hv₀ (abs_nonneg _))
      (fun r hr hrR y hy hyS ↦ by simpa only [O,← mul_assoc] using
        (ho r hr hrR y hy hyS).odd_derivative)
    simpa only [O,← mul_assoc] using he
  · have he := finish HE 2 hHE (mul_nonneg (mul_nonneg hh₀ (abs_nonneg _)) hj₁)
      (fun r hr hrR y hy hyS ↦ by simpa only [HE,← mul_assoc] using
        (ho r hr hrR y hy hyS).even_reflection)
    simpa only [HE,← mul_assoc] using he
  · have he := finish VO 2 hVO (mul_nonneg (mul_nonneg hv₀ (abs_nonneg _)) hf₁)
      (fun r hr hrR y hy hyS ↦ by simpa only [VO,← mul_assoc] using
        (ho r hr hrR y hy hyS).odd_reflection)
    simpa only [VO,← mul_assoc] using he

end
end SPR.General.RadiusBound
