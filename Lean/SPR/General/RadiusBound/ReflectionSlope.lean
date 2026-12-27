import SPR.General.RadiusBound.TraceBound
import SPR.General.RadiusBound.PartialFractions

/-!
# Reflected logarithmic slopes and actual polynomial residues

The change of variable sends each physical root to a real pole outside
the interval between the two reciprocal endpoints. The normalized
residues retain the absolute weights of the original polynomial.
-/
namespace SPR.General.RadiusBound

open Polynomial Complex
noncomputable section

/-- The difference between the logarithmic slopes at a point and its reflection. -/
def reflectedSlope (A : ℝ[X]) (x : ℝ) : ℝ :=
  x*(A.derivative.eval x/A.eval x+A.derivative.eval (-x)/A.eval (-x))

private def reciprocalPole (x a : ℝ) : ℝ := (a+x)/(a-x)

private def mobius (x : ℝ) (z : ℂ) : ℂ := (x : ℂ)*(1+z)/(1-z)

private theorem reflectionPole_abs {x a : ℝ} (hx : 0 < x) (ha : 0 ≤ a) (hne : x ≠ a) :
    1 ≤ |reciprocalPole x a| := by
  rw [reciprocalPole, abs_div, le_div_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hne.symm)), one_mul,
    abs_of_nonneg (add_nonneg ha hx.le)]
  exact abs_le.mpr ⟨by linarith only [ha], by linarith only [hx]⟩

private theorem one_sub_pole_ne (u : ℝ) {z : ℂ} (hz : 0 < z.im) :
    1-(u : ℂ)*z ≠ 0 := by
  by_cases hu : u=0
  · simp [hu]
  · intro e
    have he := congrArg Complex.im e
    simp [Complex.mul_im, hu, hz.ne'] at he

private theorem mobius_difference {x a : ℝ} (ha : x ≠ a) {z : ℂ} (hz : 1 - z ≠ 0) :
    mobius x z-(a : ℂ) = ((x : ℂ)-(a : ℂ))*(1-(reciprocalPole x a : ℂ)*z)/(1-z) := by
  have h : (a : ℂ)-(x : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr ha.symm
  unfold mobius reciprocalPole
  push_cast
  field_simp [h,hz]
  ring

private theorem mapped_factor {N : ℕ} {A : ℝ[X]} {a : Fin N → ℝ}
    (hA : A = C A.leadingCoeff * nodeProduct a) :
    A.map Complex.ofRealHom =
      C (A.leadingCoeff : ℂ)*nodeProduct (fun j ↦ (a j : ℂ)) := by
  conv_lhs => rw [hA]
  simp [nodeProduct, Polynomial.map_prod]

private theorem prefactor_eq {N : ℕ} {A : ℝ[X]} {a : Fin N → ℝ}
    (hA : A = C A.leadingCoeff * nodeProduct a) {x : ℝ} (hx : 0 < x)
    (hAn : A.eval x ≠ 0) (hax : ∀ j, x ≠ a j)
    (l : ℕ) (hl : l ≤ N) {z : ℂ} (hz : 0 < z.im) :
    (mobius x z)^l/(A.map Complex.ofRealHom).eval (mobius x z) /
       ((x : ℂ)^l/((A.eval x : ℝ) : ℂ)) =
      (1+z)^l*(1-z)^(N-l)/(∏ j, (1-(reciprocalPole x (a j) : ℂ)*z)) := by
  have h₁ : 1-z ≠ 0 := by simpa using one_sub_pole_ne 1 hz
  have hprod : (∏ j, (1-(reciprocalPole x (a j) : ℂ)*z)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ one_sub_pole_ne _ hz
  have hX : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have hAX : ((A.eval x : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hAn
  have he : (A.map Complex.ofRealHom).eval (mobius x z) =
      ((A.eval x : ℝ) : ℂ)*(∏ j, (1-(reciprocalPole x (a j) : ℂ)*z))/(1-z)^N := by
    rw [mapped_factor hA, eval_mul, eval_C, eval_nodeProduct]
    simp_rw [mobius_difference (hax _) h₁]
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    have h : ((A.eval x : ℝ) : ℂ) = (A.leadingCoeff : ℂ)*∏ j, ((x : ℂ)-(a j : ℂ)) := by
      conv_lhs => rw [hA]
      simp [eval_nodeProduct]
    rw [h]
    ring
  rw [he, mobius, div_pow, mul_pow]
  have hp : (1-z)^N = (1-z)^l*(1-z)^(N-l) := by
    rw [← pow_add, Nat.add_sub_of_le hl]
  rw [hp]
  field_simp [hX,hAX,hprod,h₁]

private theorem eval_map_real (A : ℝ[X]) (x : ℝ) :
    (A.map Complex.ofRealHom).eval (x : ℂ) = ((A.eval x : ℝ) : ℂ) :=
  eval_map_apply Complex.ofRealHom x

private theorem partialFraction_power_eval {N : ℕ} {A : ℝ[X]} {a : Fin N → ℝ}
    (hA : A = C A.leadingCoeff * nodeProduct a) (hAn : A ≠ 0)
    (ha : Function.Injective a) (l : ℕ) (hl : l ≤ N) :
    ∃ q : ℝ, ∀ z : ℂ, (A.map Complex.ofRealHom).eval z ≠ 0 →
      z^l/(A.map Complex.ofRealHom).eval z =
        (q : ℂ)+∑ j, ((residue A (X^l) a j : ℝ) : ℂ)/(z-(a j : ℂ)) := by
  have hd : (X^l : ℝ[X]).natDegree ≤ Fintype.card (Fin N)+0 := by simpa using hl
  obtain ⟨Q,hQ,hEq⟩ := partialFraction_polynomial_of_degree hAn ha hA hd
  refine ⟨Q.coeff 0, fun z hz ↦ ?_⟩
  have hmap := congrArg (Polynomial.map Complex.ofRealHom) hEq
  have hQ' := eq_C_of_natDegree_le_zero hQ
  have hm := mapped_factor hA
  have hLC : (A.map Complex.ofRealHom).leadingCoeff = (A.leadingCoeff : ℂ) := by
    exact leadingCoeff_map_of_injective (f := Complex.ofRealHom) ofReal_injective A
  have hr (i : Fin N) :
      residue (A.map Complex.ofRealHom) ((X^l : ℝ[X]).map Complex.ofRealHom)
          (fun j ↦ (a j : ℂ)) i = ((residue A (X^l) a i : ℝ) : ℂ) := by
    simp only [residue, derivative_map, eval_map_real, Complex.ofReal_div]
  rw [hQ'] at hmap
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_sum] at hmap
  have hom (i : Fin N) : (nodeOmit a i).map Complex.ofRealHom =
      nodeOmit (fun j ↦ (a j : ℂ)) i := by simp [nodeOmit, Polynomial.map_prod]
  simp only [hom] at hmap
  have he := partialFraction_eval (show A.map Complex.ofRealHom =
      C (A.map Complex.ofRealHom).leadingCoeff*nodeProduct (fun j ↦ (a j : ℂ)) by rw [hLC,hm])
    (show (X^l : ℝ[X]).map Complex.ofRealHom = A.map Complex.ofRealHom*C (Q.coeff 0 : ℂ) +
      ∑ i, C ((A.map Complex.ofRealHom).leadingCoeff*
        residue (A.map Complex.ofRealHom) ((X^l : ℝ[X]).map Complex.ofRealHom)
          (fun j ↦ (a j : ℂ)) i)*nodeOmit (fun j ↦ (a j : ℂ)) i by
      simp only [hLC, hr]
      simpa using hmap) hz
  simp only [hr] at he
  simpa using he

private theorem normalized_fractions {N : ℕ} {A : ℝ[X]} {a : Fin N → ℝ}
    (hA : A = C A.leadingCoeff * nodeProduct a) (ha : Function.Injective a)
    {x : ℝ} (hx : 0 < x) (hAn : A.eval x ≠ 0) (hax : ∀ j, x ≠ a j)
    (l : ℕ) (hl : l ≤ N) {z : ℂ} (hz : 0 < z.im) :
    (mobius x z)^l/(A.map Complex.ofRealHom).eval (mobius x z) /
       ((x : ℂ)^l/((A.eval x : ℝ) : ℂ)) =
      1+∑ j, (((-2*x*A.eval x/x^l)*residue A (X^l) a j/(x-a j)^2 : ℝ) : ℂ)*
        traceKernel z (reciprocalPole x (a j)) := by
  obtain ⟨q,hq⟩ := partialFraction_power_eval hA (by
    intro e
    simp [e] at hAn) ha l hl
  let A' := A.map Complex.ofRealHom
  have h₁ : 1-z ≠ 0 := by simpa using one_sub_pole_ne 1 hz
  have hAz : A'.eval (mobius x z) ≠ 0 := by
    dsimp only [A']
    rw [mapped_factor hA, eval_mul, eval_C, eval_nodeProduct]
    apply mul_ne_zero
    · apply ofReal_ne_zero.mpr
      intro e
      have hzero : A = 0 := hA.trans (by rw [e, map_zero, zero_mul])
      exact hAn (by simp [hzero])
    · apply Finset.prod_ne_zero_iff.mpr
      intro j _
      rw [mobius_difference (hax j) h₁]
      exact div_ne_zero (mul_ne_zero (by exact_mod_cast sub_ne_zero.mpr (hax j))
        (one_sub_pole_ne _ hz)) h₁
  have hAx : A'.eval (x : ℂ) ≠ 0 := by
    simpa only [A', eval_map_real] using ofReal_ne_zero.mpr hAn
  have hX : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have hAX : ((A.eval x : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hAn
  have hu := hq (mobius x z) hAz
  have hv := hq (x : ℂ) hAx
  simp only [eval_map_real] at hv
  let D := (x : ℂ)^l/((A.eval x : ℝ) : ℂ)
  have hD : D ≠ 0 := div_ne_zero (pow_ne_zero _ hX) hAX
  have hdiff : (mobius x z)^l/A'.eval (mobius x z)-D =
      ∑ j, (((residue A (X^l) a j : ℝ) : ℂ)/(mobius x z-(a j : ℂ))-
        ((residue A (X^l) a j : ℝ) : ℂ)/((x : ℂ)-(a j : ℂ))) := by
    rw [hu, show D = _ from hv, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  change (mobius x z)^l/A'.eval (mobius x z)/D = _
  calc
    _ = 1+((mobius x z)^l/A'.eval (mobius x z)-D)/D := by
      rw [sub_div, div_self hD]
      ring
    _ = _ := by
      rw [hdiff, Finset.sum_div]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      have hj : (x : ℂ)-(a j : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr (hax j)
      rw [mobius_difference (hax j) h₁, traceKernel]
      dsimp only [D]
      have he : (reciprocalPole x (a j) : ℂ)-1 = -2*(x : ℂ)/((x : ℂ)-(a j : ℂ)) := by
        unfold reciprocalPole
        push_cast
        field_simp [show (a j : ℂ)-(x : ℂ) ≠ 0 from sub_ne_zero.mpr (sub_ne_zero.mp hj).symm,hj]
        ring
      let u := (reciprocalPole x (a j) : ℂ)
      let Δ := (x : ℂ)-(a j : ℂ)
      let r := ((residue A (X^l) a j : ℝ) : ℂ)
      have hu : 1-u*z ≠ 0 := one_sub_pole_ne _ hz
      have hf : r/(Δ*(1-u*z)/(1-z))-r/Δ =
          r*((u-1)*z)/(Δ*(1-u*z)) := by
        field_simp [show Δ ≠ 0 from hj, hu,h₁]
        ring
      change (r/(Δ*(1-u*z)/(1-z))-r/Δ)/_ = _
      rw [hf, show u-1 = -2*(x : ℂ)/Δ from he]
      simp only [ofReal_div, ofReal_mul, ofReal_neg, ofReal_ofNat, ofReal_sub, ofReal_pow]
      change (r*((-2*(x : ℂ)/Δ)*z)/(Δ*(1-u*z)))/_ =
        ((-2*(x : ℂ)*((A.eval x : ℝ) : ℂ)/(x : ℂ)^l)*r/Δ^2)*(z/(1-u*z))
      field_simp [show Δ ≠ 0 from hj, hu,hX,hAX]

private theorem deriv_eval_ratio {N : ℕ} {A : ℝ[X]} {a : Fin N → ℝ}
    (hA : A = C A.leadingCoeff * nodeProduct a) {x : ℝ}
    (hx : A.eval x ≠ 0) (ha : ∀ j, x ≠ a j) :
    A.derivative.eval x/A.eval x = ∑ j, 1/(x-a j) := by
  have he : (nodeProduct a).derivative = ∑ j, nodeOmit a j := by
    unfold nodeProduct nodeOmit
    rw [derivative_prod_finset]
    simp
  have hder : A.derivative = C A.leadingCoeff*∑ j, nodeOmit a j := by
    conv_lhs => rw [hA]
    rw [derivative_C_mul, he]
  rw [hder, eval_mul, eval_C, eval_finsetSum, Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  have h : A.eval x = A.leadingCoeff*(x-a j)*(nodeOmit a j).eval x := by
    conv_lhs => rw [hA, ← nodeOmit_factor a j]
    simp
    ring
  apply (div_eq_div_iff hx (sub_ne_zero.mpr (ha j))).mpr
  rw [h]
  ring

private theorem eval_ne_off_nodes {N : ℕ} {A : ℝ[X]} {a : Fin N → ℝ}
    (hA : A = C A.leadingCoeff * nodeProduct a) (hAn : A ≠ 0) {x : ℝ}
    (hx : ∀ j, x ≠ a j) : A.eval x ≠ 0 := by
  rw [show A.eval x = A.leadingCoeff*∏ j, (x-a j) by
    conv_lhs => rw [hA]
    simp [eval_nodeProduct]]
  exact mul_ne_zero (leadingCoeff_ne_zero.mpr hAn)
    (Finset.prod_ne_zero_iff.mpr fun j _ ↦ sub_ne_zero.mpr (hx j))

private theorem trace_reflection {N : ℕ} {A : ℝ[X]} {a : Fin N → ℝ}
    (hA : A = C A.leadingCoeff * nodeProduct a) {x : ℝ} (hx : 0 < x)
    (hAn : A.eval x ≠ 0) (hax : ∀ j, x ≠ a j) (ha : ∀ j, 0 ≤ a j) :
    (∑ j, (1/reciprocalPole x (a j)-reciprocalPole x (a j))) = 2*reflectedSlope A x := by
  have hneg (j : Fin N) : -x ≠ a j := ne_of_lt (by linarith only [hx, ha j])
  have hA' : A ≠ 0 := by intro e; simp [e] at hAn
  have hnx := eval_ne_off_nodes hA hA' hneg
  rw [reflectedSlope, deriv_eval_ratio hA hAn hax, deriv_eval_ratio hA hnx hneg,
    ← Finset.sum_add_distrib, ← mul_assoc, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hp : a j+x ≠ 0 := (add_pos_of_nonneg_of_pos (ha j) hx).ne'
  unfold reciprocalPole
  field_simp [sub_ne_zero.mpr (hax j), sub_ne_zero.mpr (hax j).symm,
    sub_ne_zero.mpr (hneg j), hp]
  ring

private theorem log_product_exp {N : ℕ} (v : Fin N → ℝ) {z : ℂ}
    (hz : 0 < z.im) (l : ℕ) (s : Fin (N + 2) → ℝ)
    (u : Fin (N + 2) → ℝ) (hs : s = Fin.cons (-(l : ℝ))
      (Fin.cons (-((N - l : ℕ) : ℝ)) fun _ ↦ 1))
    (hu : u = Fin.cons (-1) (Fin.cons 1 v)) :
    exp (traceLog s u z) = (1+z)^l*(1-z)^(N-l)/(∏ j, (1-(v j : ℂ)*z)) := by
  subst s u
  unfold traceLog
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Complex.ofReal_neg, Complex.ofReal_natCast,
    Complex.ofReal_one, neg_neg, neg_one_mul, Complex.exp_add, Complex.exp_nat_mul]
  rw [Complex.exp_sum]
  have h₁ : 1-z ≠ 0 := by simpa using one_sub_pole_ne 1 hz
  have h₂ : 1+z ≠ 0 := by simpa using one_sub_pole_ne (-1) hz
  simp [neg_mul, h₁, h₂, Complex.exp_neg, Complex.exp_log, one_sub_pole_ne, hz, div_eq_mul_inv]
  ring

private theorem monomial_reflection_bound {C : ℝ}
    (hC : ∀ {N P : ℕ} (s v : Fin N → ℝ) (u d : Fin P → ℝ),
      (∑ j, s j = 0) → (∀ j, 1 ≤ |v j|) → (∀ j, 0 ≤ s j ∨ |v j| = 1) →
      (∑ j, s j * v j = ∑ j, d j) →
      (∀ z : ℂ, 0 < z.im →
        exp (traceLog s v z) = 1+∑ j, (d j : ℂ)*traceKernel z (u j)) →
      |∑ j, s j*(1/v j-v j)| ≤ C*∑ j, |d j|)
    {N : ℕ} {A : ℝ[X]} {a : Fin N → ℝ} (hA : A = Polynomial.C A.leadingCoeff*nodeProduct a)
    (ha : Function.Injective a) (ha₀ : ∀ j, 0 ≤ a j)
    {x : ℝ} (hx : 0 < x) (hAx : A.eval x ≠ 0) (hax : ∀ j, x ≠ a j)
    (l : ℕ) (hl : l ≤ N) :
    x^l / |A.eval x| * |reflectedSlope A x| ≤
      C*x*∑ j, (a j)^l/(|A.derivative.eval (a j)| * (x-a j)^2) := by
  let s : Fin (N+2) → ℝ := Fin.cons (-(l : ℝ))
    (Fin.cons (-((N-l : ℕ) : ℝ)) fun _ ↦ 1)
  let v (j : Fin N) := reciprocalPole x (a j)
  let u : Fin (N+2) → ℝ := Fin.cons (-1) (Fin.cons 1 v)
  let d (j : Fin N) := (-2*x*A.eval x/x^l)*residue A (X^l) a j/(x-a j)^2
  have hs : ∑ j, s j = 0 := by
    simp [s, Fin.sum_univ_succ, Nat.cast_sub hl]
  have hu (j : Fin (N+2)) : 1 ≤ |u j| := by
    cases j using Fin.cases with
    | zero => simp [u]
    | succ j =>
      cases j using Fin.cases with
      | zero => simp [u]
      | succ j => exact reflectionPole_abs hx (ha₀ j) (hax j)
  have hns (j : Fin (N+2)) : 0 ≤ s j ∨ |u j|=1 := by
    cases j using Fin.cases with
    | zero => exact Or.inr (by simp [u])
    | succ j =>
      cases j using Fin.cases with
      | zero => exact Or.inr (by simp [u])
      | succ j => exact Or.inl zero_le_one
  have hex (z : ℂ) (hz : 0 < z.im) :
      exp (traceLog s u z) = 1+∑ j, (d j : ℂ)*traceKernel z (v j) := by
    rw [log_product_exp v hz l s u rfl rfl, ← prefactor_eq hA hx hAx hax l hl hz]
    exact normalized_fractions hA ha hx hAx hax l hl hz
  have hb := hC s u v d hs hu hns (traceLog_mass_eq s u v d hex) hex
  have hu' : (∑ j, s j*(1/u j-u j)) = 2*reflectedSlope A x := by
    simpa [s,u,v,Fin.sum_univ_succ] using trace_reflection hA hx hAx hax ha₀
  have hD (j : Fin N) : |d j| =
      (2*x*|A.eval x|/x^l)*((a j)^l/(|A.derivative.eval (a j)| * (x-a j)^2)) := by
    dsimp only [d, residue]
    rw [eval_pow, eval_X]
    simp only [abs_mul, abs_div, abs_neg, abs_pow, abs_of_nonneg hx.le,
      abs_of_nonneg (ha₀ j), sq_abs]
    norm_num
    simp only [div_eq_mul_inv, mul_inv]
    ring
  simp only [hu',abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), hD, ← Finset.mul_sum] at hb
  have hxx : 0 < x^l := pow_pos hx _
  have hAA : 0 < |A.eval x| := abs_pos.mpr hAx
  have hh := mul_le_mul_of_nonneg_right hb (show 0 ≤ x^l/(2*|A.eval x|) by positivity)
  convert hh using 1 <;> field_simp [hxx.ne',hAA.ne'] <;> ring

/-- The reflected logarithmic slope is controlled by the sum of the actual
absolute residues, with a constant uniform in the order, roots and numerator. -/
theorem reflectedSlope_residue_bound :
    ∃ C : ℝ, 0 < C ∧ C < 131/50 ∧
      ∀ {N : ℕ} {A U : ℝ[X]} {a : Fin N → ℝ},
        A = Polynomial.C A.leadingCoeff*nodeProduct a → Function.Injective a →
        (∀ j, 0 ≤ a j) → (∀ j, 0 ≤ U.coeff j) → U.natDegree ≤ N →
        ∀ {x : ℝ}, 0 < x → A.eval x ≠ 0 →
          U.eval x / |A.eval x| * |reflectedSlope A x| ≤
            C*x*∑ j, U.eval (a j)/(|A.derivative.eval (a j)| * (x-a j)^2) := by
  obtain ⟨C,hC₀,hC₁,hC⟩ := RationalTest.reciprocalTrace_bound
  refine ⟨C,hC₀,hC₁,?_⟩
  intro N A U a hA ha ha₀ hU hdeg x hx hAx
  have hax (j : Fin N) : x ≠ a j := by
    intro h
    rw [h] at hAx
    have he : A.eval (a j) = 0 := by
      rw [hA, ← nodeOmit_factor a j]
      simp
    exact hAx he
  have hU' (y : ℝ) : U.eval y = ∑ l ∈ Finset.range (N+1), U.coeff l*y^l :=
    eval_eq_sum_range' (by omega) y
  simp only [hU']
  rw [Finset.sum_div, Finset.sum_mul, Finset.mul_sum]
  have he (j : Fin N) :
      (∑ l ∈ Finset.range (N+1), U.coeff l*a j^l) /
        (|A.derivative.eval (a j)| * (x-a j)^2) =
      ∑ l ∈ Finset.range (N+1), U.coeff l*(a j^l/(|A.derivative.eval (a j)| * (x-a j)^2)) := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro l _
    rw [mul_div_assoc]
  simp only [he, Finset.mul_sum _ _ (C*x)]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.range (N+1))]
  apply Finset.sum_le_sum
  intro l hl
  rw [← Finset.mul_sum _ _ (C*x), ← Finset.mul_sum _ _ (U.coeff l)]
  have hb := monomial_reflection_bound hC hA ha ha₀ hx hAx hax l (by
    have := Finset.mem_range.mp hl
    omega)
  convert mul_le_mul_of_nonneg_left hb (hU l) using 1 <;> ring


end
end SPR.General.RadiusBound
