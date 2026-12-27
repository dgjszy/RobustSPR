import SPR.General.RadiusBound.AxisEndpointBudgets
import SPR.General.RadiusBound.AxisMoments

/-!
# Combining both physical widths

The reflection and moment estimates price the pivot correction.
The remaining two perturbation costs are the genuine residue bounds.
The strict test slack leaves strict positivity at the closed fraction.
-/
namespace SPR.General.RadiusBound

open Polynomial
noncomputable section

private theorem correction_cost {n : ℕ} {c : ℝ[X]} (hc : c.Monic)
    (hd : c.natDegree = n) (hn : 3 ≤ n) (hs : IsHurwitz c) (h : Direction n)
    {x : ℝ} (hx : 0 < x) {q C : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (hb : AxisBudgets (evenAxis c) (oddAxis c) h.evenWidth h.oddWidth
      (hurwitzRadius c h) C x) :
    let F := evenAxis c
    let J := oddAxis c
    let R := hurwitzRadius c h
    R*h.evenWidth.eval x*|J.eval x| * |q-delta F J x| ≤ (9/4)*pivotPairing F J q x ∧
    R*h.oddWidth.eval x*|F.eval x| * |q-delta F J x| ≤ (9/4)*pivotPairing F J q x := by
  dsimp only
  let F := evenAxis c
  let J := oddAxis c
  let R := hurwitzRadius c h
  let d := |q-delta F J x|
  let f := F.eval x/F.eval (-x)
  let j := J.eval x/J.eval (-x)
  obtain ⟨hF,hJ⟩ := reflected_axes_pos hc hs (by omega : 1 ≤ c.natDegree) hx.le
  obtain ⟨hH,hV⟩ := radius_width_axis_bounds hc hd hs h hx.le
  have hm := moment_budget hc hd (by omega) hs hx hq₀ hq₁
  have hd₀ : 0 ≤ d := abs_nonneg _
  have hand (B A : ℝ[X]) (hB : 0 < B.eval (-x)) (hA : 0 < A.eval (-x)) (u y : ℝ)
      (hy : y=(B.eval x/B.eval (-x))^2)
      (hu : u ≤ A.eval (-x)) (hv : u*|B.eval x| *(1-|B.eval x|/B.eval (-x)) ≤
        2*minWronskian F J x) :
      u*|B.eval x| ≤ 2*minWronskian F J x+A.eval (-x)*B.eval (-x)*y := by
    have hp := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu (abs_nonneg (B.eval x)))
      (div_nonneg (abs_nonneg (B.eval x)) hB.le)
    have he : A.eval (-x)*|B.eval x| *(|B.eval x|/B.eval (-x)) =
        A.eval (-x)*B.eval (-x)*y := by
      rw [hy,div_pow,← sq_abs (B.eval x)]
      field_simp [hB.ne']
    rw [he] at hp
    linarith only [hp,hv]
  have he := hand J F hJ hF (R*h.evenWidth.eval x) (j^2) rfl hH hb.even_reflection
  have ho := hand F J hF hJ (R*h.oddWidth.eval x) (f^2) rfl hV hb.odd_reflection
  have hFP : 0 ≤ F.eval (-x)*J.eval (-x) := mul_nonneg hF.le hJ.le
  have he' := he.trans (add_le_add_right (mul_le_mul_of_nonneg_left
    (le_max_right (f^2) (j^2)) hFP) _)
  have ho' : R*h.oddWidth.eval x*|F.eval x| ≤
      2*minWronskian F J x+F.eval (-x)*J.eval (-x)*max (f^2) (j^2) := by
    rw [mul_comm (F.eval (-x)) (J.eval (-x))]
    exact ho.trans (add_le_add_right (mul_le_mul_of_nonneg_left (le_max_left _ _)
      (mul_nonneg hJ.le hF.le)) _)
  change d*(2*minWronskian F J x+F.eval (-x)*J.eval (-x)*max (f^2) (j^2)) ≤
    (9/4)*pivotPairing F J q x at hm
  exact ⟨(by simpa only [mul_comm d] using (mul_le_mul_of_nonneg_left he' hd₀).trans hm),
    (by simpa only [mul_comm d] using (mul_le_mul_of_nonneg_left ho' hd₀).trans hm)⟩

/-- A pointwise pivot of either parity has positive pairing on the closed fraction. -/
theorem pivot_point_positive {n : ℕ} {c a : ℝ[X]} (hc : c.Monic)
    (hd : c.natDegree = n) (hn : 3 ≤ n) (hs : IsHurwitz c) (h : Direction n)
    {C x t q e : ℝ} (hC₀ : 0 < C) (hC : C < 131 / 50) (hx : 0 < x) (ht : 0 ≤ t)
    (htR : t ≤ (100 / 749)*hurwitzRadius c h) (ha : (box c h t ht).Contains a)
    (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (he : e = 0 ∨ e=1)
    (hb : AxisBudgets (evenAxis c) (oddAxis c) h.evenWidth h.oddWidth
      (hurwitzRadius c h) C x) :
    let F := evenAxis c
    let J := oddAxis c
    let U := (euler J).eval x-reflectedEuler J x*J.eval x+e*(q-delta F J x)*J.eval x
    let V := -((euler F).eval x-reflectedEuler F x*F.eval x)+(1-e)*(q-delta F J x)*F.eval x
    0 < U*(evenAxis a).eval x+V*(oddAxis a).eval x := by
  dsimp only
  let F := evenAxis c
  let J := oddAxis c
  let H := h.evenWidth
  let W := h.oddWidth
  let R := hurwitzRadius c h
  let U₀ := (euler J).eval x-reflectedEuler J x*J.eval x
  let V₀ := (euler F).eval x-reflectedEuler F x*F.eval x
  let D := q-delta F J x
  let U := U₀+e*D*J.eval x
  let V := -V₀+(1-e)*D*F.eval x
  let B := pivotPairing F J q x
  let k : ℝ := 2*C+9/4
  change 0 < U*(evenAxis a).eval x+V*(oddAxis a).eval x
  have hnom : U*F.eval x+V*J.eval x=B := by
    dsimp [U,V,U₀,V₀,D,B]
    unfold pivotPairing delta
    simp only [axisWronskian,axisWronskianOne,eval_add,eval_sub,eval_mul]
    ring
  have hpos := nominal_wronskians_pos hc hd (by omega) hs hx
  have hmin : minWronskian F J x ≤ B := by
    have h₁ := mul_le_mul_of_nonneg_left (min_le_left ((axisWronskian F J).eval x)
      ((axisWronskianOne F J).eval x)) (sub_nonneg.mpr hq₁)
    have h₂ := mul_le_mul_of_nonneg_left (min_le_right ((axisWronskian F J).eval x)
      ((axisWronskianOne F J).eval x)) hq₀
    change (1-q)*minWronskian F J x ≤ _ at h₁
    change q*minWronskian F J x ≤ _ at h₂
    dsimp only [B,pivotPairing]
    linarith only [h₁,h₂]
  have hB : 0 < B := (lt_min hpos.1 hpos.2).trans_le hmin
  have hR : 0 < R := hurwitzRadius_pos h hc hd hs
  have hH₀ : 0 ≤ H.eval x := (abs_nonneg _).trans (eval_abs_neg_le (U := H)
    (fun j ↦ by rw [h.evenWidth_coeff]; exact h.coeff_nonneg _) hx.le)
  have hW₀ : 0 ≤ W.eval x := (abs_nonneg _).trans (eval_abs_neg_le (U := W)
    (fun j ↦ by rw [h.oddWidth_coeff]; exact h.coeff_nonneg _) hx.le)
  have hcut := correction_cost hc hd hn hs h hx hq₀ hq₁ hb
  have hev : R*H.eval x*|U₀| ≤ C*B := hb.even_derivative.trans
    (mul_le_mul_of_nonneg_left hmin hC₀.le)
  have hod : R*W.eval x*|V₀| ≤ C*B := hb.odd_derivative.trans
    (mul_le_mul_of_nonneg_left hmin hC₀.le)
  have htotal : R*(H.eval x*|U|+W.eval x*|V|) ≤ k*B := by
    rcases he with hzero | hone
    · have hu : |U|=|U₀| := by simp [U,hzero]
      have hv : |V| ≤ |V₀|+|D| *|F.eval x| := by
        simpa [V,hzero,abs_mul] using abs_add_le (-V₀) (D*F.eval x)
      have hh := mul_le_mul_of_nonneg_left hv (mul_nonneg hR.le hW₀)
      have hg := hcut.2
      change R*W.eval x*|F.eval x| * |D| ≤ (9/4)*B at hg
      rw [hu]
      dsimp only [k]
      linarith only [hh,hev,hod,hg]
    · have hu : |U| ≤ |U₀|+|D| *|J.eval x| := by
        simpa [U,hone,abs_mul] using abs_add_le U₀ (D*J.eval x)
      have hv : |V|=|V₀| := by simp [V,hone]
      have hh := mul_le_mul_of_nonneg_left hu (mul_nonneg hR.le hH₀)
      have hg := hcut.1
      change R*H.eval x*|J.eval x| * |D| ≤ (9/4)*B at hg
      rw [hv]
      dsimp only [k]
      linarith only [hh,hev,hod,hg]
  have ht' : t*(H.eval x*|U|+W.eval x*|V|) < B := by
    have hc' : (100/749)*k < 1 := by dsimp only [k]; linarith only [hC]
    have h' := mul_le_mul_of_nonneg_right htR (add_nonneg
      (mul_nonneg hH₀ (abs_nonneg U)) (mul_nonneg hW₀ (abs_nonneg V)))
    have h'' := mul_le_mul_of_nonneg_left htotal (by norm_num : (0:ℝ) ≤ 100/749)
    have h''' := mul_lt_mul_of_pos_right hc' hB
    linarith only [h',h'',h''']
  have hdev := axis_deviations hc hd ha hx.le
  have he' : -(t*H.eval x*|U|) ≤ U*((evenAxis a).eval x-F.eval x) := by
    have hh := mul_le_mul_of_nonneg_right hdev.1 (abs_nonneg U)
    rw [← abs_mul,mul_comm ((evenAxis a).eval x-F.eval x) U] at hh
    exact (abs_le.mp hh).1
  have ho' : -(t*W.eval x*|V|) ≤ V*((oddAxis a).eval x-J.eval x) := by
    have hh := mul_le_mul_of_nonneg_right hdev.2 (abs_nonneg V)
    rw [← abs_mul,mul_comm ((oddAxis a).eval x-J.eval x) V] at hh
    exact (abs_le.mp hh).1
  linarith only [ht',hnom,he',ho']

end
end SPR.General.RadiusBound
