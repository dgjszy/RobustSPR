import SPR.N8.Early.Factor
import SPR.N8.Early.Interpolation
import SPR.N8.Early.Price

/-!
# The two early and two middle contacts are incompatible

Everything is read in a single orientation. S and L are the two spectra
using one even end. H is the upper odd end and D the ordinary odd width.
Only three weak odd roots and the weak sign at b are needed. No bound on
the even width is used, so the same argument applies after reversal.
-/

namespace SPR.N8.Early

open Polynomial Filter Set
open scoped Topology

noncomputable section

theorem cubic_roots {P : ℝ[X]} (hd : P.natDegree ≤ 3)
    {b c₁ c₂ c₃ : ℝ} (hb : 0 < P.eval b) (hbc : b < c₁)
    (h₁₂ : c₁ < c₂) (h₂₃ : c₂ < c₃) (h₁ : P.eval c₁ = 0)
    (h₂ : P.eval c₂ = 0) (h₃ : P.eval c₃ = 0) :
    ∃ k : ℝ, 0 < k ∧ ∀ t, P.eval t = k*((c₁-t)*(c₂-t)*(c₃-t)) := by
  let k := P.eval b / ((c₁-b)*(c₂-b)*(c₃-b))
  have hp := mul_pos (mul_pos (sub_pos.mpr hbc) (sub_pos.mpr (hbc.trans h₁₂)))
    (sub_pos.mpr (hbc.trans (h₁₂.trans h₂₃)))
  refine ⟨k,div_pos hb hp,?_⟩
  let B : ℝ[X] := C k * ((C c₁-X)*(C c₂-X)*(C c₃-X))
  have hB : B.natDegree ≤ 3 := by
    unfold B
    apply (natDegree_C_mul_le ..).trans
    have hlin (c : ℝ) : (C c - X).natDegree ≤ 1 := (natDegree_sub_le ..).trans (by simp)
    have hh := natDegree_mul_le.trans (Nat.add_le_add (hlin c₁) (hlin c₂))
    exact natDegree_mul_le.trans (Nat.add_le_add hh (hlin c₃))
  let x : Fin 4 → ℝ := ![b,c₁,c₂,c₃]
  have hx : StrictMono x := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    · exact hbc
    · exact h₁₂
    · exact h₂₃
  have he : P = B := by
    have hz : P - B = 0 := by
      apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hx.injective
      · intro i
        rw [eval_sub, sub_eq_zero]
        fin_cases i <;> simp [x,B,h₁,h₂,h₃,k,div_mul_cancel₀ _ hp.ne']
      · rw [Fintype.card_fin]
        exact ((natDegree_sub_le ..).trans (max_le hd hB)).trans_lt (by decide)
    exact sub_eq_zero.mp hz
  intro t
  rw [he]
  simp [B]

/-- A normalized residual supplying the early price comparison. -/
def Paid (S : ℝ[X]) (a b u v : ℝ) : Prop :=
  ∀ k : ℝ, 0 < k → ∃ (g : ℝ → ℝ) (j : ℝ), Residual a b g j ∧
    ∀ t, 0 < t → S.eval t = k*t * g t * (u-t)^2 * (v-t)^2

/-- The middle two high-odd contacts and enough remaining high-odd
double roots exclude the two low-odd contacts in the preceding cell. -/
theorem exclude {S L H D P : ℝ[X]} {a b u v z c₁ c₂ c₃ : ℝ}
    (ha : 0 < a) (hab : a < b) (hbc : b < c₁) (hcu : c₁ < u)
    (huv : u < v) (hvc : v < c₂) (hcc : c₂ < c₃) (hvz : v < z)
    (hP : P.natDegree ≤ 3) (hp : 0 < P.eval b)
    (h₁ : P.eval c₁ = 0) (h₂ : P.eval c₂ = 0) (h₃ : P.eval c₃ = 0)
    (hD : D.natDegree ≤ 3) (hcoef : ∀ i, 0 ≤ D.coeff i)
    (hH : H.natDegree ≤ 3) (ht : H.coeff 3 < 0)
    (hb : H.eval b < D.eval b) (hu : 0 < H.eval u) (hv : H.eval v < 0)
    (hz : D.eval z ≤ H.eval z)
    (hL : ∀ t, 0 < t → 0 ≤ L.eval t)
    (hdiff : ∀ t, 0 < t → S.eval t = L.eval t + t * P.eval t * D.eval t)
    (hla : L.eval a = 0) (hlb : L.eval b = 0)
    (hpaid : Paid S a b u v) : False := by
  obtain ⟨k,hk,he⟩ := cubic_roots hP hp hbc (hcu.trans (huv.trans hvc)) hcc h₁ h₂ h₃
  obtain ⟨g,j,hg,hf⟩ := hpaid k hk
  let R := price g c₁ c₂ c₃ u v
  have hh (t : ℝ) (ht₀ : 0 < t) (ht₁ : t < c₁) :
      0 ≤ R t - D.eval t ∧ (L.eval t = 0 → R t = D.eval t) := by
    have ht₂ := ht₁.trans (hcu.trans (huv.trans hvc))
    have hpos := mul_pos (mul_pos (sub_pos.mpr ht₁) (sub_pos.mpr ht₂))
      (sub_pos.mpr (ht₂.trans hcc))
    have ht' : 0 < t * P.eval t := by rw [he]; exact mul_pos ht₀ (mul_pos hk hpos)
    have hr : t * P.eval t * R t = S.eval t := by
      rw [he, hf t ht₀]
      dsimp only [R, price]
      field_simp [(sub_pos.mpr ht₁).ne',(sub_pos.mpr (ht₂.trans hcc)).ne']
    have hrel : t * P.eval t * (R t - D.eval t) = L.eval t := by
      rw [mul_sub, hr, hdiff t ht₀, add_sub_cancel_right]
    refine ⟨nonneg_of_mul_nonneg_right (hrel.trans_ge (hL t ht₀)) ht', fun hx ↦ ?_⟩
    exact sub_eq_zero.mp ((mul_eq_zero.mp (hrel.trans hx)).resolve_left ht'.ne')
  have hra := (hh a ha (hab.trans hbc)).2 hla
  have hrb := (hh b (ha.trans hab) hbc).2 hlb
  have hrmin : IsLocalMin (fun t ↦ R t - D.eval t) a := by
    filter_upwards [Ioo_mem_nhds ha (hab.trans hbc)] with t ht
    rw [hra, sub_self]
    exact (hh t ht.1 ht.2).1
  have hrd : deriv R a = D.derivative.eval a := by
    have hd : DifferentiableAt ℝ R a := by
      have h₀ := sub_pos.mpr (hab.trans hbc)
      have h₄ := sub_pos.mpr (hab.trans (hbc.trans (hcu.trans (huv.trans hvc))))
      have h₅ := sub_pos.mpr (hab.trans (hbc.trans (hcu.trans (huv.trans (hvc.trans hcc)))))
      have hg' := hg.diff.differentiableAt
      unfold R price
      fun_prop (disch := positivity)
    exact sub_eq_zero.mp (hrmin.hasDerivAt_eq_zero (hd.hasDerivAt.sub (D.hasDerivAt a)))
  have hl := early_price hab hbc hcu huv hvc hcc hg hra hrb hrd
    (N7.cubicWidth_derivative_nonneg hD hcoef ha.le)
  have hlate := late_price hH ht (hbc.trans hcu) huv hvz hb hu hv hz
  exact hlate.not_ge (hl.le.trans (N7.cubicWidth_hermite_le_late_price hD hcoef ha.le hab
    (hbc.trans hcu) (hbc.trans (hcu.trans huv)) (huv.trans hvz) hvz))

end
end SPR.N8.Early
