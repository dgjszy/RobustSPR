import SPR.N5.Definitions.Frequency

/-! Coefficient positivity from Hurwitz stability, via the library Gauss-Lucas
theorem. All derivative degree hypotheses are explicit.
## 与论文的对应

论文 §2：Hurwitz 稳定性、零点交错及统一分母零点区间。
由稳定性证明系数正性，供分母交错和原点处取值使用。
-/
namespace SPR.N5.Direct

noncomputable section
open Polynomial Set

theorem quintic_coefficients_pos {a : Poly5} (ha : IsHurwitz a.toPoly) :
    0 < a.a1 ∧ 0 < a.a2 ∧ 0 < a.a3 ∧ 0 < a.a4 ∧ 0 < a.a5 := by
  have hlc : 0 < a.toPoly.leadingCoeff := by rw [(quintic_monic a).leadingCoeff]; norm_num
  have h (n : ℕ) (hn : n ≤ 5) : 0 < a.toPoly.coeff n :=
    SPR.Hurwitz.hurwitz_coeff_pos ha hlc n (by rwa [quintic_natDegree])
  have h1 := h 4 (by omega)
  have h2 := h 3 (by omega)
  have h3 := h 2 (by omega)
  have h4 := h 1 (by omega)
  have h5 := h 0 (by omega)
  norm_num [Poly5.toPoly, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X] at h1 h2 h3 h4 h5
  exact ⟨h1, h2, h3, h4, h5⟩

end
end SPR.N5.Direct
