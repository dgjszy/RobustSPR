import SPR.N8.Central.EndpointPolys

/-!
# Real interpretation of the two six-variable tests

The coefficient of U H⁷ gives strict positivity of the constant part.
Thus removing the square does not require a separate zero case.
-/

namespace SPR.N8.Central

open Polynomial

noncomputable section

open Certificate SPR.N6.Tail.ExprValue

namespace Endpoints

private def input (e U H z m δ : ℝ) : ℕ → ℝ
  | 0 => e
  | 1 => U
  | 2 => H
  | 3 => z
  | 4 => m
  | 5 => δ
  | _ => 0

/-- Nonnegative endpoint expressions on the actual open domain. -/
theorem signs {e U H z m δ : ℝ} (he : 0 ≤ e) (hu : 0 < U) (hh : 0 < H)
    (hz : 0 ≤ z) (hm : 0 ≤ m) (hd : 0 ≤ δ) :
    0 ≤ Q e U H z m δ ∧ 0 ≤ R₁ e U H z m δ := by
  have hx : ∀ i, 0 ≤ input e U H z m δ i := by
    rintro (_|_|_|_|_|_|i)
    · exact he
    · exact hu.le
    · exact hh.le
    · exact hz
    · exact hm
    · exact hd
    · exact le_rfl
  have hb := Radix.sound base_checked _ hx
  have hq := Radix.sound q_checked _ hx
  have hr := Radix.sound r_checked _ hx
  change 0 ≤ Q ((0:ℕ):ℝ) U H z ((0:ℕ):ℝ) δ - U*H^7 at hb
  simp only [Nat.cast_zero] at hb
  have sq : 0 ≤ square e U H z m δ := by
    let b := Q ((0:ℕ):ℝ) U H z ((0:ℕ):ℝ) δ
    change 0 ≤ ((4:ℕ):ℝ)*b*Q e U H z m δ -
      (((2:ℕ):ℝ)*b-e*(H*U^2*(H+δ)*(((4:ℕ):ℝ)*H^3+((6:ℕ):ℝ)*H^2*δ+
        ((4:ℕ):ℝ)*H*δ^2+δ^3+U*(((2:ℕ):ℝ)*H+δ+z)^2)))^2 at hq
    simpa only [b,Nat.cast_zero,Nat.cast_ofNat] using! hq
  clear hq
  change 0 ≤ R₁ e U H z m δ at hr
  have hp : 0 < Q (0:ℝ) U H z 0 δ := (mul_pos hu (pow_pos hh 7)).trans_le (sub_nonneg.mp hb)
  unfold square at sq
  refine ⟨nonneg_of_mul_nonneg_right ?_ (mul_pos (by norm_num : (0:ℝ) < 4) hp),hr⟩
  exact (sq_nonneg _).trans (sub_nonneg.mp sq)

end Endpoints

end
end SPR.N8.Central
