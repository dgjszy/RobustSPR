import SPR.N9.EndPair.Contraction
import SPR.N9.SecPair.Scalars

/-!
# Two pole comparisons with no order between the inner factors
-/
namespace SPR.N9.EndPair
noncomputable section

open SecPair

namespace Contraction

private theorem add_scaled {F G : Jet} (a : Down F) (b : Down G) {r : ℝ}
    (hr : 0 ≤ r) : Down (F + const r * G) := by
  rcases hr.eq_or_lt with he|he
  · simpa [← he] using a
  have c := (Down.constant he).mul b
  exact ⟨fun i => add_pos (a.pos i) (c.pos i),add_le_add a.falls c.falls,
    fun i => add_nonpos (a.slope i) (c.slope i)⟩

variable (P : Span) {g h L m : ℝ}

/-- Subtract the denominator and expand the affine remainder at the first pole. -/
theorem joint (gh : g < h) (hl : h < L) (lp : L < P.p)
    (pay : m ≤ g ∨ h+m ≤ g+L) :
    Down (P.shift h * P.shift m * (P.shift g)⁻¹ * (P.shift L)⁻¹) := by
  have gp := gh.trans (hl.trans lp)
  rcases le_or_gt m g with e|e
  · convert (P.ratio hl.le lp).mul (P.ratio e gp) using 1
    ring
  have he := pay.resolve_left e.not_ge
  have a : Down (1 : Jet) := Down.constant (by norm_num : (0:ℝ) < 1)
  have b := add_scaled a (P.pole lp) (sub_nonneg.mpr he)
  have c := add_scaled b ((P.pole gp).mul (P.pole lp))
    (mul_nonneg (sub_nonneg.mpr gh.le) (sub_nonneg.mpr e.le))
  have id : P.shift h * P.shift m =
      P.shift g * P.shift L + const (g+L-(h+m)) * P.shift g +
        const ((h-g)*(m-g)) := by
    simp only [Span.shift,const_mul,const_sub,const_add]
    ring
  rw [id]
  convert c using 1
  calc
    _ = P.shift g * (P.shift g)⁻¹ * (P.shift L * (P.shift L)⁻¹) +
        const (g+L-(h+m)) * (P.shift g * (P.shift g)⁻¹) * (P.shift L)⁻¹ +
        const ((h-g)*(m-g)) * ((P.shift g)⁻¹ * (P.shift L)⁻¹) := by ring
    _ = _ := by rw [P.inverse gp,P.inverse lp,one_mul,mul_one]

end Contraction

end
end SPR.N9.EndPair
