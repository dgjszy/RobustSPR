import SPR.N8.Upper566.Growth
import SPR.N8.Upper566.Translate
import SPR.N8.Upper566.Early

/-!
# Joint transfer of the normalized comparisons and signs
-/

namespace SPR.N8.Upper566

noncomputable section

open Polynomial General General.RadiusBound View

namespace Reading.Valid

variable {R : Reading} (V : R.Valid)

include V

theorem transferred : V.scene.Valid := by
  have hu := pow_pos R.unit_pos 8
  refine ⟨V.width, V.gap, V.spec, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun _ => V.positive, fun _ _ => V.compare, fun _ => V.smooth⟩
  · apply (mul_eq_zero.mp _).resolve_left hu.ne'
    rw [← V.S_eq, R.back_zero, V.start]
  · apply (mul_eq_zero.mp _).resolve_left hu.ne'
    rw [← V.K_eq, R.back_one, V.switch]
  · apply (mul_eq_zero.mp _).resolve_left hu.ne'
    rw [← V.Q_eq, show R.back V.scene.v = R.v from R.back_eq R.v, V.other]
  · apply (mul_eq_zero.mp _).resolve_left hu.ne'
    rw [← V.S_eq, show R.back V.scene.x = R.x from R.back_eq R.x, V.middle]
  · exact fun t ht => nonneg_of_mul_nonneg_right
      ((V.lower _ (R.back_pos ht)).trans_eq (V.S_eq t)) hu
  · exact fun t ht => nonneg_of_mul_nonneg_right
      ((V.top _ (R.back_pos ht)).trans_eq (V.K_eq t)) hu
  · exact fun t ht => nonneg_of_mul_nonneg_right
      ((V.left _ (R.back_pos ht)).trans_eq (V.Q_eq t)) hu

theorem headPrices :
    let D := V.scene
    2*D.r < D.a ∧ D.a*D.b < 2*((D.a-D.r)*(D.b-D.r)) ∧
      D.a*D.b < 2*((D.a-D.s)*(D.b-D.s)) := by
  have hu := R.unit_pos
  change 2*R.at' R.r < R.at' R.a ∧ R.at' R.a * R.at' R.b <
    2*((R.at' R.a-R.at' R.r)*(R.at' R.b-R.at' R.r)) ∧
    R.at' R.a * R.at' R.b < 2*((R.at' R.a-R.at' R.s)*(R.at' R.b-R.at' R.s))
  obtain ⟨h, k, l⟩ := V.prices
  unfold Reading.at'
  refine ⟨?_, ?_, ?_⟩
  all_goals field_simp
  all_goals linarith only [h, k, l]

end Reading.Valid

end
end SPR.N8.Upper566
