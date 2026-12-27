import SPR.N9.Pivot.Secants

/-!
# Six readings before and after removing the central double roots
-/

namespace SPR.N9.Pivot

noncomputable section


open Polynomial Ratio SPR.N8.Central

/-- Signs and ratios for the true lower-even, upper-odd corner. -/
structure Edges (L : Layout) (S : ℝ[X]) : Prop where
  sa : 0 < S.eval L.a
  sb : 0 < S.eval L.b
  sx : 0 < S.eval L.x
  sy : 0 < S.eval L.y
  early : step L.a L.b 0 + step L.a L.b L.u + step L.a L.b L.v +
    step L.a L.b L.N + step L.a L.b L.n < growth L.a L.b S
  late : growth L.x L.y S < step L.x L.y L.r + step L.x L.y L.s + step L.x L.y L.ξ +
    2 * step L.x L.y L.v + step L.x L.y L.l + step L.x L.y L.N + step L.x L.y L.n

/-- A separate positive amplitude is kept in both charts. -/
structure Body (L : Layout) (S p : ℝ[X]) (k : ℝ) : Prop where
  kp : 0 < k
  hd : p.natDegree ≤ 5
  lead : 0 ≤ p.coeff 5
  ray : ∀ t, 0 ≤ t → 0 ≤ p.eval t
  factor : ∀ t, S.eval t = k*p.eval t*(L.v-t)^2*(L.u-t)^2

namespace Body

variable {L : Layout} {S p : ℝ[X]} {k t : ℝ} (B : Body L S p k)

local notation "G" => read p L.N L.n

include B

theorem at_pos (ht : 0 < S.eval t) : 0 < p.eval t := by
  rw [B.factor] at ht
  exact pos_of_mul_pos_right (pos_of_mul_pos_left
    (pos_of_mul_pos_left ht (sq_nonneg _)) (sq_nonneg _)) B.kp.le

theorem above (hp : 0 < t) (hn : t < L.N) (ht : 0 < S.eval t) : 0 < G t :=
  div_pos (B.at_pos ht) (mul_pos (mul_pos hp (sub_pos.mpr hn)) (sub_pos.mpr (hn.trans L.Nn)))

theorem log_at (hp : 0 < t) (hn : t < L.N) (ht : 0 < S.eval t)
    (hu : t ≠ L.u) (hv : t ≠ L.v) :
    Real.log (S.eval t) = Real.log k + Real.log (G t) + Real.log t +
      Real.log (t-L.N)+Real.log (t-L.n)+2*Real.log (t-L.u)+2*Real.log (t-L.v) := by
  have h₁ := B.at_pos ht
  have h₂ := (sub_pos.mpr hn)
  have h₃ := (sub_pos.mpr (hn.trans L.Nn))
  have h₄ := pow_ne_zero 2 (sub_ne_zero.mpr hu.symm)
  have h₅ := pow_ne_zero 2 (sub_ne_zero.mpr hv.symm)
  rw [B.factor,Real.log_mul (mul_ne_zero (mul_pos B.kp h₁).ne' h₅) h₄,
    Real.log_mul (mul_pos B.kp h₁).ne' h₅,Real.log_mul B.kp.ne' h₁.ne',
    Real.log_pow,Real.log_pow,read,Real.log_div h₁.ne' (mul_pos (mul_pos hp h₂) h₃).ne',
    Real.log_mul (mul_pos hp h₂).ne' h₃.ne',Real.log_mul hp.ne' h₂.ne',
    ← neg_sub L.N t,← neg_sub L.n t,← neg_sub L.u t,← neg_sub L.v t]
  simp only [Real.log_neg_eq_log,Nat.cast_ofNat]
  ring

variable (H : Edges L S)
include H

theorem rise :
    -step L.a L.b L.u - step L.a L.b L.v < changeLog (G L.a) (G L.b) := by
  have ht := L.bx.trans (L.xy.trans L.yN)
  have hv := L.bu.trans L.uv
  have hh := H.early
  unfold growth step changeLog at hh
  rw [B.log_at L.ap (L.ab.trans ht) H.sa (L.ab.trans L.bu).ne (L.ab.trans hv).ne,
    B.log_at L.bp ht H.sb L.bu.ne hv.ne,sub_zero,sub_zero] at hh
  unfold step changeLog
  linarith only [hh]

theorem fall :
    changeLog (G L.x) (G L.y) < step L.x L.y L.a + step L.x L.y L.b - step L.x L.y L.u := by
  have ht := L.uv.trans L.vx
  have hh := H.late
  have h₁ := step_left L.xy L.ra (L.ab.trans L.bx)
  have h₂ := step_left L.xy L.su ht
  have h₃ := step_left L.xy L.ξb L.bx
  have h₄ := step_pos L.xy L.xp
  have h₅ := step_neg L.xy (L.yh.trans L.hl)
  unfold growth step changeLog at hh
  rw [B.log_at L.xp (L.xy.trans L.yN) H.sx ht.ne' L.vx.ne',
    B.log_at (L.xp.trans L.xy) L.yN H.sy (ht.trans L.xy).ne' (L.vx.trans L.xy).ne'] at hh
  unfold step changeLog at h₁ h₂ h₃ h₄ h₅ ⊢
  rw [sub_zero,sub_zero] at h₄
  linarith only [hh,h₁,h₂,h₃,h₄,h₅]

theorem probe : Probe L p := by
  have hn := L.bx.trans (L.xy.trans L.yN)
  refine ⟨B.hd,B.lead,B.ray _ le_rfl,B.ray _ (L.dp.trans (L.dN.trans L.Nn)).le,
    B.above L.ap (L.ab.trans hn) H.sa,B.above L.bp hn H.sb,B.above L.xp
      (L.xy.trans L.yN) H.sx,B.above (L.xp.trans L.xy) L.yN H.sy,?_,B.fall H⟩
  linarith only [B.rise H,step_neg L.ab (L.bu.trans L.uv)]

end Body

end
end SPR.N9.Pivot

