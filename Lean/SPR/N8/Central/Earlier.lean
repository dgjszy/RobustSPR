import SPR.N8.Central.Descent

/-!
# A common upper slope on all earlier chords

When the left residue is large, the change in the ordinary width forces
a longer spacing and hence the stronger comparison at base zero.
-/

namespace SPR.N8.Central

open Polynomial

noncomputable section

open Middle Chord

namespace Data

variable (A : Data)

theorem Jn : 0 ≤ J A.p₄ A.n :=
  div_nonneg (A.fact.ray.nonneg _ (A.xp.trans (A.xy.trans A.yn)).le) A.pos.le

theorem stronger (hh : (A.x - A.r) * (A.y - A.r) * (A.y - A.r) < U A.p₄ A.r A.n) :
    G A.p₄ 0 A.N A.n A.y < G A.p₄ 0 A.N A.n A.x := by
  have h₁ := A.bx.trans (A.xy.trans A.yn)
  have h₂ := A.ab.trans h₁
  have h₃ := A.ra.trans A.ab
  have h₄ := A.bu.trans A.uv
  have ta := tangent A.four A.good A.fact A.pos A.ap A.ra (A.ab.trans A.bs)
    (A.ab.trans A.bu) (A.ab.trans h₄) h₂ A.pa A.za A.weak
  have tb := tangent A.four A.good A.fact A.pos A.bp h₃ A.bs A.bu h₄ h₁ A.pb A.zb A.weak
  have hlen := forced_length A.fact.degree A.pos A.Jn A.good A.rp A.ra A.ab A.bs
    A.su A.uv A.vx A.xy A.yh A.hl A.yn
    (Z_pos A.pos A.ra h₂ (A.res_pos A.sa)) (Z_pos A.pos h₃ h₁ (A.res_pos A.sb))
    hh A.z_fall ta tb
  apply A.descent le_rfl A.xp
  dsimp only
  rw [at_zero A.xp A.xy]
  exact (distance_product A.rp A.rs A.su (A.ap.trans A.aξ) (A.ξb.trans A.bu)
    (A.uv.trans A.vx) A.xy (by linarith only [hlen,A.ξb])).le

/-- Upper secant estimate with fixed mass and unit leading term. -/
theorem earlier {i j : ℝ} (hi : 0 < i) (hij : i < j) (hj : j ≤ A.d) :
    A.g j - A.g i ≤ (j - i) * (1 - A.mass / (i * j)) :=
  cap A.fact.degree A.pos A.Jn A.rp A.ra A.ab A.bx A.xy A.yN A.Nn A.rise
    A.regular A.stronger hi hij (hj.trans A.dx.le)

end Data

end
end SPR.N8.Central
