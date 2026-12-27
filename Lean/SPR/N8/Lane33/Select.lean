import SPR.N8.Lane33.Edge
import SPR.N8.Lane33.Standard
import SPR.N8.Lane33.Linear
import SPR.N8.Tables33.CheckE
import SPR.N8.Tables33.CheckF
import SPR.N8.Tables33.CheckI

/-!
# A verified row for every point of the long region
-/

namespace SPR.N8.Lane33

noncomputable section

open Tables33 Gram

namespace Scene.Valid

open Tables33.Panel

variable {B : Scene} (H : B.Valid)

include H

set_option maxHeartbeats 4000000 in
/-- All boundary equalities are handled by a single choice of chart.
The pole used in each case is the one appearing in the corresponding row. -/
theorem select :
    ∃ r : Input ℝ, Ticket B r ∧ ¬ B.Clash (r.G / r.H) := by
  have ht := H.tp.le
  have hu := H.up
  have std {r : Input ℝ} (T : Ticket B r) (h : r.standard.Good) :
      ¬ B.Clash (r.G / r.H) :=
    fun c => T.standard (div_mul_cancel₀ _ T.hp.ne').symm c h
  have lin {r : Input ℝ} (T : Ticket B r) (h : r.b = 1) (g : r.linear.Good) :
      ¬ B.Clash (r.G / r.H) :=
    fun c => T.linear (div_mul_cancel₀ _ T.hp.ne').symm c h g
  rcases lt_or_ge B.z (3 / 5) with ha|ha
  · obtain ⟨a, b⟩ := H.region.ab ha
    rcases le_total B.first B.second with h|h
    · exact ⟨_, H.buildFirst h, std (H.buildFirst h) (apply_chart verifiedA a ht hu)⟩
    · exact ⟨_, H.buildSecond h, std (H.buildSecond h) (apply_chart verifiedB b ht hu)⟩
  rcases lt_or_ge B.z 1 with hc|hc
  · rcases lt_or_ge (B.z + B.s) 1 with he|he
    · obtain ⟨c, d⟩ := H.region.cd ha he
      rcases le_total B.first B.second with h|h
      · exact ⟨_, H.buildFirst h, std (H.buildFirst h) (apply_chart verifiedC c ht hu)⟩
      · exact ⟨_, H.buildSecond h, std (H.buildSecond h) (apply_chart verifiedD d ht hu)⟩
    · have e := H.region.edge (s := B.s) rfl hc he
      exact ⟨_, H.edgeBuild hc he, std (H.edgeBuild hc he) (apply_chart verifiedE e ht hu)⟩
  rcases lt_or_ge B.z (7 / 4) with hf|hf
  · have f := H.region.middle hc hf
    have h := le_of_eq_of_le (H.smaller (hc.trans (le_add_of_nonneg_right H.sp.le))).symm
      (min_le_left B.first B.second)
    exact ⟨_, H.buildSecond h, std (H.buildSecond h) (apply_chart verifiedF f ht hu)⟩
  obtain ⟨a, b⟩ := H.buildCommon hf
  rcases lt_or_ge B.z 3 with hg|hg
  · rcases H.region.far hf hg with ⟨_, g⟩|⟨_, h⟩
    · exact ⟨_, a, std a (apply_chart verifiedG g ht hu)⟩
    · exact ⟨_, b, lin b rfl (apply_chart verifiedH h ht hu)⟩
  · exact ⟨_, b, lin b rfl (apply_chart verifiedI (H.region.endChart hg) ht hu)⟩

end Scene.Valid

end
end SPR.N8.Lane33
