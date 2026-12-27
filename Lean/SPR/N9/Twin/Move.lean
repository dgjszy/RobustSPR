import SPR.N9.Twin.Root

/-!
# Simultaneous growth of the three log quantities after shifting
-/
namespace SPR.N9.Bend.Fan
noncomputable section
open Normal SplitGain Ratio Polynomial RatioCost Twin
variable (L : Fan)

variable (hs : 1 < L.σ)

theorem line_sigma :
    L.rate L.s - L.rate L.a < Twin.line (L.panel hs) (L.panel hs).σ := by
  have h := L.prior hs (L.ab.trans L.bs) (L.sA.trans (L.Ad.trans L.df))
  rw [← h]
  have ht := step_right (L.trans.inc L.cut.GF)
    (L.trans.inc (L.cut.F1.trans hs)) (L.trans.inc L.sigma_s)
  change chord (L.trans.Y L.cut.F) (L.trans.Y L.cut.G) (L.trans.Y L.S₀) <
    chord (L.trans.Y L.cut.F) (L.trans.Y L.cut.G) (L.trans.Y L.σ)
  unfold chord
  unfold step changeLog at ht
  linarith only [ht]

theorem anchor_gain :
    L.rate L.a < Real.log (L.panel hs).F - Real.log (L.panel hs).G := by
  have hf : 0 < L.cut.F := L.rising_Y L.af
  have hg : 0 < L.cut.G := L.rising_Y L.ag
  have hw := L.trans.wp
  have ha := mul_pos L.Zp (sub_pos.mpr L.cut.GF)
  have h₁ := (L.panel hs).fp
  have h₂ := (L.panel hs).gp
  rw [L.anchor,← Real.log_div hf.ne' hg.ne',← Real.log_div h₁.ne' h₂.ne']
  apply Real.log_lt_log (div_pos hf hg)
  rw [div_lt_div_iff₀ hg h₂]
  change L.cut.F * ((L.cut.G - L.Z₀) / L.trans.w) <
    (L.cut.F - L.Z₀) / L.trans.w * L.cut.G
  field_simp
  linarith only [ha]

theorem line_c : Twin.line (L.panel hs) (L.panel hs).C = L.rate L.c - L.rate L.a :=
  L.prior hs L.ac L.cf
theorem line_d : Twin.line (L.panel hs) (L.panel hs).D = L.rate L.d - L.rate L.a :=
  L.prior hs (L.aA.trans L.Ad) L.df
theorem line_b : Twin.line (L.panel hs) (L.panel hs).b = L.rate L.b - L.rate L.a :=
  L.prior hs L.ab L.bf
theorem line_e : Twin.line (L.panel hs) (L.panel hs).E = L.rate L.η - L.rate L.a :=
  L.prior hs L.aη L.ηf
theorem line_x : Twin.line (L.panel hs) (L.panel hs).X = L.rate L.ξ - L.rate L.a :=
  L.prior hs L.aξ L.ξf
theorem line_h : Twin.line (L.panel hs) (L.panel hs).H = L.rate L.h - L.rate L.a :=
  L.all_root hs L.aH.ne (L.fg.trans L.gh).ne L.gh.ne

theorem first_move : L.A₁ < phi (L.panel hs) := by
  rw [phi,L.line_beta,L.line_one,L.line_delta,L.line_c,L.line_d,A₁]
  linarith only [L.line_sigma hs,step_left L.fg L.iA (L.Ad.trans L.df)]

theorem second_move : L.A₂ < Twin.low (L.panel hs) := by
  rw [Twin.low,L.line_b,L.line_one,L.line_zero,L.line_e,L.line_x,L.line_c,L.line_d,A₂]
  linarith only [step_left L.fg L.iA (L.Ad.trans L.df),step_left L.fg L.ξπ L.πf]

theorem third_move : L.A₃ < Twin.high (L.panel hs) := by
  rw [Twin.high,Twin.low,L.line_b,L.line_one,L.line_zero,L.line_e,L.line_x,L.line_c,
    L.line_d,L.line_h,A₃,A₂]
  linarith only [L.first_move hs,L.anchor_gain hs,step_left L.fg L.iA (L.Ad.trans L.df)]

theorem panel_rise {R : ℝ[X]} (h : Peel L.P R L.a L.b L.w) (hn : ¬ L.exceeds R) :
    Rise (L.panel hs) := by
  obtain ⟨h₁,h₂,h₃⟩ := L.rising h (le_of_not_gt ((L.strict_test h).not.mpr hn))
  exact ⟨h₁.trans (L.first_move hs),h₂.trans (L.second_move hs),h₃.trans (L.third_move hs)⟩

end
end SPR.N9.Bend.Fan
