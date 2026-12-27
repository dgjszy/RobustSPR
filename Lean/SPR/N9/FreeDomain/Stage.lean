import SPR.N9.FreeDomain.Extent

/-!
# Select both endpoint prices from the same first root
-/

noncomputable section
namespace SPR.N9.FreeDomain

open FreeTable

structure Stage (τ m : ℝ) (s : Tier) : Prop where
  pages : AllPages s
  tv : 0 < (s.real m).v
  rv : 0 < (s.real m).r
  kn : 0 ≤ (s.real m).k
  jp : 0 < (s.real m).j
  low : m ≤ (s.real m).T
  high : (s.real m).T ≤ max τ m
  time : (s.real m).k * τ ≤ (s.real m).j
  extra : (s.real m).v * (3 * τ + 1) ≤ (s.real m).r * (3 * τ + 1 + 3 * τ^2)

set_option maxHeartbeats 1200000 in
/-- Adjacent intervals share their endpoint without a limiting argument. -/
theorem stage_exists {τ m : ℝ} (ht : 0 < τ) (hm : m < 1) :
    ∃ s : Tier, Stage τ m s := by
  have hl := le_max_left τ m
  have hr := le_max_right τ m
  rcases lt_or_ge τ (1 / 2) with upper | lo1
  · refine ⟨t0,pages0,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
      norm_num [Tier.real,t0] <;> nlinarith
  rcases lt_or_ge τ (1) with upper | lo2
  · refine ⟨t1,pages1,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
      norm_num [Tier.real,t1] <;> nlinarith
  rcases lt_or_ge τ (2) with upper | lo3
  · refine ⟨t2,pages2,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
      norm_num [Tier.real,t2] <;> try exact Or.inl (by linarith)
    all_goals nlinarith [sq_nonneg (τ - 1)]
  rcases lt_or_ge τ (4) with upper | lo4
  · refine ⟨t3,pages3,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
      norm_num [Tier.real,t3] <;> try exact Or.inl (by linarith)
    all_goals nlinarith [sq_nonneg (τ - 2)]
  rcases lt_or_ge τ (8) with upper | lo5
  · refine ⟨t4,pages4,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
      norm_num [Tier.real,t4] <;> try exact Or.inl (by linarith)
    all_goals nlinarith [sq_nonneg (τ - 4)]
  rcases lt_or_ge τ (16) with upper | lo6
  · refine ⟨t5,pages5,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
      norm_num [Tier.real,t5] <;> try exact Or.inl (by linarith)
    all_goals nlinarith [sq_nonneg (τ - 8)]
  refine ⟨t6,pages6,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    norm_num [Tier.real,t6] <;> try exact Or.inl (by linarith)
  all_goals nlinarith [sq_nonneg (τ - 16)]

theorem Stage.charge {τ m n : ℝ} {s : Tier} (h : Stage τ m s)
    (hn : 0 < n) (ht : 0 < τ) :
    (s.real m).k / (n * (s.real m).k + (s.real m).j) ≤ 1 / (n + τ) := by
  have hd := add_pos_of_nonneg_of_pos (mul_nonneg hn.le h.kn) h.jp
  rw [div_le_div_iff₀ hd (add_pos hn ht)]
  linarith only [h.time]

theorem Stage.ratio {τ m : ℝ} {s : Tier} (h : Stage τ m s) (ht : 0 < τ) :
    1 / (1 + 3 * τ^2 / (3 * τ + 1)) ≤ (s.real m).r / (s.real m).v := by
  rw [div_le_div_iff₀ (by positivity) h.tv]
  have hp : 0 < 3 * τ + 1 := by positivity
  field_simp
  linarith only [h.extra]


end SPR.N9.FreeDomain
end
