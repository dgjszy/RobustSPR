import SPR.N8.Cap445.Flat

/-!
# The two charts at a small value of the initial position
-/

namespace SPR.N8.Cap445

noncomputable section

open Chart

variable {s v z d l : ℝ} {a c e : ℕ}

/-- A common coordinate for the two small-start charts. -/
def edge (v : ℝ) := (3 + 2 * v) / (1 + v)
def pitch (v : ℝ) := 1 / (3 * (1 + v))
def lowLen (a v : ℝ) := 20 * v / (4 * a + (20 + 3 * a) * v)

theorem low_rep {u : ℝ} (_hu : 0 ≤ u) (hv : 0 ≤ v) (hp : 0 < (a : ℝ)) :
    Represents (low.data (a : ℝ) u v) (edge v + u)
      (edge v ^ 2 + 2 * pitch v * u) 0 (lowLen a v) := by
  rw [data]
  refine ⟨by positivity, by positivity, ?_, ?_, by ring, ?_⟩
  · dsimp only [edge]
    field_simp
  · dsimp only [edge, pitch]
    field_simp
  exact (div_mul_cancel₀ _ (show 4 * a + (20 + 3 * a) * v ≠ 0 by positivity)).symm

theorem below_rep (hs : 0 < s) (hv : 0 ≤ v) (hp : 0 < (a : ℝ)) :
    Represents (below.data (a : ℝ) (edge v / s - 1) v) s (s ^ 2) 0 (lowLen a v) := by
  have h : 1 + (edge v / s - 1) = edge v / s := by ring
  have hx : 0 < edge v := by unfold edge; positivity
  have he : s * (edge v / s * (1 + v)) = 3 + 2 * v := by
    rw [← mul_assoc, mul_div_cancel₀ _ hs.ne', edge, div_mul_cancel₀ _ (by positivity)]
  rw [data, h]
  refine ⟨by positivity, by positivity, ?_, ?_, by ring, ?_⟩
  · dsimp only
    rw [sq, ← mul_assoc s, he]
  · dsimp only
    rw [← mul_pow, he]
  exact (div_mul_cancel₀ _ (show 4 * a + (20 + 3 * a) * v ≠ 0 by positivity)).symm

theorem first_region {t : ℝ} (h : Box z s t d l) (ha : (a, c, e) ∈ refined)
    (hp : 0 < (a : ℝ)) (he : 0 < (e : ℝ)) (hs : 0 < s) (hv : 0 ≤ v)
    (hl : l ≤ lowLen a v) (ht : t ≤ edge v ^ 2 + 2 * pitch v * (s - edge v)) :
    original z s t d l ≤ (c : ℝ) / e := by
  have hh : Box z s t 0 l := {h with dp := le_rfl, ds := hs.le}
  have hm : lowLen a v < 1 := (div_lt_one (by positivity)).mpr
    (by linarith only [hp, mul_nonneg hp.le hv])
  apply le_trans (h.start_mono le_rfl h.dp)
  rcases le_total s (edge v) with h₂ | h₂
  · have hu := sub_nonneg.mpr ((one_le_div hs).mpr h₂)
    exact (hh.original_mono h.ts hl hm).trans (original_le
      (use_chart (fine ha (by decide : below ∈ originalRows)) hu hv h.zp h.z1
        (below_rep hs hv hp)) he h.zp hs.le (sq_nonneg _) le_rfl hs.le (h.lp.trans_le hl) hm)
  · have hu := sub_nonneg.mpr h₂
    have hr := low_rep hu hv hp
    rw [add_sub_cancel] at hr
    exact (hh.original_mono ht hl hm).trans (original_le
      (use_chart (fine ha (by decide : low ∈ originalRows)) hu hv h.zp h.z1 hr)
        he h.zp hs.le (h.tp.trans ht) le_rfl hs.le (h.lp.trans_le hl) hm)

end
end SPR.N8.Cap445
