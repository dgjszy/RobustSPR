import SPR.N9.Units.Pin
import SPR.N9.Normal.Chords
import SPR.N9.Opposed.Square
import SPR.N8.Five.Signs

/-!
# Seven marked rows and a movable minimum of the even-width quotient
-/

namespace SPR.N9.Quartet

noncomputable section

open Polynomial Bands Ratio Normal

open Filter Topology

/-- Extend the even difference at the lower odd edge by a factor a.
Only a local minimum will be needed. -/
def tilted (D : Data) (a z : ℝ) :=
  (D.Q false false).eval z + a * ((D.Q true false).eval z - (D.Q false false).eval z)

/-- Two possible sources for the left derivative. The second uses both
the true upper-corner zero and only a *left* comparison of quotients. -/
def Source (D : Data) (a m : ℝ) : Prop :=
  (∀ᶠ z in 𝓝 m, 0 ≤ tilted D a z) ∨
  (D.w 6 < m ∧ (D.Q true true).eval m = 0 ∧
    ∀ᶠ z in 𝓝 m, z < m → 0 ≤ tilted D a z)

structure Frame where
  D : Data
  ok : D.Valid
  weak : ∀ e, (D.P e).coeff 4 = 1
  monic : (D.A true false).coeff 4 = 1
  first : Pin D 0 true
  a₁ : Pin D 3 false
  a₂ : Pin D 3 true
  b₁ : Pin D 4 false
  b₂ : Pin D 4 true
  m : ℝ
  before : D.w 5 < m
  limit : m ≤ D.z true false 2
  gain : ℝ
  high : 1 ≤ gain
  right : Pin D 6 true
  last : Pin D 8 false

/-- Extra data for a minimum on the left strip. The common interpolation
and distance calculations do not assume a minimum or a choice of unit. -/
class Frame.Active (L : Frame) : Prop where
  hit : tilted L.D L.gain L.m = 0
  source : Source L.D L.gain L.m
  step : L.right.t = L.m + 1

namespace Frame

variable (L : Frame) [h : L.Active]

theorem hit : tilted L.D L.gain L.m = 0 := h.hit
theorem source : Source L.D L.gain L.m := h.source
theorem step : L.right.t = L.m + 1 := h.step

end Frame

/-- Normalize by the gap between the tentative minimum and the right pin. -/
theorem ofSource {D : Data} (V : D.Valid)
    (t : Pin D 0 true) (u : Pin D 3 false) (v : Pin D 3 true)
    (x : Pin D 4 false) (y : Pin D 4 true) (p : Pin D 6 true) (w : Pin D 8 false)
    {m a : ℝ} (hm : D.w 5 < m) (hn : m ≤ D.z true false 2)
    (ha : 1 ≤ a) (he : tilted D a m = 0)
    (hl : Source D a m) : ∃ L : Frame, L.Active := by
  have hp := hn.trans_lt ((V.bands true false false true 2 3 (by decide)).trans
    (p.after false true 3 (by decide) (by decide)))
  obtain ⟨M,hs,h₁,h₂⟩ := Units.Change.choose V (sub_pos.mpr hp)
  have hq (z : ℝ) : tilted (M.move D) a z = M.s false * M.r false * tilted D a (M.h * z) := by
    rw [tilted,tilted,M.sheet,M.sheet,M.read,M.read]
    ring
  have hh := M.hp
  refine ⟨⟨M.move D,M.valid _ V,h₁,h₂,M.pin t,M.pin u,M.pin v,M.pin x,M.pin y,
    m / M.h,div_lt_div_of_pos_right hm hh,div_le_div_of_nonneg_right hn hh.le,
    a,ha,M.pin p,M.pin w⟩,⟨?_,?_,?_⟩⟩
  · change tilted (M.move D) a (m / M.h) = 0
    rw [hq,mul_div_cancel₀ _ hh.ne',he,mul_zero]
  · change Source (M.move D) a (m / M.h)
    have ht : Tendsto (fun z => M.h * z) (𝓝 (m / M.h)) (𝓝 m) := by
      simpa only [Pi.mul_apply,mul_div_cancel₀ _ hh.ne'] using!
        (continuous_const.mul continuous_id : Continuous (fun z : ℝ => M.h * z)).tendsto (m / M.h)
    rcases hl with hl|⟨hj,hz,hl⟩
    · left
      filter_upwards [ht.eventually hl] with z h
      rw [hq]
      exact mul_nonneg (mul_pos (M.sp _) (M.rp _)).le h
    right
    refine ⟨div_lt_div_of_pos_right hj hh,?_,?_⟩
    · rw [M.sheet,M.read,mul_div_cancel₀ _ hh.ne',hz,mul_zero]
    filter_upwards [ht.eventually hl] with z h
    intro hlt
    rw [hq]
    exact mul_nonneg (mul_pos (M.sp _) (M.rp _)).le (h (by
      rw [mul_comm]
      exact (lt_div_iff₀ hh).mp hlt))
  · change p.t / M.h = m / M.h + 1
    field_simp
    linarith only [hs]

/-- A genuine left pin gives a minimum with gain one. -/
theorem choose {D : Data} (V : D.Valid)
    (t : Pin D 0 true) (u : Pin D 3 false) (v : Pin D 3 true)
    (x : Pin D 4 false) (y : Pin D 4 true) (m : Pin D 5 false)
    (p : Pin D 6 true) (w : Pin D 8 false) : ∃ L : Frame, L.Active := by
  have hn := (m.before false true 2 (by decide) (by decide)).trans
    (V.bands false true true false 2 2 (by decide))
  apply ofSource V t u v x y p w (m.left 5 (by decide) (by decide)) hn.le le_rfl
  · simp [tilted,m.zero true false (by decide) (by decide)]
  left
  filter_upwards [lt_mem_nhds m.pos] with z hz
  simpa [tilted] using (V.sheet true false).nonneg z hz.le

namespace Frame

variable (L : Frame)

abbrev τ := L.first.t
abbrev u := L.a₁.t
abbrev v := L.a₂.t
abbrev x := L.b₁.t
abbrev y := L.b₂.t
abbrev p := L.right.t
abbrev w := L.last.t

abbrev r := L.D.w 1
abbrev c := L.D.w 2
abbrev s := L.D.w 3
abbrev d := L.D.w 4
abbrev h := L.D.w 5
abbrev j := L.D.w 6
abbrev l := L.D.w 7
abbrev z := L.D.w 8
abbrev α := L.D.z false false 0
abbrev i := L.D.z false false 1
abbrev k := L.D.z false false 2
abbrev n := L.D.z false false 3
abbrev ρ := L.D.z false true 0
abbrev π := L.D.z false true 1
abbrev γ := L.D.z false true 2
abbrev δ := L.D.z false true 3
abbrev η := L.D.z true false 0
abbrev B := L.D.z true false 1
abbrev N := L.D.z true false 2
abbrev o := L.D.z true false 3

abbrev ξ := L.D.z true true 0
abbrev A := L.D.z true true 1
abbrev N₁ := L.D.z true true 2
abbrev o₁ := L.D.z true true 3

abbrev S := L.D.Q false false
abbrev Q := L.D.Q false true
abbrev H := L.D.A true false
abbrev H₁ := L.D.A true true
abbrev E := L.D.W false
abbrev W := L.D.W true

def U (t : ℝ) := (t - L.u) * (t - L.v)
def V (t : ℝ) := (t - L.x) * (t - L.y)
def T (t : ℝ) := t * (t - L.c) * (t - L.d) * (t - L.j) * (t - L.z)
def X₀ (t : ℝ) := (t - L.r) * (t - L.s) * (t - L.h) * (t - L.l)

end Frame

end
end SPR.N9.Quartet
