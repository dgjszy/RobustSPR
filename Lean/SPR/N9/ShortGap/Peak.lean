import SPR.N9.ShortGap.Credit

/-!
# Interior reading of the width polynomial including the closed right endpoint
-/

namespace SPR.N9.ShortGap

noncomputable section


open SPR.N8 SPR.N8.Stack SPR.N8.Certificate.Grid
open SPR.N8.Stack.Test (vl vh rl rh ql qh bl bh mh)
open SPR.N8.Horizontal.Test (l1 l2 l3 l4 h1 h2 h3 h4 val Exact exact_val below above)

namespace Inside

variable {F : Scale} {b : Cell} (h : Inside F b)

include h

theorem sample {x : ℝ} (hx : F.I < x) (hu : x ≤ 1) :
    (1 - x) * (x - F.I) * (x + F.q) <
      (F.G - F.q) * (1 + F.G) * (F.I + F.G) * ((F.W - F.G) / (F.W + x)) := by
  have hg := F.qp.trans h.hf.edge
  have hw := hg.trans h.hf.remote
  have hp := F.Ip.trans hx
  rw [← mul_div_assoc,lt_div_iff₀ (add_pos hw hp)]
  rcases hu.eq_or_lt with rfl|ht
  · rw [sub_self,zero_mul,zero_mul,zero_mul]
    exact mul_pos (mul_pos (mul_pos (sub_pos.mpr h.hf.edge) (add_pos one_pos hg))
      (add_pos F.Ip hg)) (sub_pos.mpr h.hf.remote)
  exact h.hf.peak x hx ht

omit h in
private theorem rearrange {a b c r : Fr} {x y z : ℝ} (ha : Hi (a * r) x)
    (hb : Hi b y) (hc : Hi c z) : Hi (a * b * c * r) (x * y * z) := by
  have he : a * b * c * r = a * r * b * c := by
    change Fr.mk (a.n * b.n * c.n * r.n) (a.d * b.d * c.d * r.d) =
      Fr.mk (a.n * r.n * b.n * c.n) (a.d * r.d * b.d * c.d)
    congr 1 <;> ac_rfl
  rw [he]
  exact (ha.mul hb).mul hc

set_option maxHeartbeats 800000 in
-- The sample shares its rational endpoints with the far root comparison.
theorem peak_ok {j : ℕ} (hc : charge b j = true) : peak b (lower b j) = false := by
  apply Bool.eq_false_iff.mpr
  intro he
  unfold peak at he
  dsimp only at he
  rw [Bool.and_eq_true] at he
  obtain ⟨h₁,h₂⟩ := he
  have hd : 0 < (inner b (lower b j)).d := by
    have hh := h₁
    rw [Fr.valid,Bool.and_eq_true,decide_eq_true_eq] at hh
    exact Nat.pos_of_mul_pos_right hh.1
  let i := val (inner b (lower b j))
  have hi : Horizontal.Test.Exact (inner b (lower b j)) i := exact_val _ hd
  have hp : F.I ≤ i := above (h.highI hc) hd
  have ht := hi.2.check l1 h₁
  have hl₅ : Lo 5 5 := by simpa using Lo.nat 5
  have hh₅ : Hi 5 5 := by simpa using Hi.nat 5
  let x := i + (1 - i) * (3 / 5)
  have hx : F.I < x := by unfold x; linarith only [hp,F.It]
  have hu : x ≤ 1 := by unfold x; linarith only [ht]
  have hr := Stack.Test.plus hi (Stack.Test.times (Stack.Test.minus Stack.Test.ex1 hi ht)
    ⟨l3.div hh₅ (by norm_num),h3.div hl₅ (by norm_num)⟩)
  have hleft := (((l1.sub hr.2 hu).mul (hr.1.sub (h.highI hc) hx.le)).mul (hr.1.add h.lowQ))
  have hright := rearrange (h.cost hc hr.1) (h1.add h.highLimit) ((h.highI hc).add h.highLimit)
  have e := hright.check hleft h₂
  have em : (F.G - F.q) * ((F.W - F.G) / (F.W + x)) * (1 + F.G) * (F.I + F.G) ≤
      (1 - x) * (x - F.I) * (x + F.q) := by
    rw [← mul_div_assoc]
    exact e
  apply (h.sample hx hu).not_ge
  exact le_trans (le_of_eq (by ac_rfl)) em


end Inside
end
end SPR.N9.ShortGap

