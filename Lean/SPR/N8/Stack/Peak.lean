import SPR.N8.Stack.Rebate
import SPR.N8.Stack.Inner

/-!
# A fixed interior sample and the degenerate endpoint
-/

namespace SPR.N8.Stack

open Polynomial

noncomputable section

open Certificate.Grid

namespace Test

open Horizontal.Test (l1 l2 l3 l4 h1 h2 h3 h4 exact_val val below above)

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
  have he : a*b*c*r = a*r*b*c := by
    change Fr.mk (a.n*b.n*c.n*r.n) (a.d*b.d*c.d*r.d) =
      Fr.mk (a.n*r.n*b.n*c.n) (a.d*r.d*b.d*c.d)
    congr 1 <;> ac_rfl
  rw [he]
  exact (ha.mul hb).mul hc

set_option maxHeartbeats 800000 in
-- The sample shares its rational endpoints with the far-root comparison.
theorem peak_ok : peak b = false := by
  apply Bool.eq_false_iff.mpr
  intro he
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp he
  have hd : 0 < (inner b).d := Nat.pos_of_mul_pos_right
    (of_decide_eq_true (Bool.and_eq_true_iff.mp h₁).1)
  let i := val (inner b)
  have hi : Horizontal.Test.Exact (inner b) i := exact_val _ hd
  have hp : F.I ≤ i := above h.highI hd
  have ht := hi.2.check l1 h₁
  have hl₅ : Lo 5 5 := by simpa using Lo.nat 5
  have hh₅ : Hi 5 5 := by simpa using Hi.nat 5
  let x := i+(1-i)*(3/5)
  have hx : F.I < x := by unfold x; linarith only [hp,F.It]
  have hu : x ≤ 1 := by unfold x; linarith only [ht]
  have hr := plus hi (times (minus ex1 hi ht)
    ⟨l3.div hh₅ (by norm_num),h3.div hl₅ (by norm_num)⟩)
  have hleft := (((l1.sub hr.2 hu).mul (hr.1.sub h.highI hx.le)).mul (hr.1.add h.lowQ))
  have hright := rearrange (h.cost hr.1) (h1.add h.highLimit) (h.highI.add h.highLimit)
  have e := hright.check hleft h₂
  have em : (F.G-F.q)*((F.W-F.G)/(F.W+x))*(1+F.G)*(F.I+F.G) ≤
      (1-x)*(x-F.I)*(x+F.q) := by
    rw [← mul_div_assoc]
    exact e
  apply (h.sample hx hu).not_ge
  exact le_trans (le_of_eq (by ac_rfl)) em

end Inside

end Test

end
end SPR.N8.Stack
