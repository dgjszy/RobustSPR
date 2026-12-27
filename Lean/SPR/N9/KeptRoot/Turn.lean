import SPR.N9.KeptRoot.Frame

/-!
# A test involving only six contacts and six weak roots

The estimate applies to either physical chart. The real lower endpoint
contributes the same K in the width bound and in the i comparison.
-/
namespace SPR.N9.FreePin.Layout
noncomputable section
open SPR.N8 Terminal Terminal.Frame ProjectedGap GapCost
variable (C : Layout) {T b e k q₀ : ℝ}

theorem kept_root (hx : C.x - C.z < T) (ht : T ≤ C.lastReach)
    (hb : C.η ≤ b) (hk : C.k ≤ k) :
    C.ξ < b + C.first.t + (k - C.z - max (C.s - C.z) (C.innerFloor T)) := by
  have ha : max (C.s - C.z) (C.innerFloor T) < C.K - C.z :=
    max_lt (sub_lt_sub_right (C.su.trans (C.ui.trans C.iK)) _)
      ((C.inside_floor hx ht).trans (sub_lt_sub_right C.iK _))
  linarith only [ha, C.odd_head, hb, hk]

/-- Upper estimate on the location of the second lower odd root. The
origin in first.t is physical. The other terms use Terminal coordinates. -/
def keptCap (q₀ : ℝ) := C.weakCap q₀ + C.first.t +
  (C.h - C.z - max (C.s - C.z) (C.innerFloor (C.weakReach q₀)))

theorem kept_bound (hx : C.x - C.z < q₀) (hq : q₀ ≤ C.q - C.z) :
    C.ξ < C.keptCap q₀ := by
  obtain ⟨_, hg, ht, hm, _⟩ := C.weak_bounds hx hq
  exact C.kept_root (hx.trans hg) ht.le hm C.kh.le

/-- No real root or amplitude is needed to apply this inequality. -/
theorem kept_turn (hx : C.x - C.z < q₀) (hq : q₀ ≤ C.q - C.z)
    (he : C.keptCap q₀ < C.v) :
    angle C.r C.s C.c C.v (C.keptCap q₀) * ((C.h - C.v) * (C.x - C.v)) <
      rebate ((C.d - C.v) * (C.d - C.s)) ((C.h - C.d) * (C.x - C.d)) :=
  C.actual_turn he (C.kept_bound hx hq)

end
end SPR.N9.FreePin.Layout
