import SPR.N9.RatioCost.Lower

/-!
# Use the same low root E in all three estimates
-/
namespace SPR.N9.RatioCost
noncomputable section

namespace Cap
theorem cheaper {P Q : Cap} {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1)
    (hp : P.p = Q.p) (hy : P.Y = Q.Y) (h₁ : 1 ≤ P.Y) (h : Q.dist ≤ P.dist) :
    Q.cost v ≤ P.cost v := by
  have hm : P.m ≤ Q.m := by
    rw [P.value,Q.value,← hp,← hy]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr h₁)) _
  have ht : P.b - P.e ≤ Q.b - Q.e := by
    rw [P.intercept,Q.intercept,← hp,← hy]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left h (zero_le_one.trans h₁)) _
  have hn : 0 < 1 - v * (P.b - P.e) := by
    have hc := P.cost_pos hv hv'
    rw [cost,lt_div_iff₀ P.pos,zero_mul] at hc
    exact hc
  exact (div_le_div_of_nonneg_right (sub_le_sub_left (mul_le_mul_of_nonneg_left ht hv) 1)
    Q.pos.le).trans (div_le_div_of_nonneg_left hn.le P.pos hm)
end Cap

namespace Chart
variable (C : Chart) {B H x v : ℝ}
def later (h₁ : C.b < x) (h₂ : x < C.p) : Chart :=
  ⟨x,C.p,C.δ,C.bp.trans h₁,h₂,C.p1,C.dp⟩

theorem high (hb : 0 ≤ B) (hb' : B ≤ 1) (hh : 0 ≤ H) (hh' : H ≤ 1) :
    1 ≤ C.model B H C.p := by
  have hu := C.down hb hb'
  have hv := C.down hh hh'
  rw [model,term,one_le_div (pos_prod hb' hh' C.pp C.p1)]
  refine le_trans ?_ (one_le_pow₀ (C.affine.xy.trans C.affine.yz))
  unfold prod
  have hp := sub_pos.mpr C.p1
  have hl := mul_le_of_le_one_right hp.le (hu.xy.trans hu.yz)
  exact (mul_le_of_le_one_right (mul_pos hp hu.pos).le (hv.xy.trans hv.yz)).trans
    (hl.trans (sub_le_self _ C.pp.le))

theorem lower (hb : 0 ≤ B) (hb' : B ≤ 1) (hh : 0 ≤ H) (hh' : H ≤ 1)
    (hv : 0 ≤ v) (hv' : v ≤ 1) (h₁ : C.b < x) (h₂ : x < C.p) :
    ((C.later h₁ h₂).cap hb hb' hh hh').cost v ≤ (C.cap hb hb' hh hh').cost v := by
  apply Cap.cheaper (P := C.cap hb hb' hh hh')
    (Q := (C.later h₁ h₂).cap hb hb' hh hh') hv hv' rfl rfl (C.high hb hb' hh hh')
  rw [Cap.dist,Cap.dist,div_le_div_iff₀ ((C.later h₁ h₂).cap hb hb' hh hh').inc
    (C.cap hb hb' hh hh').inc]
  change (C.p - x) * (C.model B H C.p - C.model B H C.b) ≤
    (C.p - C.b) * (C.model B H C.p - C.model B H x)
  linarith only [(C.convex C.bp h₁ h₂ C.p1 hb hb' hh hh').turn]
end Chart

end
end SPR.N9.RatioCost
