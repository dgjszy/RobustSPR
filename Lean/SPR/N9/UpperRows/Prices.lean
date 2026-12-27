import SPR.N9.NearChord.Low

/-!
# One amplitude at the three final upper contacts
-/
namespace SPR.N9.LastSeven.Face
noncomputable section

open Polynomial SPR.General SPR.General.RadiusBound Bands Normal Limit
open scoped Topology
open Ratio
variable (M : Face)

def front (t e b : ℝ) := Real.log t + gap M.c t + gap M.d t + gap e t + gap b t -
    gap M.r t - gap M.s t - gap M.ρ t - gap M.π t

def rear (t v o : ℝ) := gap M.j t + gap v t + gap t M.z + gap t o -
    gap M.h t - gap M.γ t - gap t M.l - gap M.δ t

theorem charged {x y : ℝ} (h : x ≠ y) : Tag (x-y) (gap y x) :=
  ⟨sub_ne_zero.mpr h,rfl⟩

theorem amplitude (b : Bool) {t e A v o : ℝ} (ht : M.w ≤ t) (hl : t < M.l)
    (hj : t ≠ M.j) (hd : t ≠ M.δ) (he : e < t) (ha : A < t) (hv : t ≠ v) (ho : t < o)
    (hp : (M.H b).eval t = (t-e)*(t-A)*(t-v)*(t-o))
    (hz : (M.D.Q true b).eval t = 0) :
    Real.log M.μ - Real.log M.σ = M.front t e A + M.rear t v o := by
  have hg := M.gw.trans_le ht
  have hs := M.sg.trans hg
  have hr := M.rs.trans hs
  have hπ := M.πi.trans (M.ig.trans hg)
  have h₁ := ((Tag.same M.mp).mul ((((Tag.up hr).mul (Tag.up hs)).mul
    (Tag.up (M.hL.trans (M.Lw.trans_le ht)))).mul (Tag.down hl))).mul
    ((((Tag.up (M.ρπ.trans hπ)).mul (Tag.up hπ)).mul
      (Tag.up (M.γL.trans (M.Lw.trans_le ht)))).mul (charged hd))
  have h₂ := ((Tag.same (M.gp.trans hg)).mul ((Tag.same M.sp).mul
    ((((Tag.up (M.cg.trans hg)).mul (Tag.up (M.dg.trans hg))).mul (charged hj)).mul
      (Tag.down (hl.trans (M.lq.trans M.qz)))))).mul
    ((((Tag.up he).mul (Tag.up ha)).mul (charged hv)).mul (Tag.down ho))
  change (M.Xw*M.F true + X*M.Cw*M.H b).eval t = 0 at hz
  rw [eval_add,eval_mul,eval_mul,eval_mul,eval_X,M.weakX,M.F_high,M.weakC,hp] at hz
  have hh := h₁.read h₂.neg (by
    rw [← eq_neg_of_add_eq_zero_left hz]
    unfold μ
    ac_rfl)
  unfold front rear
  linarith only [hh]

end
end SPR.N9.LastSeven.Face
