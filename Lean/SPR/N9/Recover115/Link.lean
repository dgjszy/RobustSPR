import SPR.N9.Fifth115.Physical

/-!
# The four early transfer ratios can be charged at the known root β
-/
namespace SPR.N9.Twelve.Frame
noncomputable section

open SPR.N8
variable (D : Frame)

open Chord12 Budget115

def beforeD (t : ℝ) :=
  ratio D.a D.ρ t * ratio D.a D.η t * ratio D.b D.c t * ratio D.b D.π t

theorem early_hold : Track D.τ D.x D.β D.beforeD := by
  have h₁ := Track.same D.τa D.aρ (D.ρη.trans (D.ηb.trans D.bx)) D.xβ
  have h₂ := Track.same D.τa (D.aρ.trans D.ρη) (D.ηb.trans D.bx) D.xβ
  have h₃ := Track.same D.τb D.bc (D.cπ.trans D.πx) D.xβ
  have h₄ := Track.same D.τb (D.bc.trans D.cπ) D.πx D.xβ
  exact ((h₁.mul h₂).mul h₃).mul h₄

theorem pool_step {v p : ℝ} (ht : D.α < v) (hx : v < D.x) (hn : D.ν < D.m)
    (hp : D.j < p) : 0 < D.pool p D.x ∧ D.pool p D.x ≤ D.pool p v := by
  have hg := D.xγ.trans D.γν
  have h₁ := Bill.past hx D.αp ht
  have h₂ := Bill.down hx D.xγ (D.γν.trans hn)
  have h₃ := Bill.down hx hg hn
  have h₄ := Bill.down hx (hg.trans D.νδ) D.δn
  have h₅ := Bill.down hx D.xj' hp
  have h := (((h₁.mul h₂).mul h₃).mul h₄).mul h₅
  exact ⟨h.last,le_trans (le_mul_of_one_le_left h.last.le (le_add_of_nonneg_right
    (mul_nonneg (sub_pos.mpr hx).le h.amount))) h.compare⟩

def denomCost (p t : ℝ) := D.beforeD t * D.pool p t * D.correction t
def kernelRatio (t : ℝ) := ratio D.i D.d t * ratio D.k D.β t

theorem split_term (p t : ℝ) :
    D.early t * D.normalized t * D.correction t / (p-t) =
    D.denomCost p t * D.kernelRatio t := by
  unfold denomCost kernelRatio beforeD early pool reserve normalized
  ring

end
end SPR.N9.Twelve.Frame
