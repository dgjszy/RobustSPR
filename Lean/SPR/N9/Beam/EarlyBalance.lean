import SPR.N9.Beam.EarlyRead

/-!
# Products and sums at the two contacts on the upper even edge
-/

namespace SPR.N9.Beam

noncomputable section

open SplitGain Normal

namespace View

variable (P : View)


open Filter Topology

def M₀ := P.I P.L.d - P.I P.L.h + P.I P.L.j - P.I P.L.l + P.I P.L.z
def M := P.M₀ - P.step + P.I 0
def N := P.I P.L.B - P.I P.L.γ + P.I P.L.L₃ - P.I P.L.δ + P.I P.L.o
def Δ := P.I P.L.c - P.I P.L.π
def pair (x y : ℝ) := P.A x * P.A y
def triple (x y z : ℝ) := P.pair x y * P.A z

theorem earlyNonzero : P.L.X.eval P.L.a * P.L.F₁.eval P.L.a ≠ 0 := by
  apply mul_ne_zero
  · rw [P.L.weakX]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr P.L.ra.ne')
      (sub_ne_zero.mpr P.L.as.ne)) (sub_ne_zero.mpr P.L.ah.ne')) (sub_ne_zero.mpr P.L.al.ne')
  rw [P.L.readF₁]
  exact mul_ne_zero P.L.μp.ne' (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (sub_ne_zero.mpr P.L.aρ.ne) (sub_ne_zero.mpr P.L.aπ.ne))
      (sub_ne_zero.mpr P.aγ.ne')) (sub_ne_zero.mpr P.aδ.ne'))

theorem earlyBalance :
    (1 - P.m) * P.A P.L.π * (P.earlyAxis.m * P.pair P.L.h P.L.l) *
        P.pair P.L.γ P.L.δ * (-P.A P.L.ρ) =
      P.A P.L.c * (P.A 0 * P.triple P.L.d P.L.j P.L.z) *
        P.triple P.L.B P.L.L₃ P.L.o * (-P.A P.L.η) ∧
    P.M + P.N = 1 - P.Δ + (P.I P.L.ρ - P.I P.L.η) := by
  have h₁ := P.L.first.zero true false (by decide) (by decide)
  have h₂ := P.next.zero true false (by decide) (by decide)
  have hm : IsLocalMin (fun t => P.L.X.eval t * P.L.F₁.eval t +
      t * P.L.C.eval t * P.L.H.eval t) P.L.a := by
    filter_upwards [lt_mem_nhds P.L.ap] with t ht
    change P.L.X.eval P.L.a * P.L.F₁.eval P.L.a + _ ≤ _
    rw [← P.L.sheet true false,← P.L.sheet true false,h₁]
    exact (P.L.ok.sheet _ _).nonneg _ (le_of_lt ht)
  rw [P.L.sheet] at h₁ h₂
  obtain ⟨hv,hd⟩ := (P.earlyX.mul P.earlyF).equal
    ((P.earlyId.mul P.earlyC).mul P.earlyH) h₁ h₂ P.earlyNonzero hm
  have er : P.A P.L.r = 1 := by rw [A,P.Ir,zero_mul,sub_zero]
  have es : P.A P.L.s = 1 - P.m := by rw [A,P.Is,one_mul]
  rw [er,es,one_mul] at hv
  rw [P.Ir,P.Is] at hd
  constructor
  · unfold triple pair
    simp only [mul_neg]
    apply neg_inj.mpr
    convert hv using 1 <;> ac_rfl
  change _ = _ + P.step at hd
  unfold M M₀ N Δ
  linarith only [hd]

end View

end
end SPR.N9.Beam

