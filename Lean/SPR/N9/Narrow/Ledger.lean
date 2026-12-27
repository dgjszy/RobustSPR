import SPR.N9.Narrow.Triple
import SPR.N9.Narrow.Preserve

/-!
# Decomposition of the two prices into positive and paired entries
-/

namespace SPR.N9.Billing

noncomputable section

open Narrow

namespace Site

variable (S : Site)


def u₀ (s : ℕ) := 1 + (s : ℝ) * S.B * S.p
def due (s : ℕ) :=
  s * ((S.p - S.t₀ * S.V) * (1 + S.p) + S.p * S.δ * S.f₀) / S.u₀ s -
    s * (2 * S.A₀ * S.t₀ * (1 + S.p)) / (3 * S.u₀ s)

/-- The fixed terms, with multiplicity k at V and sector s. -/
def layer (s k : ℕ) : Triple :=
  ⟨S.f₀ + S.ce S.f₀ + S.due s + k * S.cost S.f₀ S.V,
    S.front * S.z ^ k / S.u₀ s,
    2 / S.δ + S.eb + k * hat S.B S.V + s * S.p / S.u₀ s⟩

def part (x y : ℝ) : Triple :=
  ⟨S.cost S.f₀ x - S.cost S.f₀ y,S.fac x / S.fac y,hat S.B x - hat S.B y⟩

def entry (x : ℝ) : Triple := ⟨S.cost S.f₀ x,S.fac x,hat S.B x⟩
def pairedAt (y : ℝ) := S.part S.V y
def assess (P : Triple) := P.fee - S.tax * ((1 - (1 + S.B * P.rate) * P.mul) / S.B)

theorem part_self {x : ℝ} (hx : x ≤ S.V) : S.part x x = 1 := by
  ext <;> simp [part,div_self (S.fac_pos hx).ne']

theorem part_zero (x : ℝ) : S.part x 0 = S.entry x := by
  ext <;> simp [part,entry,cost,fac,hat]

theorem entry_zero : S.entry 0 = 1 := by rw [← S.part_zero,S.part_self S.Vp.le]

theorem u₀p (s : ℕ) : 0 < S.u₀ s :=
  add_pos_of_pos_of_nonneg one_pos
    (mul_nonneg (mul_nonneg (by positivity) S.Bp.le) S.pp.le)

theorem next_layer (s k : ℕ) : S.layer s (k + 1) = S.layer s k * S.entry S.V := by
  ext <;> simp only [Triple.fee_prod,Triple.mul_prod,Triple.rate_prod,entry,
    layer,Nat.cast_add,Nat.cast_one,pow_succ,S.facV] <;> ring

theorem due_zero : S.due 0 = 0 := by simp [due]
theorem due_one : S.due 1 = S.cp S.f₀ S.t₀ - S.supplement := by
  simp [due,cp,u₀,supplement]

end Site

end
end SPR.N9.Billing

