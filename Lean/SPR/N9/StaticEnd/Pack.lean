import SPR.N9.Transport.Box
import SPR.N9.Transport.Stability

/-!
# Recover the nine independent physical intervals from four quartics

Only coefficient order, positive leading coefficients and interlaced
closed bands are used. Equal coefficient endpoints are allowed.
-/
namespace SPR.N9.StaticEnd
noncomputable section
open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound Bands

/-- A real quartic pair for each of the two parity axes. -/
structure Pack where
  A : Bool → Bool → ℝ[X]
  z : Bool → Bool → Fin 4 → ℝ
  deg : ∀ e u, (A e u).natDegree ≤ 4
  top : ∀ e u, 0 < (A e u).coeff 4
  monic : ∀ u, (A true u).coeff 4 = 1
  widths : ∀ e k, (A e false).coeff k ≤ (A e true).coeff k
  pos : ∀ e u i, 0 < z e u i
  root : ∀ e u i, (A e u).eval (z e u i) = 0
  bands : ∀ e u f v i j, level e i < level f j → z e u i < z f v j
  order : ∀ e i, z e (early i) i ≤ z e (!early i) i

namespace Pack
variable (M : Pack)

def read (j : Fin 9) (u : Bool) :=
  (M.A (j.val % 2 == 1) u).coeff (j.val / 2)

def endpoint (u : Bool) (j : Fin 9) :=
  if j.val / 2 % 2 = 0 then M.read j u else -M.read j (!u)

def box : Box 9 where
  lower := M.endpoint false
  upper := M.endpoint true
  ordered := by
    intro j
    unfold endpoint
    split
    · exact M.widths _ _
    exact neg_le_neg (M.widths _ _)

theorem ordinary (u : Bool) (j : Fin 9) :
    (corner M.box u u).coeff j = (-1) ^ (j.val / 2) * M.read j u := by
  rw [corner_coeff, neg_one_pow_eq_pow_mod_two]
  rcases Nat.mod_two_eq_zero_or_one (j.val / 2) with h|h <;>
    cases u <;> simp [box, endpoint, h]

theorem low (e u : Bool) (k : ℕ) (hk : 2 * k + e.toNat < 9) :
    (edge M.box e u).coeff k = (M.A e u).coeff k := by
  let j : Fin 9 := ⟨2 * k + e.toNat, hk⟩
  have ha : (j.val % 2 == 1) = e := by cases e <;> simp [j, Nat.add_mod]
  have he : j.val / 2 = k := by cases e <;> dsimp [j] <;> omega
  rw [edge, axial_coeff]
  change (-1) ^ k * (corner _ u u).coeff j = _
  rw [M.ordinary, read, ha, he, ← mul_assoc, ← mul_pow]
  norm_num

/-- Rebuilding the box preserves both axes, including the leading term. -/
theorem physical (e u : Bool) : edge M.box e u = M.A e u := by
  ext k
  rcases lt_trichotomy (2 * k + e.toNat) 9 with h|h|h
  · exact M.low e u k h
  · cases e
    · simp only [Bool.toNat_false] at h
      omega
    simp only [Bool.toNat_true] at h
    have he : k = 4 := by omega
    rw [he, Transport.top_odd, M.monic]
  have hk : 4 < k := by cases e <;> dsimp at h <;> omega
  rw [coeff_eq_zero_of_natDegree_lt ((M.deg _ _).trans_lt hk)]
  rw [edge, axial_coeff, coeff_eq_zero_of_natDegree_lt ((corner_mem _ _ _).2.1.trans_lt h)]
  ring

variable {a : ℝ[X]}

theorem inside (ha : M.box.Contains a) (e : Bool) (i : Fin 4) :
    ∃ t ∈ Set.Icc (M.z e (early i) i) (M.z e (!early i) i), (axial e a).eval t = 0 := by
  have hl := (edge_bounds ha e (M.pos e false i).le).1
  have hu := (edge_bounds ha e (M.pos e true i).le).2
  rw [M.physical, M.root] at hl hu
  have hs := M.order e i
  cases h : early i
  · rw [h] at hs
    exact intermediate_value_Icc' hs (axial e a).continuous.continuousOn ⟨hu,hl⟩
  rw [h] at hs
  exact intermediate_value_Icc hs (axial e a).continuous.continuousOn ⟨hu,hl⟩

theorem stable : M.box.Stable := by
  intro a ha
  choose e he heval using M.inside ha false
  choose o ho hoval using M.inside ha true
  have h₁ (i j : Fin 4) (hij : i ≤ j) : e i < o j :=
    (he i).2.trans_lt ((M.bands _ _ _ _ i j (by simp [level]; omega)).trans_le (ho j).1)
  have h₂ (i j : Fin 4) (hij : i < j) : o i < e j :=
    (ho i).2.trans_lt ((M.bands _ _ _ _ i j (by simp [level]; omega)).trans_le (he j).1)
  have hp (i) := (M.pos false (early i) i).trans_le (he i).1
  have h₈ := (coeff_bounds ha false 4).1
  rw [M.physical, axial_coeff] at h₈
  norm_num at h₈
  exact Transport.stable_of_bands ha.1 ha.2.1 ((M.top _ _).trans_le h₈)
    e o hp h₁ h₂ heval hoval

end Pack
end
end SPR.N9.StaticEnd
