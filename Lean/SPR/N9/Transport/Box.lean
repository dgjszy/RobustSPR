import SPR.General.Loss.Sandwich
import SPR.N9.Bands.Slot

/-!
# Translate each squared-frequency endpoint, retaining a fraction of the even width
-/

namespace SPR.N9.Transport

noncomputable section

open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound Bands

variable {K : Box 9} {b : ℝ[X]} {d : Pattern}

/-- These polynomials are axis values. Reinstating the alternating signs
of their coefficients below gives the physical intervals. -/
def axisEnd (K : Box 9) (c r : ℝ) (e u : Bool) :=
  taylor c (edge K e false) +
    if u then C (if e then 1 else r) * taylor c (width K e) else 0

def read (K : Box 9) (c r : ℝ) (j : Fin 9) (u : Bool) :=
  (axisEnd K c r (j.val % 2 == 1) u).coeff (j.val / 2)

def endpoint (K : Box 9) (c r : ℝ) (u : Bool) (j : Fin 9) :=
  if j.val / 2 % 2 = 0 then read K c r j u else -read K c r j (!u)

variable {c r : ℝ}

theorem lower_end (K : Box 9) (c r : ℝ) (e : Bool) :
    axisEnd K c r e false = taylor c (edge K e false) := by simp [axisEnd]

theorem upper_end (K : Box 9) (c r : ℝ) (e : Bool) :
    axisEnd K c r e true =
      taylor c (edge K e false) + C (if e then 1 else r) * taylor c (width K e) := rfl

theorem full (K : Box 9) (c : ℝ) (e u : Bool) :
    axisEnd K c 1 e u = taylor c (edge K e u) := by
  cases u
  · exact lower_end _ _ _ _
  rw [upper_end,ite_self,C_1,one_mul,width,map_sub]
  ring

theorem odd_full (K : Box 9) (c r : ℝ) (u : Bool) :
    axisEnd K c r true u = taylor c (edge K true u) := full K c true u

theorem end_order (K : Box 9) (hc : 0 ≤ c) (hr : 0 ≤ r) (e : Bool) (k : ℕ) :
    (axisEnd K c r e false).coeff k ≤ (axisEnd K c r e true).coeff k := by
  rw [lower_end,upper_end,coeff_add,coeff_C_mul]
  exact le_add_of_nonneg_right (mul_nonneg (by split <;> first | exact hr | exact zero_le_one)
    (width_shift hc K e k))

theorem ordered (K : Box 9) (hc : 0 ≤ c) (hr : 0 ≤ r) (j : Fin 9) :
    endpoint K c r false j ≤ endpoint K c r true j := by
  unfold endpoint
  split
  · exact end_order K hc hr _ _
  exact neg_le_neg (end_order K hc hr _ _)

/-- This remains an independent box. No correlation of translated
coefficient intervals is carried along. -/
def box (K : Box 9) (hc : 0 ≤ c) (hr : 0 ≤ r) : Box 9 where
  lower := endpoint K c r false
  upper := endpoint K c r true
  ordered := ordered K hc hr

theorem ordinary (K : Box 9) (hc : 0 ≤ c) (hr : 0 ≤ r) (u : Bool) (j : Fin 9) :
    (corner (box K hc hr) u u).coeff j =
      (-1)^(j.val / 2) * read K c r j u := by
  rw [corner_coeff,neg_one_pow_eq_pow_mod_two]
  rcases Nat.mod_two_eq_zero_or_one (j.val / 2) with h|h <;>
    cases u <;> simp [box,endpoint,h]

theorem low_coeff (K : Box 9) (hc : 0 ≤ c) (hr : 0 ≤ r)
    (e u : Bool) (k : ℕ) (hk : 2 * k + e.toNat < 9) :
    (edge (box K hc hr) e u).coeff k = (axisEnd K c r e u).coeff k := by
  let j : Fin 9 := ⟨2 * k + e.toNat,hk⟩
  have ha : (j.val % 2 == 1) = e := by
    cases e <;> simp [j,Nat.add_mod]
  have he : j.val / 2 = k := by cases e <;> dsimp [j] <;> omega
  rw [edge,axial_coeff]
  change (-1)^k * (corner _ u u).coeff j = _
  rw [ordinary,read,ha,he,← mul_assoc,← mul_pow]
  norm_num

theorem end_degree (hs : K.Stable) (c r : ℝ) (e u : Bool) :
    (axisEnd K c r e u).natDegree ≤ 4 := by
  cases u
  · rw [lower_end,natDegree_taylor,edge_degree hs]
  rw [upper_end]
  apply natDegree_add_le_of_degree_le
  · rw [natDegree_taylor,edge_degree hs]
  refine (natDegree_C_mul_le ..).trans ?_
  rw [natDegree_taylor,width]
  exact (natDegree_sub_le _ _).trans (max_le (edge_degree hs _ _).le (edge_degree hs _ _).le)

theorem quartic (hs : K.Stable) (c : ℝ) (e u : Bool) :
    (taylor c (edge K e u)).coeff 4 = (edge K e u).leadingCoeff := by
  have h := coeff_taylor_natDegree c (edge K e u)
  rwa [edge_degree hs] at h

theorem top_odd (K : Box 9) (u : Bool) : (edge K true u).coeff 4 = 1 := by
  rw [edge,axial_coeff,show 2*4+Bool.toNat true = 9 by decide,coeff_top (corner_mem K u u)]
  norm_num

theorem physical (hs : K.Stable) (hc : 0 ≤ c) (hr : 0 ≤ r) (e u : Bool) :
    edge (box K hc hr) e u = axisEnd K c r e u := by
  ext k
  rcases lt_trichotomy (2 * k+e.toNat) 9 with h|h|h
  · exact low_coeff K hc hr e u k h
  · cases e
    · simp only [Bool.toNat_false] at h
      omega
    simp only [Bool.toNat_true] at h
    have he : k = 4 := by omega
    rw [he,top_odd,odd_full,quartic hs,leadingCoeff,edge_degree hs,top_odd]
  have hk : 4 < k := by cases e <;> dsimp at h <;> omega
  rw [show (axisEnd K c r e u).coeff k = 0 from
    coeff_eq_zero_of_natDegree_lt ((end_degree hs _ _ _ _).trans_lt hk)]
  rw [edge,axial_coeff,coeff_eq_zero_of_natDegree_lt ((corner_mem _ _ _).2.1.trans_lt h)]
  ring

end
end SPR.N9.Transport

