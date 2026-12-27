import SPR.N9.SplitGain.Joint
import SPR.N9.PolePair.Uniqueness
import SPR.N9.PolePair.Series

/-!
# Using the two actual minima to clear the cubic remainder
-/

namespace SPR.N9.SplitGain

noncomputable section

open Polynomial Bands Ratio Normal

namespace Frame

variable (L : Frame)

open PolePair

theorem pre_pos {t : ℝ} (hs : L.s < t) (hk : t < L.k) :
    0 < L.bottom t * (t - L.r) * (t - L.s) :=
  mul_pos (mul_pos (L.bottom_pos hk) (sub_pos.mpr (L.rs.trans hs))) (sub_pos.mpr hs)

theorem raw_nonneg (t : ℝ) (hs : L.s < t) (hk : t < L.k) : 0 ≤ L.rawQ t := by
  apply nonneg_of_mul_nonneg_right _ (L.pre_pos hs hk)
  rw [L.raw_identity hk (L.rs.trans hs).ne hs.ne]
  exact (L.ok.sheet false true).nonneg t (L.rp.trans (L.rs.trans hs)).le

theorem raw_zero {t : ℝ} (hs : L.s < t) (hk : t < L.k)
    (hz : L.Q.eval t = 0) : L.rawQ t = 0 := by
  have he := L.raw_identity hk (L.rs.trans hs).ne hs.ne
  exact (mul_eq_zero.mp (he.trans hz)).resolve_left (L.pre_pos hs hk).ne'

theorem smooth (S : L.Five) (t : ℝ) (hs : L.s < t) (hk : t < L.k) :
    DifferentiableAt ℝ (L.group S) t := by
  have h₁ := sub_ne_zero.mpr (L.rs.trans hs).ne
  have h₂ := sub_ne_zero.mpr hs.ne
  have h₃ : DifferentiableAt ℝ L.lowPair t := by
    unfold lowPair
    fun_prop (disch := assumption)
  have h₄ : DifferentiableAt ℝ (fun x ↦ ∑ i, (S i).f x) t :=
    DifferentiableAt.fun_sum (A := fun i ↦ (S i).f) (fun i _ ↦ (S i).diff L.kh hk)
  exact h₃.add h₄

def start := (L.s - L.r) * L.P₁

structure Resolution where
  S : L.Five
  mass : (∑ i, (S i).m) = L.P₂ - L.P₁
  bill : (∑ i, (S i).pay L.s) = L.start
  read : ∀ t < L.k, L.r ≠ t → L.s ≠ t → L.rawQ t = PolePair.W L.u L.v t * L.group S t

theorem resolution : Nonempty L.Resolution := by
  obtain ⟨S,hS⟩ := L.joined
  have hu := L.raw_zero L.su (L.uv.trans L.vk) (L.low.zero false true (by decide) (by decide))
  have hv := L.raw_zero L.sv L.vk (L.high.zero false true (by decide) (by decide))
  obtain ⟨h₁,h₂,h₃⟩ := hS.unique L.rs L.su L.uv L.vk L.raw_nonneg hu hv (L.smooth S)
  refine ⟨S,by linarith only [h₁],?_,h₃⟩
  have h₄ : (∑ i, (S i).pay L.s) = (∑ i, (S i).next L.v) +
      (2 * L.u + 2 * L.v - L.s) * ∑ i, (S i).m := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Atom.pay,Atom.next]
    ring
  rw [lowNext] at h₂
  rw [start]
  linear_combination h₄ + h₂ + (2 * L.u + 2 * L.v - L.s) * h₁

end Frame

end
end SPR.N9.SplitGain

