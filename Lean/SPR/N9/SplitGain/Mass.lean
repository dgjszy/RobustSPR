import SPR.N9.SplitGain.Clear

/-!
# The second sum, the low residue and the value exactly at s
-/

namespace SPR.N9.SplitGain

noncomputable section

open Polynomial Bands Ratio Normal

namespace Frame

variable (L : Frame)

open PolePair

namespace Resolution

variable {L : Frame} (H : L.Resolution)


def help (t : ℝ) := ∑ i, (H.S i).help L.s t

def G (t : ℝ) := L.start / (t - L.r) + H.help t

theorem help_pos {t : ℝ} (ht : t < L.k) : 0 < H.help t :=
  Finset.sum_pos (fun i _ ↦ (H.S i).assist_pos L.su (L.uv.trans L.vk) L.kh ht)
    Finset.univ_nonempty

theorem start_pos : 0 < L.start := mul_pos (sub_pos.mpr L.rs) L.P₁p

theorem G_pos {t : ℝ} (hr : L.r < t) (ht : t < L.k) : 0 < H.G t :=
  add_pos (div_pos start_pos (sub_pos.mpr hr)) (H.help_pos ht)

theorem combine {t : ℝ} (ht : t < L.k) :
    H.help t = L.P₂ - L.P₁ + (t - L.s) * (∑ i, (H.S i).f t) := by
  rw [help,← H.mass,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ (H.S i).help_eq L.kh ht L.s

theorem at_s : H.G L.s = L.P₂ := by
  rw [G,H.combine (L.sv.trans L.vk),start,mul_div_cancel_left₀ _ (sub_pos.mpr L.rs).ne']
  ring

theorem budget : H.help L.s * (L.u - L.s) < L.start := by
  rw [help,← H.bill,Finset.sum_mul]
  apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
  intro i _
  rw [(H.S i).help_eq L.kh (L.sv.trans L.vk) L.s,sub_self,zero_mul,add_zero]
  exact ((H.S i).pay_gt L.su).2

theorem extracted {t : ℝ} (ht : t < L.k) (hr : L.r ≠ t) (hs : L.s ≠ t) :
    (t - L.r) * (t - L.s) * L.group H.S t = L.start + (t - L.r) * H.help t := by
  have h₁ := sub_ne_zero.mpr hr
  have h₂ := sub_ne_zero.mpr hs
  rw [group,lowPair,H.combine ht,start,← neg_sub L.r t,← neg_sub L.s t]
  field_simp
  ring

theorem original {t : ℝ} (ht : t < L.k) (hr : L.r ≠ t) (hs : L.s ≠ t) :
    L.Q.eval t = L.bottom t * PolePair.W L.u L.v t * (L.start + (t - L.r) * H.help t) := by
  rw [← L.raw_identity ht hr hs,H.read t ht hr hs,← H.extracted ht hr hs]
  ac_rfl

theorem sign {t : ℝ} (h₀ : 0 ≤ t) (ht : t < L.r) :
    0 ≤ L.start + (t - L.r) * H.help t := by
  have h₁ := ht.trans (L.ru.trans (L.uv.trans L.vk))
  have h₂ : 0 ≤ L.Q.eval t := (L.ok.sheet false true).nonneg _ h₀
  rw [H.original h₁ ht.ne' (ht.trans L.rs).ne'] at h₂
  exact nonneg_of_mul_nonneg_right h₂ (mul_pos (L.bottom_pos h₁)
    (wp (ht.trans L.ru).ne (ht.trans L.rv).ne))

end Resolution

end Frame

end
end SPR.N9.SplitGain

