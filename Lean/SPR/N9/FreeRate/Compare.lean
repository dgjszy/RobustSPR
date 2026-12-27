import SPR.N9.FreeRate.Transfer

/-!
# The scaled bid and its change with the separation
-/

noncomputable section
namespace SPR.N9.FreeRate

variable {k n K L T t : ℝ}

/-- Factor of the mixed debit after removing K(n - k + K). -/
def slope (k n T t : ℝ) := k + n + T + k * n / (t + T)

theorem slope_pos (hk : 0 < k) (hn : 0 < n) (hT : 0 ≤ T) (ht : 0 < t) :
    0 < slope k n T t := by unfold slope; positivity

theorem debit_split (hk : 0 < k) (hn : 0 < n) (hK : 0 < K) (hT : 0 ≤ T)
    (ht : 0 < t) :
    debit k n K T t = K * (n - k + K) * slope k n T t / (t * den k n K T) := by
  have hm := den_pos hk hn hK hT
  have hh : 0 < t + T := by positivity
  unfold slope debit
  field_simp

theorem space_width (hk : 0 < k) (hn : 0 < n) (hK : 0 < K)
    (hT : 0 ≤ T) (hL : K < L) :
    space k n K T < space k n L T := by
  rw [space, space,div_lt_div_iff₀ (den_pos hk hn hK hT)
    (den_pos hk hn (hK.trans hL) hT),← sub_pos]
  have hh : 0 < (L - K) * k * (k + T) * n * (n + T) := by have := sub_pos.mpr hL; positivity
  convert hh using 1
  unfold den
  ring

theorem space_root {j : ℝ} (hk : 0 < k) (hn : 0 < n) (hK : 0 < K)
    (hT : 0 ≤ T) (hj : k < j) :
    space k n K T < space j n K T := by
  have hp := hk.trans hj
  rw [space, space,div_lt_div_iff₀ (den_pos hk hn hK hT)
    (den_pos hp hn hK hT),← sub_pos]
  have hh : 0 < (j - k) * K * ((k + j + T) * (n + K) * (n + T) + K * j * k) := by
    have := sub_pos.mpr hj
    positivity
  convert hh using 1
  unfold den
  ring

/-- Reciprocal factor of the bid at n, after removing its numerator. -/
def cost (k n K T : ℝ) :=
  (n - k) / (n - k + K) + (n - k) * K * slope k n T n / (n * den k n K T)

theorem cost_pos (hk : 0 < k) (hn : k < n) (hK : 0 < K) (hT : 0 ≤ T) :
    0 < cost k n K T := by
  have hp := hk.trans hn
  have hd := den_pos hk hp hK hT
  have hs := slope_pos hk hp hT hp
  have h := sub_pos.mpr hn
  unfold cost
  positivity

theorem bid_n (hk : 0 < k) (hn : k < n) (hK : 0 < K) (hT : 0 ≤ T) :
    bid k n K T n * ((n - k + K) / (n - k)) = (n + space k n K T) / cost k n K T := by
  have hp := hk.trans hn
  have ha := sub_pos.mpr hn
  have hd := den_pos hk hp hK hT
  have he : cost k n K T = (1 + debit k n K T n) * ((n - k) / (n - k + K)) := by
    rw [cost,debit_split hk hp hK hT hp]
    field_simp
  have h₀ := debit_pos hk hn hK hT hp
  rw [bid,he]
  field_simp


end SPR.N9.FreeRate
end
