import SPR.N9.Split.Coupled
import SPR.N9.Split.Pair

/-!
# Interlacing alone supplies the two comparisons between scales
-/

namespace SPR.N9.Split

noncomputable section

/-- Only the roots displayed here enter the interval estimate. -/
structure Tracks where
  E : Pair
  H : Pair
  zero : E.α = 0
  low : H.ρ < E.π
  rise : E.i < H.π
  high : H.i < E.k
  last : E.γ < H.k

namespace Tracks

variable (T : Tracks)

theorem sx : T.H.scale.flip.x = T.H.i/T.H.k := rfl

theorem sy : T.H.scale.flip.y = T.H.π/T.H.k := by
  change T.H.i/T.H.k * (T.H.π/T.H.i) = _
  field_simp [T.H.ip.ne']

theorem sz : T.H.scale.flip.z = T.H.ρ/T.H.k := by
  change T.H.i/T.H.k * (T.H.ρ/T.H.i) = _
  field_simp [T.H.ip.ne']

def win : Window where
  S := T.H.scale.flip
  pos := T.H.valid.reflect
  x := T.E.i / T.H.k
  zx := by rw [T.sz]; exact div_lt_div_of_pos_right (T.low.trans T.E.si) T.H.kp
  xy := by rw [T.sy]; exact div_lt_div_of_pos_right T.rise T.H.kp

def joint : Coupled where
  W := T.win
  T := T.E.scale
  valid := T.E.valid
  zero := by change T.E.α / T.E.i = 0; rw [T.zero,zero_div]
  first := by
    change T.E.i / T.H.k < T.E.scale.y
    rw [T.E.sy]
    exact div_lt_div_of_pos_left T.E.ip T.E.gp T.last
  second := by
    change T.H.i / T.H.k < T.E.k / T.E.γ
    exact (div_lt_div_of_pos_right T.high T.H.kp).trans
      (div_lt_div_of_pos_left T.E.kp T.E.gp T.last)

theorem lower : T.joint.x * T.joint.P = T.E.π / T.H.k := by
  change T.E.i/T.H.k * (T.E.π/T.E.i) = _
  field_simp [T.E.ip.ne']

theorem qcap : T.win.q (T.E.π / T.H.k) < 2 - 3 * T.win.c / 2 := by
  rw [← T.lower]
  exact T.joint.qcap

/-- The shared lower bound for the entire open interval, in original units. -/
def threshold := bound T.win.c T.win.e (T.win.q (T.E.π / T.H.k))

def amount (t : ℝ) := (T.H.π-t)/(T.E.i-t) *
  (T.H.scale.flip.price (t/T.H.k) + T.H.scale.flip.bonus (t/T.H.k))

theorem physical {t : ℝ} (ht : t < T.E.i) :
    T.win.actual (t/T.H.k) = T.amount t := by
  rw [Window.actual,amount]
  have he : T.win.S.y = T.H.π/T.H.k := T.sy
  rw [he]
  congr 1
  change (T.H.π/T.H.k - t/T.H.k) / (T.E.i/T.H.k - t/T.H.k) = _
  rw [← sub_div,← sub_div]
  field_simp [T.H.kp.ne',(sub_pos.mpr ht).ne']

theorem uniform {t : ℝ} (hl : T.E.π < t) (ht : t < T.E.i) :
    17/12 < T.threshold ∧ T.threshold < T.amount t := by
  have h₀ : T.win.S.z ≤ T.E.π / T.H.k := by
    change T.H.scale.flip.z ≤ _
    rw [T.sz]
    exact (div_lt_div_of_pos_right T.low T.H.kp).le
  have h := T.win.all_later h₀ (div_lt_div_of_pos_right T.E.si T.H.kp) T.qcap.le
    (div_lt_div_of_pos_right hl T.H.kp) (div_lt_div_of_pos_right ht T.H.kp)
  rw [T.physical ht] at h
  exact h

end Tracks
end
end SPR.N9.Split

