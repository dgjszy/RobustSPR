import SPR.N9.FreeTable.Middle
import SPR.N9.FreeRate.Tail

/-!
# Use the physical bid without replacing its first-root parameter
-/

noncomputable section
namespace SPR.N9.FreeTable

open FreeRate

def base (n m T : ℝ) := n * den 1 n m T + m * (1 + T)
def bottom (n m T t : ℝ) :=
  ((m + t) * den 1 n m T - m * (1 + T)) * (t + T) + n * m * (n - 1 + m)

variable {n m T t : ℝ}

theorem bottom_pos (hn : 1 < n) (hm : 0 < m) (hT : 0 ≤ T) (ht : 0 < t) :
    0 < bottom n m T t := by
  have hp := one_pos.trans hn
  have hr := sub_pos.mpr hn
  have he : m * (1 + T) < (m + t) * den 1 n m T := by
    have hd : 1 + T < den 1 n m T := by
      unfold den
      linarith only [mul_pos hm (show 0 < 1 + n + T by positivity),
        mul_lt_mul_of_pos_right hn (show 0 < n + T by positivity),hn]
    exact (mul_lt_mul_of_pos_right (lt_add_of_pos_right m ht)
      (show 0 < 1 + T by positivity)).trans (mul_lt_mul_of_pos_left hd (add_pos hm ht))
  unfold bottom
  have h := sub_pos.mpr he
  positivity

theorem quote (hn : 1 < n) (hm : 0 < m) (hT : 0 ≤ T) (ht : 0 < t) :
    bottom n m T t * bid 1 n m T t = t * (base n m T * (t + T)) := by
  have hp := one_pos.trans hn
  have hd := den_pos one_pos hp hm hT
  have he : 0 < 1 + debit 1 n m T t := add_pos one_pos (debit_pos one_pos hn hm hT ht)
  rw [bid,← mul_div_assoc,div_eq_iff he.ne',debit_form one_pos hn hm hT ht]
  unfold bottom space base
  have hh : 0 < t + T := by positivity
  field_simp
  ring

def Zone.load (q : Zone) (f Ω b ζ : ℝ) :=
  if q.full then f * (Ω - 1) / Ω + b * ζ else
    if q = .middle then f * (Ω - 1) / Ω + b * ζ / 2 else f * (Ω - 1) / Ω

def Zone.divisor (q : Zone) (B : ℝ) := if q = .middle then 2 * B else B

def Zone.first (q : Zone) (F O v b u B : ℝ) :=
  let X := F * (O - v)
  if q.full then X + b * u * B else if q = .middle then 2 * X + b * u * B else X

theorem Zone.first_eq (q : Zone) {F O v b u B f Ω ζ : ℝ} (ho : 0 < Ω)
    (hf : F = B * f) (hv : O = v * Ω) (hu : u = O * ζ) :
    q.first F O v b u B = q.divisor B * O * q.load f Ω b ζ := by
  rw [hf,hu,hv]
  cases q <;> simp [first,divisor,load,full] <;> field_simp <;> ring


end SPR.N9.FreeTable
end
