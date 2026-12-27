import SPR.N8.Horizontal.Leaf
import SPR.N8.Horizontal.Small
import SPR.N8.Horizontal.Moving
import SPR.N8.Horizontal.Interior
import SPR.N8.Horizontal.Corners

/-!
# Reading the endpoints of a valid cell
-/

namespace SPR.N8.Horizontal

open Polynomial

noncomputable section

open Certificate.Grid

namespace Test


def coordinates (F : Scale) : ℕ → ℝ
  | 0 => F.a
  | 1 => F.η
  | 2 => F.k
  | 3 => F.w
  | _ => F.τ

/-- An exact, finite reading. -/
def Exact (q : Fr) (x : ℝ) := Lo q x ∧ Hi q x

def val (q : Fr) := (q.n:ℝ)/q.d

theorem exact_val (q : Fr) (hd : 0 < q.d) : Exact q (val q) := by
  have hp : (0:ℝ) < q.d := by exact_mod_cast hd
  have h : val q*q.d = q.n := div_mul_cancel₀ _ hp.ne'
  exact ⟨⟨by unfold val; positivity,h.ge⟩,⟨by unfold val; positivity,h.le⟩⟩

theorem below {q : Fr} {x : ℝ} (h : Lo q x) (hd : 0 < q.d) : val q ≤ x :=
  (div_le_iff₀ (by exact_mod_cast hd : (0 : ℝ) < q.d)).mpr h.le

theorem above {q : Fr} {x : ℝ} (h : Hi q x) (hd : 0 < q.d) : x ≤ val q :=
  (le_div_iff₀ (by exact_mod_cast hd : (0 : ℝ) < q.d)).mpr h.le

theorem l1 : Lo 1 1 := by
  simpa using Lo.nat 1
theorem h1 : Hi 1 1 := by
  simpa using Hi.nat 1
theorem l2 : Lo 2 2 := by
  simpa using Lo.nat 2
theorem h2 : Hi 2 2 := by
  simpa using Hi.nat 2
theorem l3 : Lo 3 3 := by
  simpa using Lo.nat 3
theorem h3 : Hi 3 3 := by
  simpa using Hi.nat 3
theorem l4 : Lo 4 4 := by
  simpa using Lo.nat 4
theorem h4 : Hi 4 4 := by
  simpa using Hi.nat 4
theorem l9 : Lo 9 9 := by
  simpa using Lo.nat 9
theorem h9 : Hi 9 9 := by
  simpa using Hi.nat 9

theorem hi_lt {a b : Fr} {x y : ℝ} (h : Hi a x) (l : Lo b y)
    (hd : 0 < b.d * a.d) (hv : a.n * b.d < b.n * a.d) : x < y := by
  have ht : (a.n:ℝ)*b.d < b.n*(a.d:ℝ) := by exact_mod_cast hv
  have hh : (0:ℝ) < b.d*(a.d:ℝ) := by exact_mod_cast hd
  apply lt_of_mul_lt_mul_right _ hh.le
  linarith only [ht,mul_le_mul_of_nonneg_right h.le (Nat.cast_nonneg (α := ℝ) b.d),
    mul_le_mul_of_nonneg_right l.le (Nat.cast_nonneg (α := ℝ) a.d)]

structure Inside (F : Scale) (b : Cell) : Prop where
  mem : In (coordinates F) b
  pos : ∀ i, i < 5 → 0 < (b i).d

namespace Inside

variable {F : Scale} {b : Cell} (h : Inside F b)

include h
theorem al : Lo (b 0).lo F.a := (h.mem 0).1
theorem ah : Hi (b 0).hi F.a := (h.mem 0).2
theorem el : Lo (b 1).lo F.η := (h.mem 1).1
theorem eh : Hi (b 1).hi F.η := (h.mem 1).2
theorem kl : Lo (b 2).lo F.k := (h.mem 2).1
theorem kh : Hi (b 2).hi F.k := (h.mem 2).2
theorem wl : Lo (b 3).lo F.w := (h.mem 3).1
theorem wh : Hi (b 3).hi F.w := (h.mem 3).2
theorem tl : Lo (b 4).lo F.τ := (h.mem 4).1
theorem th : Hi (b 4).hi F.τ := (h.mem 4).2

end Inside

end Test

end
end SPR.N8.Horizontal
