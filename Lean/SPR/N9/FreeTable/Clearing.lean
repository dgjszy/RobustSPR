import SPR.N9.FreeTable.Quotes

/-!
# Real comparison without any denominators from the price table
-/

noncomputable section
namespace SPR.N9.FreeTable
open SPR.N8 Gram Lean.Grind.CommRing SPR.N6.Tail.ExprValue
open Panels (vec)

open FreeRate

def Bound (q : Zone) (C b m a z n E x y μ κ : ℝ) :=
  Sound (test C b m a z n E y (x + μ * (1 - b * a)) (q.r x b a)
    μ κ (q.ratio a) (q.adjust x b a))

variable {C b m a z n E x y μ κ O G B J k X Y : ℝ}

theorem reduce_middle (q : Zone) (hn : 0 < n) (he : 0 < E) (hb : 0 < B)
    (ho : 0 < O) (hg : 0 < G) (hj : 0 < J) (hx : X = B * O * x)
    (hy : Y = G * O * y) (hk : k = J * κ) (hu : μ = z * z / (n * E) + (1 - b) * y)
    (h : Sound (middle q C b m a z n E X Y B O G J k)) :
    Bound q C b m a z n E x y μ κ := by
  have hu' : z * z * G * O + (1 - b) * Y * n * E = μ * O * (G * n * E) := by
    rw [hy,hu]
    field_simp
  rw [middle_eq q hx hy hk hu'] at h
  exact unpack hn he hb ho hg hj h

def part (q : Zone) (c : Rates ℝ) (C b m a z n o : ℝ) :=
  let u := z * (c.v + c.r * C) * o
  let O := (C + 1) * c.v + u
  let F := base n m c.T * (1 + c.T)
  let B := bottom n m c.T 1
  let G := bottom n m c.T n
  let J := n * c.k + c.j
  let X := q.first F O c.v b u B
  let Y := C * (base n m c.T * (n + c.T)) * c.v
  middle q C b m a z n (z + m) X Y (q.divisor B) O G J c.k

theorem formula_eq (q : Zone) (c : Rates ℝ) (o : ℝ) (hz : z = C * b) (he : n = z + 1) :
    formula q c C b m o a = part q c C b m a z n o := by
  subst n
  subst z
  unfold part bottom base den formula
  dsimp only
  rw [show C * b + 1 - 1 = C * b by ring]
  rfl

theorem real_bound (q : Zone) (c : Rates ℝ) {o Ω ζ : ℝ}
    (hz : z = C * b) (hn : n = z + 1) (hp : 1 < n) (hm : 0 < m) (ht : 0 ≤ c.T)
    (hv : 0 < c.v) (hj : 0 < n * c.k + c.j) (ho : 0 < Ω)
    (hO : (C + 1) * c.v + z * (c.v + c.r * C) * o = c.v * Ω)
    (hζ : ζ = (Ω - (C + 1)) / Ω)
    (hx : x = q.load (bid 1 n m c.T 1) Ω b ζ)
    (hy : y = C * bid 1 n m c.T n / (n * Ω))
    (hk : c.k = (n * c.k + c.j) * κ)
    (hu : μ = z * z / (n * (z + m)) + (1 - b) * y)
    (h : Sound (formula q c C b m o a)) :
    Bound q C b m a z n (z + m) x y μ κ := by
  rw [formula_eq q c o hz hn] at h
  have hn' := one_pos.trans hp
  have he : 0 < z + m := by linarith
  have hB := bottom_pos hp hm ht one_pos
  have hG := bottom_pos hp hm ht hn'
  have h₁ : base n m c.T * (1 + c.T) = bottom n m c.T 1 * bid 1 n m c.T 1 := by
    rw [quote hp hm ht one_pos,one_mul]
  have h₂ : z * (c.v + c.r * C) * o = ((C + 1) * c.v + z * (c.v + c.r * C) * o) * ζ := by
    rw [hO,hζ]
    field_simp
    linarith only [hO]
  unfold part at h
  dsimp only at h
  refine reduce_middle q hn' he ?_ ?_ hG hj ?_ ?_ hk hu h
  · unfold Zone.divisor
    split <;> positivity
  · rw [hO]
    exact mul_pos hv ho
  · rw [hx]
    exact q.first_eq ho h₁ hO h₂
  · rw [hy,hO]
    field_simp
    linear_combination -C * quote hp hm ht hn'


end SPR.N9.FreeTable
end
