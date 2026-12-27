import SPR.N9.FreeTable.Radical

/-!
# Factor the rational data out of the degree-three comparison
-/

noncomputable section
namespace SPR.N9.FreeTable
open SPR.N8 Gram Lean.Grind.CommRing SPR.N6.Tail.ExprValue
open Panels (vec)

def finish (C b m a z n E Y A H D k R Q O G J : ℝ) :=
  let L := 1 - b * a
  let M := G * n * E
  let T := J * H - z * k * A * M
  let K := (1 - b) * H + b * A * M
  let Z := b * J + z * k * (1 - b)
  let I := C * k + a * (J - z * k)
  triple (n * (C + m * a) * D * (T * R - Z * Q * M)-
    R * (C * O * L * H * T + n * n * E * E * Y * A * ((L * J + (1 - b) * I) * H + b * a * J * A * M)))
    (n * (C + m * a) * D * I * K * R) (n * n * J * E * E * Y * K * Q)

def middle (q : Zone) (C b m a z n E X Y B O G J k : ℝ) :=
  let μ := z * z * G * O + (1 - b) * Y * n * E
  let M := G * n * E
  let L := 1 - b * a
  let R := if q.full then 1 else 1 - a
  let A := if q = .small then X * (1 - a) else X - b * a * B * O
  let H := X * M + μ * B * L
  let D := if q = .small then H * O - μ * A else X * M * O + μ * (B * O - X)
  let Q := if q.full then X * a else A * a
  finish C b m a z n E Y A H D k R Q O G J

def Zone.r (q : Zone) (x b a : ℝ) := if q = .small then x * (1 - a) else x - b * a
def Zone.ratio (q : Zone) (a : ℝ) := if q.full then 1 else 1 - a
def Zone.adjust (q : Zone) (x b a : ℝ) :=
  if q.full then x * a else q.r x b a * a

theorem middle_eq (q : Zone) {C b m a z n E X Y B O G J k x y μ κ : ℝ}
    (hx : X = B * O * x) (hy : Y = G * O * y) (hk : k = J * κ)
    (hu : z * z * G * O + (1 - b) * Y * n * E = μ * O * (G * n * E)) :
    middle q C b m a z n E X Y B O G J k =
      packed C b m a z n E y (x + μ * (1 - b * a)) (q.r x b a) μ (J * κ)
        (q.ratio a) (q.adjust x b a) B O G J := by
  let H := x + μ * (1 - b * a)
  let M := G * n * E
  have ha : (if q = .small then X * (1 - a) else X - b * a * B * O) =
      B * O * q.r x b a := by
    rw [hx,Zone.r]
    split <;> ring
  have hh : X * (G * n * E) + μ * O * (G * n * E) * B * (1 - b * a) = B * O * M * H := by
    rw [hx]
    unfold M H
    ring
  have hd :
      (if q = .small then B * O * M * H * O - μ * O * M * (B * O * q.r x b a)
       else X * M * O + μ * O * M * (B * O - X)) =
      O * (B * O * M * H) - μ * O * M * (B * O * q.r x b a) := by
    rw [hx,Zone.r]
    unfold H
    split <;> ring
  have hv : (if q.full then X * a else B * O * q.r x b a * a) = B * O * q.adjust x b a := by
    rw [hx,Zone.adjust]
    split <;> ring
  unfold middle
  dsimp only
  rw [hu,ha,hh,hd,hv,hy,hk]
  rfl


end SPR.N9.FreeTable
end
