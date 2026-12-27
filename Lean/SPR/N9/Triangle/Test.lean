import SPR.N9.Triangle.Row

/-!
# The two triangles and the endpoints of the affine constraint

The common price polynomial below is homogeneous in W, R, P where the
difference P - R is used as unit. The other variable is the odds of
the fraction of the root gap. Two Booleans choose the endpoint for the
weak root and the smaller of two candidate prices.
-/

namespace SPR.N9.Triangle
open Layer

variable {α : Type} [Layer α]

def poly (W R P t N A Y C M : α) : α :=
  let D := W - R
  let V := lit 1 + t
  let U := W * V
  let H := lit 17 * U
  let J := D * W * W - Y * (W - P)
  let L := A * t * W * W * D * V + (A * N * W + H * Y * V) * (U - C) +
      M * C * W * D * V - H * U * W * D * V
  L * J * lit 17 * W + M * C * R * D * (A * D * W * W + H * Y * (W - P))

def form (wide top cap : Bool) (x z t : α) : α :=
  let V := lit 1 + t
  let R := if wide then z else x + z
  let P := lit 1 + R
  let W := (if wide then x else x + x) + lit 1 + lit 3 * z
  let C := R * V + if top then V else t
  let N := (if wide then W - R - R else P) * V - t
  let A := (lit 12 * (W + lit 1) +
    if wide then lit 6 * (W - P) else lit 12 * (W - R - P)) * V - lit 12 * t
  let Y := if wide then (W - P - R) * (W - R) else P * (W - P)
  let M := if cap then lit 17 * (W * V) else A
  poly W R P t N A Y C M

theorem eval_form (f : Value α) (w b k : Bool) (x z t : α) :
    f.ev (form w b k x z t) = form w b k (f.ev x) (f.ev z) (f.ev t) := by
  simp only [form,poly,apply_ite f.ev,f.add_eq,f.mul_eq,f.sub_eq,f.lit_eq]
  rfl

abbrev Triple := Row (Row (Row ℤ))

def X : Triple := Row.const (Row.const Row.indet)
def Z : Triple := Row.const Row.indet
def T : Triple := Row.indet

def check (w b k : Bool) := good (form w b k X Z T)

theorem sound (w b k : Bool) {x z t : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) (ht : 0 ≤ t)
    (hc : check w b k = true) : 0 ≤ form w b k x z t := by
  let f := Row.insert (Row.insert (Row.insert integer x hx) z hz) t ht
  have h := f.positive (form w b k X Z T) hc
  rw [eval_form] at h
  simpa only [f,X,Z,T,Row.const_insert,Row.indet_insert] using h

set_option maxHeartbeats 2000000 in
-- Check all eight integer polynomial convolutions inside the kernel.
theorem checked (w b k : Bool) : check w b k = true := by
  cases w <;> cases b <;> cases k <;> decide +kernel

/-- The affine price bound, after clearing all positive denominators. -/
theorem nonneg (w b k : Bool) {x z t : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) (ht : 0 ≤ t) :
    0 ≤ form w b k x z t :=
  sound w b k hx hz ht (checked w b k)

end SPR.N9.Triangle
