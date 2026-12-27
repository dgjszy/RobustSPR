import SPR.N8.Tail56.Rows
import SPR.N8.Tail56.Test

/-!
# Value and derivative on each of the five physical powers
-/

namespace SPR.N8.Tail56

open Polynomial

noncomputable section

namespace Price

def exponent (i : Fin 5) := 4-i.val

def reading (b : Bool) (h l t c d : ℝ) (i : Fin 5) :=
  t ^ exponent i / (t * t ^ Tail56.pow b)*
    (((exponent i : ℝ)-↑(Tail56.pow b)) * c * (t - h) * (l - t)-
      d * (t - h) * (l - t) + c * t * (l + h - 2 * t))

def factor (b : Bool) (m p h l : ℝ) :=
  (m / p) ^ 2 / (1 - m / p) * (m * m ^ Tail56.pow b) / (h * l)

def left (b : Bool) (z k : ℝ) :=
  if b then 1 + k * (1 - z) else 1 + k * (1 - z) / z

def right (b : Bool) (z k : ℝ) :=
  if b then 2 * left b z k - k / z else (2 - k) + k * (1 - z) / z

/-- The monomial readings are the exact difference after scaling. -/
def identity (b : Bool) (m p h l k : ℝ) (i : Fin 5) :=
  factor b m p h l *
    (reading b h l m (left b (m / p) k) (right b (m / p) k) i-
     reading b h l p 1 (2 - k) i) =
   m ^ exponent i * (A b (m / p) (m / l) k i + (m / h - 1) * B b (m / p) (m / l) k i)

end Price

end
end SPR.N8.Tail56
