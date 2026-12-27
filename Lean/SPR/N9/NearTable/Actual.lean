import SPR.N9.NearTable.Cover
import SPR.N9.FreeTable.Quotes

/-!
# Translate the polynomials to the two physical bid denominators
-/

noncomputable section
namespace SPR.N9.NearTable

open FreeTable FreeRate

def clean (i : Test) (C u m w z n δ F B H G : ℝ) :=
  let E := z + m
  let D := C - z
  match i with
  | .cap => C * F - u * δ * B
  | .excess => m * (1 + m) - D * den 1 n m m
  | .low => slopeForm C m z n E D F B H G δ 1
  | .top => slopeForm C m z n E D F B H G (n * δ) 1
  | .cut => slopeForm C m z n E D F B H G (F + u * δ * B) F
  | _ => pairForm i C u m w z n E δ F B H G

def F (n m : ℝ) := base n m m * (1 + m)
def B (n m : ℝ) := bottom n m m 1
def H (n m : ℝ) := base n m m * (n + m)
def G₀ (n m : ℝ) := bottom n m m n

theorem actual (i : Test) {C u m w z n δ : ℝ}
    (hz : z = C * u) (hn : n = z + 1) (hd : δ = C + 1) :
    form i C u m w = clean i C u m w z n δ (F n m) (B n m) (H n m) (G₀ n m) := by
  have hm : (n + m) * (n + m) + m = den 1 n m m := by unfold den; ring
  have hF : (1 + m) * base n m m = F n m := mul_comm _ _
  have hB : (1 + m) * ((1 + m) * den 1 n m m - m * (1 + m)) + m * n * (z + m) = B n m := by
    unfold B bottom
    rw [show n - 1 = z by linarith]
    ring
  have hH : (n + m) * base n m m = H n m := mul_comm _ _
  have hG : (n + m) * ((n + m) * den 1 n m m - m * (1 + m)) + m * n * (z + m) = G₀ n m := by
    unfold G₀ bottom
    rw [show n - 1 = z by linarith]
    ring
  unfold form
  simp only [Cross.Cone.N,Nat.cast_one]
  rw [← hz,← hn,← hd,hm,← base,hF,hB,hH,hG]
  rfl

theorem at_one {n m : ℝ} (hn : 1 < n) (hm : 0 < m) :
    F n m = B n m * bid 1 n m m 1 := by rw [B,quote hn hm hm.le one_pos,one_mul]; rfl

theorem at_high {n m : ℝ} (hn : 1 < n) (hm : 0 < m) :
    n * H n m = G₀ n m * bid 1 n m m n :=
  (quote hn hm hm.le (one_pos.trans hn)).symm

end SPR.N9.NearTable
end
