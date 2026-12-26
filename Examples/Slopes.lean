/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted as a research, proof and verification tool.
-/
import Mathlib

/-!
Critical values of the pencil. The columns X and Y list a full set
of distinct reduced roots for the two polynomials. Here a-b = s.
-/
namespace Examples

def rootsList (d p z : ℕ) (xs : List ℕ) : Prop :=
  xs.length = d ∧ xs.Nodup ∧ (xs.all fun x => x < p && x^d % p == z % p) = true

instance : Decidable (rootsList d p z xs) := by unfold rootsList; infer_instance

def criticalList (d p a b t : ℕ) (xs ys : List ℕ) : List ℕ :=
  xs.flatMap fun x => ys.map fun y =>
    ((1+(p-1)*a*x+b*x+(p-1)*t*y)%p)^d % p

def separated (n p a b t : ℕ) (xs ys : List ℕ) : Prop :=
  let d := n - 1
  let values := criticalList d p a b t xs ys
  Nat.Prime p ∧ n < p ∧
  rootsList d p (a+(p-1)*b) xs ∧ rootsList d p ((p-1)*t) ys ∧
  values.length = d*d ∧ (0::values).Nodup

instance : Decidable (separated n p a b t xs ys) := by unfold separated; dsimp; infer_instance

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem sep3 : separated 3 59 3 0 2 [11,48] [23,36] := by decide
theorem sep4 : separated 4 439 3 0 4 [87,390,401] [75,94,270] := by decide
theorem sep5 : separated 5 257 2 0 1 [35,46,211,222] [4,64,193,253] := by decide
theorem sep6 : separated 6 3061 0 2 5 [142,318,1180,1528,2954]
    [1461,1494,1923,2111,2194] := by
  refine ⟨by norm_num, ?_⟩
  decide
theorem sep7 : separated 7 1657 0 1 2 [129,745,783,874,912,1528]
    [244,510,754,903,1147,1413] := by decide

end Examples
