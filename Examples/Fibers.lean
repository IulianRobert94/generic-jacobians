/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted as a research, proof and verification tool.
-/
import Mathlib

/-!
Finite certificates for the plane sections in the explicit examples in the paper.
The coefficient of X in the third linear form is a - b.
All residue representatives in this file are nonnegative integers.
-/

namespace PlaneResidues

def lin (q a b t x y : ℕ) : ℕ := (a*x + t*y + (q-1)*b*x) % q

def root (n q a b t x : ℕ) : Prop := x^n % q = (1 + lin q a b t x 1 ^ n) % q

instance : Decidable (root n q a b t x) := inferInstanceAs (Decidable (_ = (_ : ℕ)))

def unitPowers (n l z x : ℕ) : ℕ :=
  (List.range n).foldl (fun w u =>
    if (Nat.gcd n u == 1) then
      let e := ((List.range n).find? fun j => u*j % n == 1).getD 0
      w * (x+l-z^u%l)^e % l
    else w) 1

def good (n l a b t z j x : ℕ) : Prop :=
  x ≠ 0 ∧ lin l a b t x 1 ≠ 0 ∧
  x^(n-1) % l ≠ (lin l a b 0 1 0 * lin l a b t x 1 ^ (n-1)) % l ∧
  unitPowers n l z x ^ ((l-1)/n) % l = z^j % l

instance : Decidable (good n l a b t z j x) := by unfold good; infer_instance

def residual (n l a b t z j hit : ℕ) : Prop :=
  Nat.Prime l ∧ 2 < n ∧ (l-1) % n = 0 ∧ Nat.gcd j n = 1 ∧
  z^n % l = 1 ∧ (∀ i : Fin n, i.val ≠ 0 → z^i.val % l ≠ 1) ∧
  (∀ u : Fin n, Nat.gcd n u.val = 1 →
    let e := ((List.range n).find? fun j => u.val*j % n == 1).getD 0
    u.val*e % n = 1) ∧
  lin l a b t 1 0 ^ n % l ≠ 1 ∧ hit < l ∧ root n l a b t hit ∧
  (∀ x : Fin l, root n l a b t x.val → good n l a b t z j x.val)

instance : Decidable (residual n l a b t z j hit) := by unfold residual; infer_instance

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem cubic : residual 3 19 3 0 2 7 2 14 := by decide
theorem quartic : residual 4 97 3 0 4 22 3 4 := by decide
theorem quintic : residual 5 151 2 0 1 8 1 99 := by decide
theorem sextic : residual 6 73 0 2 5 9 5 38 := by decide
theorem septic : residual 7 197 0 1 2 36 6 192 := by decide



def counts (n q a b t : ℕ) (roots : List ℕ) : Prop :=
  Nat.Prime q ∧ (lin q a b t 1 0)^n % q ≠ 1 ∧ roots.Nodup ∧
  roots.all (fun r => decide (r < q)) = true ∧
  ∀ x : Fin q, (root n q a b t x.val ↔ x.val ∈ roots) ∧
    (root n q a b t x.val →
      x.val^(n-1) % q ≠ (lin q a b 0 1 0 * lin q a b t x.val 1 ^ (n-1)) % q)

instance : Decidable (counts n q a b t roots) := by unfold counts; infer_instance

/-! Residue polynomials for the examples in the accompanying paper.
Coefficients throughout are in ascending order.  A vector r of length m
encodes the relation X^m = r(X) in the quotient ring over F_q. -/

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem fiber3 : counts 3 19 3 0 2 [14] := by decide
theorem fiber4 : counts 4 97 3 0 4 [4] := by decide
theorem fiber5 : counts 5 151 2 0 1 [99,113] := by decide
theorem fiber6 : counts 6 73 0 2 5 [38] := by decide
theorem fiber7 : counts 7 197 0 1 2 [192] := by decide

abbrev Coeffs := List ℕ

def constant (r : Coeffs) (c : ℕ) : Coeffs :=
  c :: List.replicate (r.length - 1) 0

def timesX (q : ℕ) (r v : Coeffs) : Coeffs :=
  let a := (v.getLast?).getD 0
  List.zipWith (fun c d => (c + d*a) % q) (0 :: v) r

def addMultiple (q a : ℕ) (v w : Coeffs) : Coeffs :=
  List.zipWith (fun c d => (c + d*a) % q) v w

def product (q : ℕ) (r u v : Coeffs) : Coeffs :=
  u.foldr (fun a w => addMultiple q a (timesX q r w) v) (constant r 0)

def powerX (q : ℕ) (r : Coeffs) : ℕ → ℕ → Coeffs
  | 0, _ => constant r 1
  | len+1, e =>
    let v := powerX q r len (e/2)
    let w := product q r v v
    if e%2 == 0 then w else timesX q r w

def inverseCheck (q d : ℕ) (r u : Coeffs) : Prop :=
  q^d < 2^24 ∧ u.length = r.length ∧
  let v := powerX q r 24 (q^d)
  let x := timesX q r (constant r 1)
  product q r u (addMultiple q (q-1) v x) = constant r 1

instance : Decidable (inverseCheck q d r u) := by unfold inverseCheck; infer_instance

abbrev rel6 : Coeffs := [63,60,22,34,12]
abbrev rel7 : Coeffs := [72,59,16,59,95,12]

/-- F(X) = (1-s^n) (X-h) (X^(n-1) - r(X)).
The integer s is supplied by its residue representative. -/
def relationCheck (n q s t h : ℕ) (r : Coeffs) : Prop :=
  r.length = n - 1 ∧
  ∀ i : Fin (n+1),
    let k := i.val
    let a := (if k == n then 1 else 0) + q - (if k == 0 then 1 else 0)
    let b := (Nat.choose n k * s^k * t^(n-k)) % q
    let c := fun j : ℕ => if j == n-1 then 1 else q - (r[j]?).getD 0
    let v := if k == 0 then 0 else c (k-1)
    (a+q-b) % q = ((q+1-s^n%q) * (v+q-(h*c k)%q)) % q

instance : Decidable (relationCheck n q s t h r) := by unfold relationCheck; infer_instance

theorem rel6_ok : relationCheck 6 73 71 5 38 rel6 := by decide
theorem rel7_ok : relationCheck 7 197 196 2 192 rel7 := by decide

theorem inv6 : inverseCheck 73 2 rel6 [46,4,19,65,52] := by decide
theorem inv7 : inverseCheck 197 2 rel7 [102,152,61,22,102,83] ∧
  inverseCheck 197 3 rel7 [86,109,140,149,160,195] := by decide

end PlaneResidues
