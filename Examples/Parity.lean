/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted as a research, proof and verification tool.
-/
import Examples.Splitting

/-!
The characteristic element formula of Poonen and Stoll is a premise.
The conclusions concern the full group or its indicated torsion.
-/

namespace Examples

variable {G : Type*} [AddCommGroup G] {n : ℕ}

def genus (n : ℕ) := (n-1)*(n-2)/2

def Characteristic (P : G →+ G →+ Values) (a : G) (n : ℕ) :=
  ∀ x : G, P x x = P x ((genus n - 1) • a)

theorem genus_odd {m : ℕ} (hm : 1 ≤ m) :
    genus (2*m+1) - 1 = (2*m+1)*(m-1) := by
  unfold genus
  rw [show 2*m+1-1=2*m by omega, show 2*m+1-2=2*m-1 by omega,
    mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  have he : m*(2*m-1) = m*(2*m)-m := by rw [Nat.mul_sub, mul_one]
  rw [he,Nat.mul_sub, mul_one]
  nlinarith [Nat.sub_add_cancel (show m ≤ m*(2*m) by nlinarith),
    Nat.sub_add_cancel (show 2*m+1 ≤ (2*m+1)*m by nlinarith),
    Nat.sub_add_cancel (show 1 ≤ m*(2*m)-m by exact Nat.le_sub_of_add_le (by nlinarith))]

theorem genus_even {m : ℕ} (hm : 2 ≤ m) :
    genus (2*m) - 1 = (2*m)*(m-2)+m := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  unfold genus
  rw [show 2*(2+k)-1=2*k+3 by omega, show 2*(2+k)-2=2*(k+1) by omega,
    show 2+k-2=k by omega, mul_left_comm, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  apply Nat.sub_eq_of_eq_add
  ring

theorem alternate_odd {m : ℕ} (hm : 1 ≤ m) (P : G →+ G →+ Values)
    (a : G) (ha : (2*m+1) • a = 0) (char : Characteristic P a (2*m+1)) :
    ∀ x, P x x = 0 := by
  intro x
  rw [char x,genus_odd hm,mul_comm (2*m+1),mul_smul,ha,smul_zero,map_zero]

theorem even_diagonal {m : ℕ} (hm : 2 ≤ m) (P : G →+ G →+ Values)
    (a : G) (ha : (2*m) • a = 0) (char : Characteristic P a (2*m)) (x : G) :
    P x x = m • P x a := by
  rw [char x, genus_even hm, add_smul,mul_comm (2*m),mul_smul,ha,smul_zero,
    zero_add,map_nsmul]

theorem alternate_half {m : ℕ} (hm : 2 ≤ m) (P : G →+ G →+ Values)
    (a : G) (ha : (2*m) • a = 0) (char : Characteristic P a (2*m)) :
    ∀ x, m • x = 0 → P x x = 0 := by
  intro x hx
  rw [even_diagonal hm P a ha char]
  change m • P.flip a x = 0
  rw [← map_nsmul,hx,map_zero]

theorem even_self {m : ℕ} (hm : 2 ≤ m) (P : G →+ G →+ Values)
    (a b : G) (ha : (2*m) • a = 0) (char : Characteristic P a (2*m))
    (o : addOrderOf (P b a) = 2*m) :
    P b b ≠ 0 ∧ P b b = (↑(1/2:ℚ) : Values) := by
  have nz : P b b ≠ 0 := by
    rw [even_diagonal hm P a ha char,Ne,← addOrderOf_dvd_iff_nsmul_eq_zero,o]
    exact fun h => by have := Nat.le_of_dvd (by omega : 0 < m) h; omega
  have killed : 2 • P b b = 0 := by
    rw [even_diagonal hm P a ha char,← mul_smul,← addOrderOf_dvd_iff_nsmul_eq_zero,o]
  let _ : Fact ((0:ℚ)<1) := ⟨by norm_num⟩
  obtain ⟨k,le,h⟩ := (AddCircle.nsmul_eq_zero_iff (by decide : (0:ℕ)<2)).mp killed
  refine ⟨nz,?_⟩
  interval_cases k
  · exact False.elim (nz (by simpa using h.symm))
  · simpa using h.symm

end Examples
