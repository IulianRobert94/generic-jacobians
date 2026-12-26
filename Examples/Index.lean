/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted as a research, proof and verification tool.
-/
import Mathlib

/-!
Prime-to-infinity character and degree arguments. Geometric data,
norm compatibility and global reciprocity enter as explicit premises.
-/
namespace Examples

variable {G : Type*} [AddCommGroup G] {n : ℕ}

/-- The last orbit after removing r rational sheets. The final field
    is an extension of degree k of the field of the orbit of length b. -/
theorem orbit_value {c v : G} {r b k d : ℕ} (ht : n • c = 0)
    (degree : r+b = n) (norm : r • c + v = 0) (res : d = k*b) :
    k • v = d • c := by
  have eq : r • c + b • c = 0 := by rw [← add_smul,degree,ht]
  rw [res,mul_smul,add_left_cancel (norm.trans eq.symm)]

/-- For every point degree, give the list of local degrees above
    the one prime with a possibly nonzero evaluation. The entries
    of section are the closed point degrees of a rational divisor
    of degree n, with multiplicity. -/
theorem index_criterion (D : Set ℕ) (ν : G) (order : addOrderOf ν = n)
    (local_data : ∀ d ∈ D, ∃ t : ℕ, ∃ a : Fin t → ℕ,
      ∃ v : Fin t → G, (∑ i, a i) = d ∧ (∀ i, v i = a i • ν) ∧ (∑ i, v i) = 0)
    {r : ℕ} (sectionDegrees : Fin r → ℕ) (inD : ∀ j, sectionDegrees j ∈ D)
    (degree : (∑ j, sectionDegrees j) = n) (k : ℕ) :
    (∀ d ∈ D, k ∣ d) ↔ k ∣ n := by
  constructor
  · intro h
    rw [← degree]
    exact Finset.dvd_sum fun j _ => h _ (inD j)
  · intro hk d hd
    apply hk.trans
    obtain ⟨t,a,v,tot,vals,recip⟩ := local_data d hd
    rw [← order, addOrderOf_dvd_iff_nsmul_eq_zero, ← tot, Finset.sum_smul]
    exact (Finset.sum_congr rfl fun i _ => (vals i).symm).trans recip

end Examples
