/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted as a research, proof and verification tool.
-/
import Examples.Splitting

/-!
Numerical consequence of the quartic argument. Only the diagonal at a
is used. No assumption of alternation or of finiteness of G is needed.
-/
namespace Examples

variable {G : Type*} [AddCommGroup G]

theorem two_torsion_four (a b : G) (ha : (2:ℕ) • a = 0) (hb : (2:ℕ) • b = 0)
    (na : a ≠ 0) (nb : b ≠ 0) (ne : b ≠ a) :
    4 ≤ {x : G | (2:ℕ) • x = 0}.encard := by
  let T : Set G := {a+b,b,a,0}
  have sub : T ⊆ {x : G | (2:ℕ) • x = 0} := by
    intro x h
    simp only [T,Set.mem_insert_iff,Set.mem_singleton_iff] at h
    rcases h with rfl|rfl|rfl|rfl <;> simp [smul_add,ha,hb]
  have z : a+b ≠ 0 := by
    intro e
    rw [two_smul] at ha
    exact ne (add_left_cancel (e.trans ha.symm))
  have card : T.encard = 4 := by
    unfold T
    rw [Set.encard_insert_of_notMem (by simp [na,nb,z]),
      Set.encard_insert_of_notMem (by simp [ne,nb]),
      Set.encard_insert_of_notMem (by simp [na]),Set.encard_singleton]
    norm_num
  exact card ▸ Set.encard_mono sub

/-- Abstract form of the implication after indivisibility is known. -/
theorem quartic_bound
    (torsion : ∀ x : G, ∃ d : ℕ, 0 < d ∧ d • x = 0)
    (P : G →+ G →+ Values) (a : G) (ha : (4:ℕ) • a = 0)
    (nondiv : ¬∃ y : G, (2:ℕ) • y = a) (diag : P a a = 0)
    (rad : (∀ x, P a x = 0) → ∃ y : G, (2:ℕ) • y = a) :
    4 ≤ {x : G | (2:ℕ) • x = 0}.encard := by
  classical
  obtain ⟨x,nz⟩ := not_forall.mp (mt rad nondiv)
  obtain ⟨d,pos,dx⟩ := torsion x
  have ex : ∃ k : ℕ, 0 < k ∧ ∃ j : ℕ, k • x = j • a :=
    ⟨d,pos,0,by rw [dx,zero_smul]⟩
  let k := Nat.find ex
  obtain ⟨hk,j,rel⟩ := Nat.find_spec ex
  change 0 < k at hk
  change k • x = j • a at rel
  have ek : Even k := by
    by_contra nod
    have cp : k.Coprime 4 :=
      (Nat.coprime_two_right.mpr (Nat.not_even_iff_odd.mp nod)).pow_right 2
    have p4 : addOrderOf (P a x) ∣ 4 := by
      rw [addOrderOf_dvd_iff_nsmul_eq_zero]
      change (4:ℕ) • P.flip x a = 0
      rw [← map_nsmul,ha,map_zero]
    have pk : addOrderOf (P a x) ∣ k := by
      rw [addOrderOf_dvd_iff_nsmul_eq_zero,← map_nsmul,rel,map_nsmul,diag,smul_zero]
    have one := Nat.dvd_gcd pk p4
    rw [cp.gcd_eq_one,addOrderOf_dvd_iff_nsmul_eq_zero,one_smul] at one
    exact nz one
  let y := (k/2) • x
  have outside : ∀ i : ℕ, y ≠ i • a := by
    intro i hit
    have par := Nat.even_iff.mp ek
    have h := Nat.find_min' ex (m:=k/2) ⟨by omega,i,hit⟩
    change k ≤ k/2 at h
    omega
  have e : (2:ℕ) • y = j • a := by
    dsimp [y]
    rw [← mul_smul,Nat.mul_div_cancel' (even_iff_two_dvd.mp ek),rel]
  have ej : Even j := by
    by_contra h
    obtain ⟨r,hr⟩ := Nat.not_even_iff_odd.mp h
    apply nondiv
    refine ⟨y-r • a,?_⟩
    rw [smul_sub,e,hr,add_smul,one_smul,mul_smul,add_sub_cancel_left]
  obtain ⟨r,hr⟩ := even_iff_two_dvd.mp ej
  let b := y-r • a
  have hb : (2:ℕ) • b = 0 := by
    dsimp [b]
    rw [smul_sub,e,hr,mul_smul,sub_self]
  have free : ∀ i : ℕ, b ≠ i • a := by
    intro i hi
    apply outside (i+r)
    rw [add_smul]
    exact sub_eq_iff_eq_add.mp hi
  have nb : b ≠ 0 := by simpa using free 0
  by_cases two : (2:ℕ) • a = 0
  · have na : a ≠ 0 := fun h => nondiv ⟨0,by rw [h,smul_zero]⟩
    exact two_torsion_four a b two hb na nb (by simpa using free 1)
  · exact two_torsion_four ((2:ℕ) • a) b (by rw [← mul_smul];exact ha) hb two nb (free 2)

end Examples
