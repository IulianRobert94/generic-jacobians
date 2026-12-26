/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted as a research, proof and verification tool.
-/
import Mathlib

/-!
The group-theoretic implication of the two pairing values.
The group G can be infinite. No nondegeneracy of its pairing is needed.
-/

namespace Examples

open Function

abbrev Values := AddCircle (1 : ℚ)

variable {G : Type*} [AddCommGroup G] {n : ℕ}

noncomputable def cyclic (x : G) (h : n • x = 0) : ZMod n →+ G :=
  ZMod.lift n ⟨zmultiplesHom G x, by simpa using h⟩

@[simp] theorem cyclic_int (x : G) (h : n • x = 0) (k : ℤ) :
    cyclic x h (k:ZMod n) = k • x := by
  rw [cyclic, ZMod.lift_coe]
  rfl

@[simp] theorem cyclic_one (x : G) (h : n • x = 0) : cyclic x h 1 = x := by
  simpa using cyclic_int x h 1

theorem cyclic_injective {x : G} (h : n • x = 0) (o : addOrderOf x = n) :
    Injective (cyclic x h) := by
  unfold cyclic
  apply (ZMod.lift_injective n).mpr
  intro m hm
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ← o, addOrderOf_dvd_iff_zsmul_eq_zero]
  exact hm

theorem cyclic_all (hn : 0 < n) {x : Values} (h : n • x = 0) (o : addOrderOf x = n) :
    Set.range (cyclic x h) = {y : Values | n • y = 0} := by
  let _ : NeZero n := ⟨hn.ne'⟩
  apply (Set.finite_range _).eq_of_subset_of_encard_le
  · rintro _ ⟨y,rfl⟩
    change n • cyclic x h y = 0
    rw [← map_nsmul,nsmul_eq_mul,ZMod.natCast_self,zero_mul,map_zero]
  have e := Equiv.ofInjective _ (cyclic_injective h o)
  have he : (Set.range (cyclic x h)).encard=n := by
    rw [Set.encard, ← ENat.card_congr e, ENat.card_eq_coe_fintype_card, ZMod.card]
  rw [he]
  refine AddCircle.card_torsion_le_of_isSMulRegular _ n hn.ne' ?_
  exact .of_right_eq_zero_of_smul (fun y hy => by simpa [nsmul_eq_mul, hn.ne'] using hy)

/-- Express all values of a character in units of one fixed generator of order n. -/
theorem coordinate (hn : 0 < n) {x : Values} (h : n • x = 0) (o : addOrderOf x = n)
    (A : G →+ Values) (torsion : ∀ a, n • A a = 0) :
    ∃ B : G →+ ZMod n, ∀ a, cyclic x h (B a) = A a := by
  have inj := cyclic_injective h o
  have has : ∀ a, ∃ y, cyclic x h y = A a := by
    intro a
    change A a ∈ Set.range (cyclic x h)
    rw [cyclic_all hn h o]
    exact torsion a
  choose b hb using has
  refine ⟨⟨⟨b,?_⟩,?_⟩,hb⟩
  · apply inj
    rw [hb,map_zero,map_zero]
  · intro a a'
    change b (a+a') = b a + b a'
    apply inj
    rw [hb,map_add,map_add,hb,hb]

theorem map_cyclic {x : G} (h : n • x = 0) (A : G →+ ZMod n) (i : ZMod n) :
    A (cyclic x h i) = i*A x := by
  obtain ⟨i,rfl⟩ := ZMod.intCast_surjective i
  rw [cyclic_int,map_zsmul,zsmul_eq_mul]

/-- A split copy with the two specified generators, even in the nonalternating case. -/
theorem split_chars (hn : 0 < n) (a b : G) (ha : n • a = 0) (hb : n • b = 0)
    (A B : G →+ Values) (tA : ∀ x, n • A x = 0) (tB : ∀ x, n • B x = 0)
    (z : A a = 0) (pair : A b = B a) (o : addOrderOf (A b) = n) :
    ∃ (i : ZMod n × ZMod n →+ G) (r : G →+ ZMod n × ZMod n),
      i (1,0) = a ∧ i (0,1) = b ∧ LeftInverse r i := by
  obtain ⟨s,hs⟩ := coordinate hn (tA b) o A tA
  obtain ⟨t,ht⟩ := coordinate hn (tA b) o B tB
  have inj := cyclic_injective (tA b) o
  have sa : s a = 0 := inj (by rw [hs,z,map_zero])
  have sb : s b = 1 := inj (by rw [hs,cyclic_one])
  have ta : t a = 1 := inj (by rw [ht,← pair,cyclic_one])
  let i := (cyclic a ha).coprod (cyclic b hb)
  let r := (t-((AddMonoidHom.mulRight (t b)).comp s)).prod s
  refine ⟨i,r,by simp [i],by simp [i],?_⟩
  rintro ⟨x,y⟩
  ext <;> simp [r,i,map_cyclic,sa,sb,ta]

/-- Apply the previous lemma to a pairing with values in Q/Z. -/
theorem split_pairing (hn : 0 < n) (a b : G) (ha : n • a = 0) (hb : n • b = 0)
    (P : G →+ G →+ Values) (z : P a a = 0) (o : addOrderOf (P a b) = n) :
    ∃ (i : ZMod n × ZMod n →+ G) (r : G →+ ZMod n × ZMod n),
      i (1,0) = a ∧ i (0,1) = b ∧ LeftInverse r i := by
  refine split_chars hn a b ha hb (P a) (P.flip b) ?_ ?_ z rfl o
  · intro x
    have e := DFunLike.congr_fun (map_nsmul P n a) x
    simpa [ha] using e.symm
  · intro x
    change n • P x b = 0
    rw [← map_nsmul,hb,map_zero]

end Examples
