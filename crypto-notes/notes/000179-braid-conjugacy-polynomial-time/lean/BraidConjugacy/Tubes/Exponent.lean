import BraidConjugacy.Tubes.Assemble
import BraidConjugacy.Tubes.Congruences

/-!
# The exponent in the rigid case

For `ψ * g ^ t` to extend to a conjugator, `g ^ t` must turn each cycle of tubes so that the contents match. Since
conjugacy of contents is an equivalence relation, the `t` that suit one cycle form a residue class. The Chinese
remainder theorem then finds a `t` that suits them all. This is case (i) of Section 18.4 of the paper.
-/

noncomputable section

namespace BraidConjugacy

open Finset Complexity

variable {I : Problem} {T : Frame} {A B : Finset ℕ} {φ₁ φ₂ φ₃ φ₄ : Braid}

/-- If `A` matches `A'`, and `B` matches both `A'` and `B'`, then `A` matches `B'`. -/
theorem Problem.Permutes.contents_trans (h : I.Permutes T) (hA : A ∈ T.tubes) (hB : B ∈ T.tubes)
    (h₁ : I.ConjugatesOutside T φ₁) (h₂ : I.ConjugatesOutside T φ₂) (h₃ : I.ConjugatesOutside T φ₃)
    (h₄ : I.ConjugatesOutside T φ₄) (e : φ₂ • B = φ₁ • A) (e' : φ₃ • B = φ₄ • A)
    (a : ∃ β, (I.contents A (φ₁ • A)).Conjugator β) (b : ∃ β, (I.contents B (φ₂ • B)).Conjugator β)
    (c : ∃ β, (I.contents B (φ₃ • B)).Conjugator β) : ∃ β, (I.contents A (φ₄ • A)).Conjugator β := by
  have iff {A φ} (hA : A ∈ T.tubes) (hφ : I.ConjugatesOutside T φ) (β) :=
    h.conjugator_contents_iff (β := β) hA fun γ hγ => (hφ.returns_iff h hγ hA).2
  obtain ⟨β₁, m₁, a⟩ := a.imp fun β => (iff hA h₁ β).1
  obtain ⟨β₂, m₂, b⟩ := b.imp fun β => (iff hB h₂ β).1
  obtain ⟨β₃, m₃, c⟩ := c.imp fun β => (iff hB h₃ β).1
  rw [show #B = #A by simpa using congrArg card e] at m₂ m₃
  refine ⟨β₃ * (β₂⁻¹ * β₁), (iff hA h₄ _).2 ⟨mul_mem m₃ (mul_mem (inv_mem m₂) m₁), fun γ hγ fix => ?_⟩⟩
  have fix' : γ.1 • B = B := by rwa [← h₂.returns_iff h hγ hB, e, h₁.returns_iff h hγ hA]
  rw [e] at b
  rw [e'] at c
  exact ⟨fix, (c γ hγ fix').2.1, (c γ hγ fix').2.2.mul_left ((b γ hγ fix').2.2.inv_symm_left.mul_left (a γ hγ fix).2.2)⟩

/-- The condition on `t` that `ψ * g ^ t` take every tube in the cycle of `A` to a partner in `R`. -/
def cycleCondition (n : ℕ) (R : TubePairs) (ψ g : Word) (A : Finset ℕ) : Congruence :=
  (period n g A, (range (period n g A)).filter fun t => ∀ j < period n g A,
    (braid (powWord g j) • A, braid (ψ ++ powWord g (t + j)) • A) ∈ R)

/-- An exponent that suits all the cycles, if there is one. -/
def exponent (n : ℕ) (T : Frame) (R : TubePairs) (ψ g : Word) : Binary ℕ :=
  commonSolution ((sorted T.tubes).map (cycleCondition n R ψ g))

/-- **If some exponent matches the contents of all the tubes, then the computed one does.** Here `S` is the set of the
tubes of the second tuple, and `R` lists exactly the pairs of tubes with conjugate contents. -/
theorem exponent_spec (h : I.Permutes T) {ψ g : Word} (ok : I.Admissible T ψ g) {R : TubePairs} {S : Finset (Finset ℕ)}
    (exact : ∀ A ∈ T.tubes, ∀ φ : Braid, (A, φ • A) ∈ R ↔ φ • A ∈ S ∧ ∃ β, (I.contents A (φ • A)).Conjugator β)
    {s : ℕ} (good : ∀ A ∈ T.tubes, (A, (braid ψ * braid g ^ s) • A) ∈ R) :
    ∀ A ∈ T.tubes, (A, (braid ψ * braid g ^ (exponent I.1 T R ψ g).val) • A) ∈ R := by
  -- `E A j t` says that the exponent `t` suits the `j`-th tube in the cycle of `A`.
  let E (A : Finset ℕ) (j t : ℕ) : Prop := (braid g ^ j • A, (braid ψ * braid g ^ t) • braid g ^ j • A) ∈ R
  have tube {A} (hA : A ∈ T.tubes) (j : ℕ) : braid g ^ j • A ∈ T.tubes :=
    Frame.MapsTubes.smul_mem_tubes (pow_mem ok.preserves j) h.valid h.valid hA
  have add (A : Finset ℕ) (t j : ℕ) : (braid ψ * braid g ^ t) • braid g ^ j • A = braid ψ • braid g ^ (t + j) • A := by
    simp [pow_add, mul_smul]
  have mod {A} (hA : A ∈ T.tubes) (j t) : E A (j % period I.1 g A) (t % period I.1 g A) ↔ E A j t := by
    have := pow_mod_period_smul h.valid ok.preserves hA
    simp only [E, add]
    rw [this, ← this (_ + _), ← Nat.add_mod, this]
  have pos (A) : 0 < period I.1 g A := Nat.succ_pos _
  have meaning {A} (hA : A ∈ T.tubes) (t : ℕ) :
      t % (cycleCondition I.1 R ψ g A).1 ∈ (cycleCondition I.1 R ψ g A).2 ↔ ∀ j, E A j t := by
    simp only [cycleCondition, mem_filter, mem_range, Nat.mod_lt _ (pos A), true_and, braid_append, braid_powWord]
    refine ⟨fun all j => (mod hA ..).1 ?_, fun all j lt => ?_⟩
    · simpa only [E, add, ← mul_smul (braid ψ)] using all _ (Nat.mod_lt j (pos A))
    · simpa only [E, add, ← mul_smul (braid ψ), Nat.mod_eq_of_lt lt] using (mod hA ..).2 (all j)
  have trans {A} (hA : A ∈ T.tubes) {i j t₁ t₂ t₃ t₄} (a : E A i t₁) (b : E A j t₂) (c : E A j t₃) (e : t₂ + j = t₁ + i)
      (e' : t₃ + j = t₄ + i) : E A i t₄ := by
    have out := ok.conjugates.mul_pow ok.preserves ok.commutes
    simp only [E, exact _ (tube hA _)] at a b c ⊢
    exact ⟨by simpa only [add, e'] using c.1, h.contents_trans (tube hA i) (tube hA j) (out t₁) (out t₂) (out t₃)
      (out t₄) (by rw [add, add, e]) (by rw [add, add, e']) a.2 b.2 c.2⟩
  intro A hA
  suffices ∀ c ∈ (sorted T.tubes).map (cycleCondition I.1 R ψ g), c.IsClass ∧ s % c.1 ∈ c.2 by
    simpa only [E, pow_zero, one_smul, exponent] using
      (meaning hA _).1 (commonSolution_spec this _ (List.mem_map_of_mem (mem_sorted.2 hA))) 0
  -- If both `a` and `a + d` suit a cycle, then turning it by `d` steps preserves the contents.
  refine List.forall_mem_map.2 fun A hA => ?_
  rw [mem_sorted] at hA
  refine ⟨⟨pos A, fun {a d} first second t => ?_⟩, (meaning hA s).2 fun j => good _ (tube hA j)⟩
  simp only [meaning hA] at first second ⊢
  refine ⟨fun all j => ?_, fun all j => trans hA (second j) (first (j + d)) (all (j + d)) (by omega) (by omega)⟩
  obtain ⟨i, e⟩ : ∃ i, j + period I.1 g A * d = i + d :=
    Nat.exists_eq_add_of_le' ((Nat.le_mul_of_pos_left d (pos A)).trans (Nat.le_add_left ..))
  rw [← mod hA, ← Nat.add_mul_mod_self_left j _ d, e, mod hA]
  exact trans hA (first (i + d)) (second i) (all i) (by omega) (by omega)

end BraidConjugacy
