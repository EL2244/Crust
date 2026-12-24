import ShiftConjugacy.Arithmetic.BlockMatrices
import ShiftConjugacy.Arithmetic.Bounds
/-!
# Narrowing the search to a finite list (Section 14.2)

There are infinitely many filtered isomorphisms, but only finitely many modulo the realizable automorphisms. Lemma 14.2
reaches all of these classes by quoting the Jordan–Zassenhaus theorem and the algorithms of Grunewald and Segal. Here
nothing is quoted. We prove that every class has a member whose entries and lag are below an explicit bound, so the
algorithm can simply try all shift equivalences up to that bound.

The outer steps are the paper's, and the innermost one replaces the two citations.

1. `BlockMatrices`: a shift equivalence is an isomorphism between two idempotents of a ring Λ[1/a].
2. `Orders`: it is enough to make it small modulo the radical, because a subgroup of finite index contains the unipotent
   elements that are congruent to 1 (`FiniteIndex`).
3. `ModuloRadical`: there it is an isomorphism of lattices over a semisimple order.
4. `Semisimple`: deform one lattice into the other (`Paths`), and follow a reduced basis (`Minima`, `Reduced`). It moves
   in small steps (`Neighbours`) through a bounded number of states (`Shapes`), and cutting out the loops leaves a
   bounded number of steps.

Each lemma has its own bound, a formula with a name such as `solutionBound`. No attempt is made to keep these low, and
all that matters about them is that they are primitive recursive (`Bounds`).
-/
namespace ShiftConjugacy
open Sum Arithmetic

/-- The bound for a reflexive pattern, with room for one more factor A^p. -/
theorem Arithmetic.exists_explicit_bound : ∃ bound : ℕ → ℕ, Primrec bound ∧ ∀ n, ∀ p ≤ n,
    n * (n * n) ^ p * orderBound (patternBound (n + n)) ≤ bound n ∧
      p * (orderBound (patternBound (n + n)) + 2) ≤ bound n :=
  ⟨fun n => n * (n * n + 1) ^ n * orderBound (patternBound (n + n)) + n * (orderBound (patternBound (n + n)) + 2),
    by unfold patternBound; fun_prop, fun n p hp => ⟨le_add_right (by gcongr <;> omega), le_add_left (by gcongr)⟩⟩

/-- **Modulo a subgroup of bounded index, every shift equivalence is small.**

The pattern `P` is a transitive relation on the vertices of A and B together, which contains the edges of A^p and B^p.
The property `H` picks out a subgroup of the automorphisms of A in this pattern. Let `size` bound the sizes and entries
of A and B, the power `p`, and the index of `H`. Given any shift equivalence (R, S) over ℤ in the pattern, there is
another one (R', S') whose entries and lag are at most `bound size`, and which lies in the same coset: the automorphism
R'S is in `H`. -/
theorem exists_small_equivalence : ∃ bound : ℕ → ℕ, Primrec bound ∧
    ∀ (size : ℕ) {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (A : Matrix ι ι ℤ)
      (B : Matrix κ κ ℤ) (p : ℕ) (P : ι ⊕ κ → ι ⊕ κ → Prop) (H : Matrix ι ι ℤ → Prop),
      Fintype.card ι ≤ size → Fintype.card κ ≤ size → EntriesLE size A → EntriesLE size B → p ≤ size →
      (∀ u v w, P u v → P v w → P u w) →
      SupportedIn (fun i j => P (inl i) (inl j)) (A ^ p) → SupportedIn (fun i j => P (inr i) (inr j)) (B ^ p) →
      HasIndexLE A p (fun i j => P (inl i) (inl j)) H size →
      ∀ R S l, IsShiftEquivalence A B R S (p * l) →
        SupportedIn (fun i j => P (inl i) (inr j)) R → SupportedIn (fun j i => P (inr j) (inl i)) S →
        ∃ R' S' l', IsShiftEquivalence A B R' S' (p * l') ∧
          SupportedIn (fun i j => P (inl i) (inr j)) R' ∧ SupportedIn (fun j i => P (inr j) (inl i)) S' ∧
          EntriesLE (bound size) R' ∧ EntriesLE (bound size) S' ∧ p * l' ≤ bound size ∧ H (R' * S) := by
  obtain ⟨bound, primrec, le⟩ := exists_explicit_bound
  refine ⟨bound, primrec, fun n ι κ _ _ _ _ A B p P H hι hκ hA hB hp trans pA pB index R S l h pR pS => ?_⟩
  obtain ⟨entries_le, lag_le⟩ := le n p hp
  -- Add the diagonal to the pattern, so that it defines a ring.
  have absorb {u v w} (h : P u v) : v = w ∨ P v w → P u w := (·.elim (· ▸ h) (trans u v w h))
  obtain ⟨R', S', l', h', pR', pS', hR', hS', lag, mem⟩ := exists_small_of_reflexive
    (n := n + n) (P := fun u v => u = v ∨ P u v) (h := h)
    (hV := by omega) (hp := by omega) (le := Nat.le_add_right n n)
    (hA := entriesLE_mono hA (by omega)) (hB := entriesLE_mono hB (by omega))
    (refl := fun _ => .inl rfl) (trans := fun _ _ _ h h' => h.elim (· ▸ h') fun h => .inr (absorb h h'))
    (pA := fun i j ne => .inr (pA i j ne)) (pB := fun i j ne => .inr (pB i j ne))
    (pR := fun i j ne => .inr (pR i j ne)) (pS := fun i j ne => .inr (pS i j ne))
    (hH := hasIndexLE_of_absorb index pA fun _ _ _ => absorb)
  -- A factor A^p or B^p takes the result back into the given pattern.
  exact ⟨A ^ p * R', B ^ p * S', l' + 2, by convert h'.delay p p using 1; ring,
    supportedIn_mul (fun _ v _ => absorb (v := inl v)) pA pR',
    supportedIn_mul (fun _ v _ => absorb (v := inr v)) pB pS',
    entriesLE_mono (entriesLE_mul hι (entriesLE_pow hι hA p) hR') entries_le,
    entriesLE_mono (entriesLE_mul hκ (entriesLE_pow hκ hB p) hS') entries_le,
    (Nat.mul_le_mul_left p (Nat.add_le_add_right lag 2)).trans lag_le, by rwa [Matrix.mul_assoc, index.delay]⟩

end ShiftConjugacy
