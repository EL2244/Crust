import LossyFunctions.Search.Planting
import LossyFunctions.Sorting.Pairs

/-!
# The attacker cannot aim

Show the finder one table, and ask whether its collision is also a collision of a second, finer table that it does not
see. Behind the two permutations, the probability notices neither swaps of entries in both tables nor the names of the
values in either. So for regular tables it depends only on how many bits the two lose (Lemma 11.2).

The paper obfuscates the second table too. Here the reduction just evaluates it, since it holds the keys.
-/

noncomputable section
namespace LossyFunctions.Search
open Complexity Cryptography Filter Function Regime

/-- The pair `x` is a collision of the first component of `t`, but not of the second. -/
def Separates {X Y Y' : Type} (t : X → Y × Y') (x : X × X) : Prop := (t x.1).1 = (t x.2).1 ∧ (t x.1).2 ≠ (t x.2).2

/-- The probability that `A` finds such a pair, given the first component. -/
def separated {X Y Y' : Type} (A : (X → Y) → Law (X × X)) (t : X → Y × Y') : ℝ := (A fun x => (t x).1).pr (Separates t)

/-- Both components of `f`, repeated in every row. -/
def hats {v m : ℕ} (n ℓ N : ℕ) (f : Str v → Str m × Str m) (x : Str n) : Str N × Str N :=
  (hat n ℓ N (fun w => (f w).1) x, hat n ℓ N (fun w => (f w).2) x)

variable [Regime] [Attackers] {u ℓ s t : Scale} {n v m N d d' : Index → ℕ}

theorem Finder.observer_separated {A : ∀ i, (Str (n i) → Str (N i)) → Law (Str (n i) × Str (n i))} (hA : Finder s A) :
    Observer s fun i => separated (Y' := Str (N i)) (A i) :=
  fun g hg => hA.estimable (fun i k x => (g i k x).1) (fun i k => Separates (g i k)) (by small) (by small)

/-- A finder that learns nothing from the positions of the entries or from the names of the values. -/
structure CannotAim (s : Scale) (A : ∀ i, (Str (n i) → Str (N i)) → Law (Str (n i) × Str (n i))) : Prop where
  finder : Finder s A
  swaps : BlindToSwaps s fun i => separated (Y' := Str (N i)) (A i)
  names : BlindToBothNames s fun i => separated (Y' := Str (N i)) (A i)

/-- The finder `A`, when the values are padded with zeros and then permuted at random. -/
def onOutputs {K : Index → Type} [∀ i, Bits (K i)] [∀ i, Coins (K i)] (σ : ∀ i, K i → Equiv.Perm (Str (N i)))
    (A : ∀ i, (Str (n i) → Str (N i)) → Law (Str (n i) × Str (n i))) (m : Index → ℕ) (i : Index) :
    (Str (n i) → Str (m i)) → Law (Str (n i) × Str (n i)) :=
  disguise (A i) (fun _ x => x) fun k y => (σ i k).symm (fit (N i) y)

variable {A : ∀ i, (Str (n i) → Str (N i)) → Law (Str (n i) × Str (n i))}

/-- Behind the two permutations, no finder can aim. -/
theorem Finder.cannotAim {K : Index → Type} [∀ i, Bits (K i)] [∀ i, Coins (K i)] {π : ∀ i, K i → Equiv.Perm (Str (n i))}
    {σ : ∀ i, K i → Equiv.Perm (Str (N i))} (hA : Finder t A) (hπ : IsPermutable s t π) (hσ : IsPermutable s t σ)
    (le : s ≤ t) (hN : Poly s N) (spare : ∀* i, m i < N i) : CannotAim s (Search.onInputs π (onOutputs σ A m)) := by
  have hm : Poly s m := hN.of_le (spare.mono fun _ => le_of_lt)
  have outputs : Finder t (onOutputs σ A m) := hA.disguise (fun _ _ x => x)
    (fun i k (y : Str (m i)) => (σ i k).symm (fit (N i) y)) (by small [hπ.forward]) (by small [hσ.backward])
  refine ⟨(outputs.onInputs hπ (by small)).mono le, fun g hg a b => ?_, fun g g' hg hg' same => ?_⟩
  · exact (hπ.blindToSwaps le outputs.observer_separated g hg a b).congr
      (fun _ => pr_disguise ..) fun _ => pr_disguise ..
  -- A renaming does not change which pairs of inputs count, so the event can be held fixed.
  refine (hσ.blindToNames le hN spare (F := fun i h => (Search.onInputs π A i h).pr (Separates (g i)))
    (fun h hh => (hA.onInputs hπ (by small)).estimable h (fun i _ => Separates (g i)) hh (by small))
    _ _ hg.fst hg'.fst (same.mono fun _ h => h.1)).of_sub_eq (same.mono fun i same => ?_)
  simp only [separated, permuteOutputs, Search.onInputs, onOutputs, pr_disguise, Separates, ne_eq, same.1 _ _,
    same.2 _ _]
  exact congrArg₂ _ (Law.ex_comm _ _ _) (Law.ex_comm _ _ _)

/-- By Lemma 11.2, the chance of a collision that the finer table separates is the same for all nested pairs of regular
tables that lose the same numbers of bits. -/
theorem CannotAim.near [HasGenerator] (hA : CannotAim s A) (uℓ : u ≪ ℓ) (le : ℓ ≤ s) (hN : Poly s N)
    (room : ∀* i, n i = ℓ i + v i ∧ v i ≤ m i ∧ ℓ i + m i + 2 ≤ N i) (f f' : ∀ i, Str (v i) → Str (m i) × Str (m i))
    (hf : Small s f) (hf' : Small s f') (regular : ∀* i, NestedRegular (d i) (d' i) (f i))
    (regular' : ∀* i, NestedRegular (d i) (d' i) (f' i)) :
    (fun i => separated (A i) (hats (n i) (ℓ i) (N i) (f i))) ~[u]
      fun i => separated (A i) (hats (n i) (ℓ i) (N i) (f' i)) := by
  have hn : Poly s n := hN.of_le (room.mono fun _ _ => by omega)
  -- Two spare output bits make room for the blank and for the labels of the sort.
  obtain ⟨write, hwrite, inj⟩ := Short.exists_string (X := fun i => Option (Str (ℓ i) × Bool × Str (m i))) (by small) hN
  replace inj : ∀* i, Injective (write i) := room.mono fun i h => inj i (by simp; omega)
  have hcut : Small s fun i (x : Str (n i)) => cut (ℓ i) (v i) x := by small
  have hboth := (hwrite.comp (Small.id (hwrite.dom.prod hwrite.dom)).fst).pair
    (hwrite.comp (Small.id (hwrite.dom.prod hwrite.dom)).snd)
  have rename (f : ∀ i, Str (v i) → Str (m i) × Str (m i)) (hf : Small s f) :=
    hA.names (fun i => hats (n i) (ℓ i) (N i) (f i)) _ (by small)
      (hboth.comp (Small.comp (h := fun i => bothInEveryRow (f i)) (by small) hcut)) (by
        filter_upwards [inj, room] with i inj room
        simp [SameFibers, hats, hat_eq_iff (show ℓ i + m i ≤ N i by omega), inj.eq_iff, bothInEveryRow, inEveryRow])
  refine (rename f hf).mono (by small) |>.trans (.trans ?_ ((rename f' hf').mono (by small)).symm)
  exact near_of_nestedRegular (Observer.recode hA.finder.observer_separated hcut hboth)
    (hA.swaps.recode hcut hboth (room.mono fun _ h => cut_bijective h.1))
    (fun g g' hg hg' same => hA.names _ _ (hboth.comp (hg.comp hcut)) (hboth.comp (hg'.comp hcut))
      ((inj.and same).mono fun i ⟨inj, same⟩ =>
        ⟨fun _ _ => inj.eq_iff.trans ((same.1 _ _).trans inj.eq_iff.symm),
          fun _ _ => inj.eq_iff.trans ((same.2 _ _).trans inj.eq_iff.symm)⟩))
    uℓ le (room.mono fun _ h => h.2.1) hf hf' regular regular'

end LossyFunctions.Search
