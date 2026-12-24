import EitherKEM.Circuits.Shannon.Slots
import EitherKEM.Specified.Interpolation
import EitherKEM.Specified.Patterns
import EitherKEM.Specified.Ranks
/-!
# The decoder for one polynomial

Sort the symbols and the blocks. For each allowed test pattern, interpolate a polynomial and add up its metrics.
Keep the nearest.
-/
noncomputable section
namespace EitherKEM.Specified
open Complexity Circuits Finset
open ShannonKEM.ReedSolomon (Symbol Whole TestPattern symbolRank)
variable {α : Type} [Wired α] {F : ShannonKEM.ReedSolomon.Level} {n : ℕ}
  {s : α → Fin n → Symbol F.h → ℕ} {pad : α → Fin n → Symbol F.h}

/-- The limits for which the gates are counted. All six polynomials of ShannonKEM keep to them. -/
abbrev Modest (F : ShannonKEM.ReedSolomon.Level) (n : ℕ) : Prop :=
  (F.h ≤ 16 ∧ F.k ≤ 13 ∧ n ≤ 20) ∧ 7 ≤ F.h ∧ F.k ≤ n ∧ F.most ≤ 7 ∧ F.theta ≤ 2 ^ 9 ∧ max F.lo F.clip < 2 ^ 10

/-- The polynomial that a test pattern yields, given the order of the blocks and their best symbols. -/
theorem finds_candidate (field : Whole F.h F.poly) (points : F.Apart n) (modest : Modest F n)
    {place : α → Equiv.Perm (Fin n)} (places : ∀ i, HasNumber 6 (fun x => place x i) 0)
    {best : α → Fin n → Fin (2 ^ 7) → Symbol F.h} (symbols : IsProj best)
    (ranked : ∀ x i r a, symbolRank (s x i) (pad x i) a = r.val ↔ a = best x i r)
    {I : TestPattern n} (allowed : F.Allows Fin.val I) :
    Finds (fun x c => ∀ c',
        (∀ i r, I (place x i) = some r → symbolRank (s x i) (pad x i) (F.codeword c' i) = r) ↔ c' = c)
      (2 ^ 26 + 20 * 2 ^ 12) := by
  let rank (p : Fin n) : Fin (2 ^ 7) :=
    ⟨(I p).getD 0, (rank_lt_of_allows allowed p).trans_le (Nat.pow_le_pow_right two_pos (by omega))⟩
  let named (x : α) (i p : Fin n) := ((I p).isSome, best x i (rank p))
  have block (i : Fin n) : HasCirc (fun x => named x i (place x i)) (2 ^ 12) :=
    (((places i).cases (F := fun p x => named x i ⟨p % n, Nat.mod_lt _ i.pos⟩) fun p =>
      ((IsProj.const _).prodMk (isProj_at (isProj_at symbols i) _)).hasCirc (s := 0)).mono (by simp; omega)).congr
      fun x => congrArg _ (Fin.ext (Nat.mod_eq_of_lt (place x i).2).symm)
  obtain ⟨through, circuit, unique⟩ := finds_interpolant field points modest.1
  refine ⟨_, circuit.comp (hasCirc_table (v := fun x i => named x i (place x i)) block (by simp; omega)),
    fun x c' => Iff.trans (forall_congr' fun i => ?_) (unique _ ?_ c')⟩
  · simp only [named, ← ranked, rank]
    cases I (place x i) <;> simp
  · simpa only [named, Option.isSome_iff_ne_none] using ((allows_comp (place x)).2 allowed).1

theorem hasCirc_codeword (small : F.h ≤ 16 ∧ F.k ≤ 13 ∧ n ≤ 20) {c : α → Fin F.k → Symbol F.h} (hc : IsProj c)
    (i : Fin n) : HasCirc (fun x => F.codeword (c x) i) (13 * (16 * (2 * 16) + 16)) :=
  (Shannon.hasCirc_evalAt _ _ hc).mono (by gcongr <;> omega)

/-- The total metric of a polynomial takes one look-up in each block. -/
theorem hasNumber_total (small : F.h ≤ 16 ∧ F.k ≤ 13 ∧ n ≤ 20) (metrics : ∀ i a, HasNumber 10 (s · i a) 0)
    {c : α → Fin F.k → Symbol F.h} (hc : IsProj c) :
    HasNumber 15 (fun x => ∑ i, s x i (F.codeword (c x) i)) (3 * 2 ^ 24) :=
  (HasNumber.sum (fun i => hasNumber_lookup (metrics i) (hasCirc_codeword small hc i) small.1) 5
    (by simp; omega)).weaken le_rfl (by simp; omega) fun _ => rfl

/-- **A circuit chooses a polynomial as the specified decoder does.** -/
theorem finds_chosen (field : Whole F.h F.poly) (points : F.Apart n) (modest : Modest F n)
    (metrics : ∀ i a, HasNumber 10 (s · i a) 0) (pads : IsProj pad) :
    Finds (fun x => F.Chooses (s x) (pad x)) (2 ^ 45 + patternCount F n * 2 ^ 27) := by
  have few : Fintype.card (Fin n) ≤ 20 := by simpa using modest.1.2.2
  -- Sort the symbols and the blocks.
  choose best sorter ranked using fun i => finds_best_symbols (by omega) (metrics i) (isProj_at pads i)
  obtain ⟨place, places, sorted⟩ := exists_order (θ := F.theta) (by omega) (by omega) (by omega) metrics
  refine (Finds.store (hasCirc_table (v := fun x i => best i x) sorter few) fun X _ e input symbols =>
    Finds.storeNumbers (t := patternCount F n * 2 ^ 27) (fun i => (places i).comp_proj input) few
      fun Y _ e' input' places => ?_).mono (by omega)
  -- The pattern that changes nothing in some `k` blocks is allowed, so there is a candidate.
  obtain ⟨T, listed, count⟩ := exists_patterns F n
  obtain ⟨K, -, size⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := F.k) (by simp; omega)
  have plain : (fun i => if i ∈ K then some 0 else none) ∈ T :=
    (listed _).2 ⟨by simpa using size, .inl (by simp [apply_ite (Option.getD · 0)])⟩
  -- Compute every candidate with its total metric, and keep the least.
  choose candidate circuit yields using fun I : T => finds_candidate field points modest places (symbols.comp input')
    (fun x i => ranked i (e (e' x))) ((listed I).1 I.2)
  have pair := IsProj.id (α := Y × (Fin F.k → Symbol F.h))
  have total := hasNumber_total modest.1
    (fun i a => (metrics i a).comp_proj (input.comp (input'.comp pair.fst))) pair.snd
  obtain ⟨nearest, search, least⟩ := finds_least (T := univ) ⟨⟨_, plain⟩, mem_univ _⟩
    (fun I _ => (circuit I).share ((pair.snd.hasCirc (s := 0)).prodMk total.circuit)) (.wires IsProj.id.snd)
    (c := 13 * 16 + 15) (by simpa using Nat.mul_le_mul modest.1.2.1 modest.1.1)
  refine ⟨fun x => (nearest x).1, (IsProj.id.fst.comp_circ search).mono
    (Nat.mul_le_mul (by simpa using count) (by decide)), fun x => ?_⟩
  obtain ⟨⟨I, -, found⟩, least⟩ := least x
  simp only [found] at least ⊢
  let π := place (e (e' x))
  refine ⟨π.toEmbedding.trans Fin.valEmbedding, sorted _,
    ⟨_, (allows_comp π).2 ((listed I).1 I.2), (yields I x _).2 rfl⟩, ?_⟩
  rintro c ⟨J, allowed, fits⟩
  obtain ⟨J, rfl⟩ : ∃ J' : TestPattern n, J = fun i => J' (π i) := ⟨J ∘ π.symm, by simp⟩
  let J' : T := ⟨J, (listed J).2 ((allows_comp π).1 allowed)⟩
  rw [(yields J' x c).1 fits]
  exact (total.num_bin (x, _)).ge.trans ((least J' (mem_univ _)).trans (total.num_bin (x, _)).le)

end EitherKEM.Specified
