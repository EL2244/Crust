import OTCombiners.Candidates
import OTCombiners.ChoosingTheOracle
/-!
# There is no combiner (Theorems 7.1 and 1.1)

Divide the candidates between Alice and Bob, and let each invert its own. For a set of oracles that is not null, one of
the two breaks the combined protocol. For almost every oracle, no reduction turns either of them into an attack on a
candidate that it does not own. An oracle with both properties refutes the combiner.
-/
noncomputable section
namespace OTCombiners
open Complexity Shared Filter MeasureTheory

variable {m : ℕ}

/-- The adversary `Z` makes polynomially many queries, and inverts only the candidates that satisfy `mayInvert`. -/
def InvertsOnly (mayInvert : Fin m → Prop) (Z : Oracles m → View → Bool) : Prop :=
  ∃ q, PolyBounded q ∧ ∀ v, Computes (oracle fun i => mayInvert i.1) (fun π => Z π v) (q v.κ)

/-- For a set of oracles that is not null, one of the two owners breaks the combined protocol. -/
theorem exists_attack (owner : Fin m → Party) {C : Construction (Call m)} (fast : C.IsPolyTime) :
    ∃ Z : Party → Oracles m → View → Bool, (∀ p, InvertsOnly (owner · = p) (Z p)) ∧
      ∃ᵐ π ∂randomWorld, ∃ p, (C.run (call (candidate π))).BrokenBy p (Z p π) := by
  obtain ⟨t, ht, bounded⟩ := fast.bounded
  -- There is no random oracle here, so its domain is empty.
  obtain ⟨A, q, hq, few, succeeds⟩ := attack_often_succeeds owner (K := fun _ => Empty) ht fun κ =>
    (bounded κ).fewQueries (O := fun w => call (candidate w.1)) fun c =>
      ((computes_call (fun _ => False) c).reindex Prod.fst).comp (m := 1) fun x => .query (O := withHash _) (.inl x)
  refine ⟨fun p π v => A v.κ (π, Empty.elim) p v, fun p => ⟨q, hq, fun v => ?_⟩, succeeds.mono fun π ⟨p, often⟩ => ?_⟩
  · refine (((few v.κ p v).reindex (·, Empty.elim)).comp (m := 1) ?_).mono (by omega)
    rintro (x | ⟨⟨⟩⟩)
    exact .query x
  · refine ⟨p, NonNegligible.of_frequently (δ := 1 / 5) (by norm_num) (often.mono fun κ wins => ?_)⟩
    have single (φ : (Empty → Bool) → ℝ) : (unif _).ex φ = φ Empty.elim :=
      (Law.ex_congr _ fun H => congrArg φ (Subsingleton.elim H Empty.elim)).trans (Law.ex_const _ _)
    rw [single] at wins
    cases p <;> exact wins

/-- For almost every oracle, an adversary helps reductions only against the candidates that it can invert. -/
theorem InvertsOnly.broken {mayInvert : Fin m → Prop} {Z : Oracles m → View → Bool} (h : InvertsOnly mayInvert Z) :
    ∀ᵐ π ∂randomWorld, ∀ j ∈ broken (candidate π) (Z π), mayInvert j := by
  obtain ⟨q, hq, few⟩ := h
  have answers : ∀ x : Call m ⊕ View, ∃ n ≤ codeLength x, Computes (oracle fun i => mayInvert i.1)
      (fun π => Sum.elim (call (candidate π)) (fun v => [Z π v]) x) (q n + 1)
    | .inl c => ⟨0, Nat.zero_le _, (computes_call _ c).mono (by omega)⟩
    | .inr v => ⟨v.κ, v.κ_le_codeLength.trans (codeLength_le_inr v), ((few v).map fun b => [b]).mono (by omega)⟩
  refine ae_all_iff.2 fun j => ?_
  by_cases inverts : mayInvert j
  · exact .of_forall fun _ _ => inverts
  filter_upwards [no_reduction_breaks inverts (fun _ => Law.pure ()) hq.succ fun _ => answers] with π secure hj
  simp only [OTCombiners.broken, Finset.mem_filter] at hj
  obtain ⟨-, p, R, breaks⟩ := hj
  exact (secure p R (by simpa [OT.BrokenBy, candidate_isCorrect π j _] using breaks)).elim

/-- Alice owns the candidates of her set, and Bob owns the others. -/
theorem Cover.exists_owner {𝒜 ℬ : Set (Finset (Fin m))} (cover : Cover 𝒜 ℬ) (h𝒜 : IsAdversaryStructure 𝒜)
    (hℬ : IsAdversaryStructure ℬ) : ∃ owner : Fin m → Party, ∀ J : Finset (Fin m),
      ((∀ j ∈ J, owner j = .alice) → J ∈ 𝒜) ∧ ((∀ j ∈ J, owner j = .bob) → J ∈ ℬ) := by
  obtain ⟨S, hS, S', hS', all⟩ := cover
  refine ⟨fun j => if j ∈ S then .alice else .bob, fun J =>
    ⟨fun h => h𝒜.closed (fun j hj => by simpa using h j hj) hS, fun h => hℬ.closed (fun j hj => ?_) hS'⟩⟩
  exact (Finset.mem_union.1 (all ▸ Finset.mem_univ j)).resolve_left (by simpa using h j hj)

/-- **Theorem 7.1.** -/
theorem no_combiner_if_covered : NoCombinerIfCovered := by
  rintro m 𝒜 ℬ h𝒜 hℬ cover ⟨C, fast, secure⟩
  obtain ⟨owner, tolerated⟩ := cover.exists_owner h𝒜 hℬ
  obtain ⟨Z, inverts, succeeds⟩ := exists_attack owner fast
  obtain ⟨π, ⟨p, breaks⟩, hers, his⟩ :=
    (succeeds.and_eventually ((inverts .alice).broken.and (inverts .bob).broken)).exists
  obtain ⟨alice, bob⟩ := secure (candidate π) (candidate_isCorrect π) (Z p π)
  cases p
  · exact alice breaks ((tolerated _).1 hers)
  · exact bob breaks ((tolerated _).2 his)

theorem isAdversaryStructure_allBut (k m : ℕ) : IsAdversaryStructure (allBut k m) :=
  ⟨⟨∅, Nat.zero_le _⟩, fun _ _ sub hS => (Finset.card_le_card sub).trans hS⟩

/-- **Theorem 1.1.** If `2k ≤ m`, then two sets of `m - k` candidates cover all of them. -/
theorem no_combiner_without_majority : NoCombinerWithoutMajority := by
  intro k m _ half combiner
  obtain ⟨S, -, card⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin m))) (n := m - k) (by simp)
  have cover : Cover (allBut k m) (allBut k m) :=
    ⟨S, card.le, Sᶜ, show Sᶜ.card ≤ m - k by rw [Finset.card_compl, Fintype.card_fin]; omega, Finset.union_compl S⟩
  exact no_combiner_if_covered m _ _ (isAdversaryStructure_allBut k m) (isAdversaryStructure_allBut k m) cover
    (combiner twoMessages twoMessages_isPolyTime)

end OTCombiners
