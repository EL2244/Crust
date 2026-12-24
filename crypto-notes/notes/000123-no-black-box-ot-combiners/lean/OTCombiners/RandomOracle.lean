import OTCombiners.Impossibility
import OTCombiners.RandomOracle.Adversary
/-!
# A random oracle does not help (Remark 7.2)

The proof is that of Theorem 7.1, with only the injections fixed. The paper lets a circuit sample `H` and fixes its best
coins. Here Lemma 5.3 allows coins, and the reduction's `H` is taken as its coins.
-/
noncomputable section
namespace OTCombiners
open Complexity Shared Filter MeasureTheory

variable {m : ℕ} {s : Shape}

/-! ## Only short strings are hashed -/

theorem callOrHash_of_short (candidates : Fin m → OT s) (H : Bitstring → Bool) {L : ℕ} : ∀ q, codeLength q ≤ L →
    callOrHash candidates H q = callOrHash candidates (extendHash fun v : Short L => H v) q
  | .inl _, _ => rfl
  | .inr v, short => congrArg ([·])
    (extendHash_restrict H ((length_lt_codeLength v).le.trans ((codeLength_le_inr v).trans short))).symm

theorem Construction.Bounded.run_of_short {C : Construction (Call m ⊕ Bitstring)} {κ t : ℕ} (bounded : C.Bounded κ t)
    (candidates : Fin m → OT s) (H : Bitstring → Bool) :
    let P := C.run (callOrHash candidates H)
    let P' := C.run (callOrHash candidates (extendHash fun v : Short t => H v))
    (∀ p Z, P.advantage p Z κ = P'.advantage p Z κ) ∧ P.error κ = P'.error κ :=
  OT.advantage_error_congr fun v hv =>
    ⟨congrArg fit ((bounded.next v hv).run_congr (callOrHash_of_short candidates H)),
      (bounded.output v hv).run_congr (callOrHash_of_short candidates H)⟩

theorem computes_callOrHash (mayInvert : Fin m × ℕ → Prop) (L : ℕ) (q : Call m ⊕ Bitstring) :
    Computes (withHash mayInvert)
      (fun w : Oracles m × (Short L → Bool) => callOrHash (candidate w.1) (extendHash w.2) q) 1 := by
  obtain c | v := q
  · exact ((computes_call mayInvert c).reindex Prod.fst).comp (m := 1) fun x => .query (O := withHash _) (.inl x)
  · by_cases short : v.length ≤ L
    · exact (Computes.query (.inr ⟨v, short⟩)).congr fun w => by simp [withHash, callOrHash, extendHash, short]
    · exact (Computes.const [false]).congr fun w => by simp [callOrHash, extendHash, short]

/-! ## The two halves of the argument -/

/-- Lemma 5.3 in the random oracle model: an adversary whose steps take few queries and invert only other candidates is
almost never of any help against candidate `j`. -/
theorem not_brokenOverH {mayInvert : Fin m → Prop} {j : Fin m} (secure : ¬ mayInvert j) {Z : Oracles m → HashAdversary}
    {q : ℕ → ℕ} (hq : PolyBounded q)
    (few : ∀ x, Computes (oracle fun i => mayInvert i.1) (fun π => (Z π).step x) (q x.1.κ)) :
    ∀ᵐ π ∂randomWorld, j ∉ brokenOverH (candidate π) (Z π) := by
  have hides (d : ℕ) := no_reduction_breaks secure (fun κ => law (extendHash (L := κ ^ d + d)))
    (O := fun H π => Sum.elim (callOrHash (candidate π) H) (Z π).step) (hq.add (.const 1)) <| by
      rintro H ((c | v) | ⟨v, answers⟩)
      · exact ⟨0, Nat.zero_le _, (computes_call _ c).mono (by omega)⟩
      · exact ⟨0, Nat.zero_le _, .const [H v]⟩
      · refine ⟨v.κ, le_trans ?_ (codeLength_le_inr _), (few (v, answers)).mono (Nat.le_succ _)⟩
        have := v.κ_le_codeLength
        rw [codeLength_pair]
        omega
  filter_upwards [ae_all_iff.2 hides] with π hides broken
  simp only [brokenOverH, Finset.mem_filter, Finset.mem_univ, true_and] at broken
  obtain ⟨p, R, breaks⟩ := broken
  obtain ⟨t, ⟨d, hd⟩, within⟩ := exists_within_advice R.fast twoMessages_isPolyTime R.short
  refine hides d p R (.of_le breaks fun κ _ => (integral_randomH_of_short _ fun H => ?_).le)
  rw [candidate_isCorrect π j κ, add_zero]
  refine congrArg (· - 1 / 2) (Law.pr_congr _ fun e => Eq.congr_left ?_)
  refine ((within κ _ _ (by simpa [OT.view] using R.short κ) (OT.allows_view _ p e)).mono (hd κ)).run_congr ?_
  rintro (x | x) short
  exacts [callOrHash_of_short _ H x ((codeLength_le_inl x).trans short), rfl]

/-- However the candidates are divided, one of the parties breaks the combined protocol without being of any help
against the candidates of the other. -/
theorem exists_useless_attack_overH (owner : Fin m → Party) {C : Construction (Call m ⊕ Bitstring)}
    (fast : C.IsPolyTime) : ∃ (π : Oracles m) (p : Party) (Z : HashAdversary),
      BrokenOverH (fun H => C.run (callOrHash (candidate π) H)) p Z.run ∧
      ∀ j ∈ brokenOverH (candidate π) Z, owner j = p := by
  obtain ⟨t, ht, bounded⟩ := fast.bounded
  obtain ⟨A, q, hq, few, succeeds⟩ := attack_often_succeeds owner (K := fun κ => Short (t κ)) ht fun κ =>
    (bounded κ).fewQueries (computes_callOrHash _ (t κ))
  choose Z run steps using fun p => exists_hashAdversary ht hq fun v => few v.κ p v
  have secure (j : Fin m) := not_brokenOverH (mayInvert := (owner · = (owner j).other)) (j := j)
    (owner j).other_ne.symm hq (steps _)
  obtain ⟨π, ⟨p, often⟩, secure⟩ := (succeeds.and_eventually (ae_all_iff.2 secure)).exists
  refine ⟨π, p, Z p π, NonNegligible.of_frequently (δ := 1 / 5) (by norm_num) (often.mono fun κ wins => ?_),
    fun j hj => ?_⟩
  · refine wins.trans (integral_randomH_of_short _ fun H => ?_).ge
    simp only [(bounded κ).run_of_short (candidate π) H, funext (run p π H)]
    cases p <;> rfl
  · obtain rfl | rfl := (owner j).eq_or_eq_other p
    exacts [rfl, (secure j hj).elim]

/-- **Remark 7.2.** -/
theorem no_combiner_with_random_oracle : NoCombinerWithRandomOracle := by
  rintro m 𝒜 ℬ h𝒜 hℬ cover ⟨C, fast, secure⟩
  obtain ⟨owner, tolerated⟩ := cover.exists_owner h𝒜 hℬ
  obtain ⟨π, p, Z, breaks, owned⟩ := exists_useless_attack_overH owner fast
  obtain ⟨alice, bob⟩ := secure (candidate π) (candidate_isCorrect π) Z
  cases p
  · exact alice breaks ((tolerated _).1 owned)
  · exact bob breaks ((tolerated _).2 owned)

end OTCombiners
