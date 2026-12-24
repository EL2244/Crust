import ConcreteGap.Protocol.Sampling
import ConcreteGap.Protocol.Transcript
import ConcreteGap.Chain.Security
import Shared.Complexity.Circuit.Boolean

/-!
# The protocol is secure against circuits that take turns

The stages extract, exclude little and sample little. So the last seed looks uniform to a circuit that takes turns, if the
transcript is uniform, and the real transcript nearly is.
-/

noncomputable section
namespace ConcreteGap.Parameters
open Complexity Finset Layout SeedChain

variable (p : Parameters)

/-- No seed may be more than `1 + 2 ^ -tolerance` times as likely as it should be. Only the key has to be really uniform. -/
def tolerance (j : ℕ) : ℕ := if j + 1 < p.K then 5 else 46

/-- Stage `j` has the error `ε` when `E` bits stay hidden. These bits pay for a sample that holds `ν χ` bits of entropy on
average, for the `loss` of the code in each row, for `Δ` excluded bits above the mean, and for the sample of the next stage.
In the paper's notation, `E` is `H + 60 + Δ + s`. -/
def StageNeeds (j : ℕ) (E ε : ℝ) : Prop :=
  ∃ (ν χ : ℚ) (loss Δ : ℝ), 0 < χ ∧ 0 ≤ Δ ∧
    ShowsEntropy (p.code.symbol (lam := p.lam) (a := p.a)) (p.hullSize (p.word j) j) χ loss ∧
    19 * ∑ k ∈ range p.K, p.buckets k * (p.spoils j k * (p.lam * p.code.blockLength) : ℝ) ^ 2 ≤ Δ ^ 2 ∧
    ν * χ * 2 ^ p.talkLength j + loss * (p.columns * 2 ^ p.a) + 180 + Δ +
      p.sampleBound (j + 1) * (p.lam * p.code.blockLength) ≤ E ∧
    stageError (p.stage j).hash (p.stage j).θ ν χ ((p.stage j).hash.threshold (p.seedLength (j + 1)) (p.tolerance j)) +
      p.overflowError j + p.overflowError (j + 1) + 1 / 2 ^ 53 ≤ ε

/-- The conditions on the parameters. Stage `j` needs `E j` hidden bits, and all errors add up to `2⁻⁴⁰`. -/
structure Needs (E : ℕ → ℝ) : Prop where
  valid : p.Valid
  positive : 0 < p.K ∧ 0 < p.columns ∧ 0 < p.lam
  masks : ∀ j < p.K, p.MasksFit j
  hash : ∀ j < p.K, p.HashFits j
  stages : ∃ ε : ℕ → ℝ, (∀ j < p.K, p.StageNeeds j (E j) (ε j)) ∧
    33 / 32 * (1 / 2 ^ 46 + ∑ j ∈ range p.K, ε j) + 2 * (#p.allBuckets * (p.a / 2 ^ p.W)) ≤ 1 / 2 ^ 40

variable {p} {E : ℕ → ℝ}

/-- Each stage extracts, excludes little and samples little, which is all that the induction over the stages asks. -/
theorem Needs.stageWorks (needs : p.Needs E) {j : ℕ} (hj : j < p.K) {ε : ℝ} (stage : p.StageNeeds j (E j) ε) :
    StageWorks p.chain j (1 / 2 ^ p.tolerance j) (p.excludedShare j) (E j) ε := by
  classical
  obtain ⟨ν, χ, loss, Δ, χ0, Δ0, shows, deviation, entropy, error⟩ := stage
  refine ⟨_, Δ, p.sampleBound (j + 1) * (p.lam * p.code.blockLength), _, 1 / 2 ^ 54, p.overflowError (j + 1), ?_, ?_,
    extracts (ν := ν) needs.valid hj (needs.masks j hj) (needs.hash j hj) χ0 shows _, fun σ t J => ?_, fun m => ?_⟩
  · linarith
  · linarith
  · have : Nonempty (Fin p.lam × Fin p.code.blockLength) := ⟨⟨0, needs.positive.2.2⟩, ⟨0, Nat.succ_pos _⟩⟩
    refine le_of_eq_of_le ?_ (needs.valid.pr_many_excluded hj needs.positive.2.1 J Δ0 (by simpa using deviation))
    refine .trans (Law.pr_congr _ fun m => iff_of_eq ?_) (pr_unif_comp (law_bijective (unmasked_bijective σ t)) _)
    congr 3
    ext i
    simp only [mem_inter, mem_filter, mem_univ, true_and]
    exact and_congr_right' (excluded_congr (fun k hk => state_eq hk) _ _)
  · refine (Law.pr_mono _ (E' := fun π => j + 1 < p.K ∧ p.Overflows m (j + 1) π) fun π many => ?_).trans ?_
    · by_contra fine
      exact not_le.2 many (by exact_mod_cast card_sampled_le (not_and.1 fine))
    · by_cases next : j + 1 < p.K
      · exact (Law.pr_mono _ fun _ h => h.2).trans ((needs.masks _ next).pr_overflows_le next m)
      · simp [next, overflowError]

variable (p) in
/-- Every circuit with at most `S` gates leaves the stages the entropy that they need. -/
abbrev Resists (S : ℕ) (E : ℕ → ℝ) : Prop :=
  SmallCircuitsTakeTurns S (p.seedLength 0) p.q p.K (fun j => p.excludedShare j) E

variable {S : ℕ}

/-- For a uniform transcript, a small circuit answers `y k` to the key `k` nearly as often as to a uniform string. -/
theorem Needs.ideal (needs : p.Needs E) (turns : p.Resists S E) {eve : p.Transcript × (Fin 128 → F2) → F2}
    (small : HasCirc eve S) (y : (Fin 128 → F2) → F2) :
    ((unif _).prod (unif _)).pr (fun w => eve w = y w.2) + 2 * (#p.allBuckets * (p.a / 2 ^ p.W)) ≤
      (unif _).pr (fun τ => eve (τ, p.keyOf τ) = y (p.keyOf τ)) + 1 / 2 ^ 40 := by
  classical
  obtain ⟨ε, stages, total⟩ := needs.stages
  obtain ⟨I, g, hidden, takes⟩ := turns (Fin (p.samplerLength 0) ⊕ Fin (p.hashLength 0) ⊕ Fin (p.samplerLength 1)) p.Bit
    ((Σ v : p.visits, Fin (p.talkLength v.1.1)) ⊕ Fin 128) (by simp [seedLength]) (by simp [q])
    (fun x => eve (((fun i => x.1 (.inl i), fun i => x.1 (.inr (.inl i)), fun i => x.1 (.inr (.inr i))), x.2.1,
      fun v i => x.2.2 (.inl ⟨v, i⟩)), fun i => x.2.2 (.inr i)))
    (small.comp_proj (by fun_prop))
  let key (k : p.Seed p.K) : Fin 128 → F2 := fun i => pad k.1 i
  have uniform : law key = unif _ := by
    have length : p.samplerLength p.K = 128 := by simp [samplerLength]
    refine (law_fst fun (x : Fin (p.samplerLength p.K) → F2) (i : Fin 128) => pad x i).trans ?_
    rw [length]
    simp only [pad_val, law_id]
  have secure := secure_of_turns (c := p.chain) (ι := 1 / 2 ^ 5) (ι' := 1 / 2 ^ 46) needs.positive.1 hasStages
    (by positivity) (by positivity)
    (fun j hj => by simpa only [tolerance, apply_ite fun n : ℕ => (1 / 2 ^ n : ℝ)] using needs.stageWorks hj (stages j hj))
    hidden (A := fun m k σ t => eve ((σ, t, m), key k))
    (fun m k => by
      obtain ⟨gift, h⟩ := takes (Sum.elim (fun i => m i.1 i.2) (key k))
      let bits (σ : p.Seed 0) := Sum.elim σ.1 (Sum.elim σ.2.1 σ.2.2)
      exact ⟨fun j σ => gift j (bits σ), fun j hj σ => h.short j hj _, fun _ _ => h.first _ _,
        fun j hj σ => h.rectangle j hj _, fun σ => h.answer (bits σ)⟩) fun k => y (key k)
  have reorder (f : p.Transcript → ℝ) : (unif _).ex f = (unif _).ex fun m => mean fun σ t => f (σ, t, m) := by
    rw [ex_unif_pair, Law.ex_congr _ fun σ => (ex_unif_pair _).trans (Law.ex_comm _ _ _), Law.ex_comm]
  rw [Law.pr_prod, reorder, Law.pr_eq (unif p.Transcript), reorder]
  simp only [← pr_unif_comp uniform]
  refine (add_le_add secure le_rfl).trans ((add_assoc ..).trans_le (add_le_add (by unfold keyOf; convert le_rfl) (by linarith)))

/-- **Security.** If `P` implements the protocol, its key is hidden from every circuit that leaves the stages their entropy. -/
theorem ImplementedBy.secure {P : Protocol 128} (implements : p.ImplementedBy P) (needs : p.Needs E)
    (turns : p.Resists S E) : P.Unpredictable S (1 / 2 ^ 40) ∧ P.Indistinguishable S (1 / 2 ^ 40) := by
  obtain ⟨coins, shown, uniform, wires, runs⟩ := implements
  have real {eve : (P.PublicNode → F2) × (Fin 128 → F2) → F2} (small : HasCirc eve S) (y : (Fin 128 → F2) → F2) :
      ((unif _).prod (unif _)).pr (fun w => eve (P.transcript w.1, w.2) = y w.2) ≤
        (unif _).pr (fun r => eve (P.transcript r, P.key alice r) = y (P.key alice r)) + 1 / 2 ^ 40 := by
    have ideal := needs.ideal turns (small.comp ((wires.comp_proj IsProj.id.fst).prodMk (IsProj.id.snd.hasCirc (s := 0)))) y
    have close := close_transcript needs.valid
    rw [← law_comp uniform] at close
    have with_key := close.symm.pr_le fun τ => eve (shown τ, p.keyOf τ) = y (p.keyOf τ)
    have with_string := (close.prod (.refl (unif (Fin 128 → F2)))).pr_le fun w => eve (shown w.1, w.2) = y w.2
    have transcript (x) : P.transcript x = shown (p.transcriptOf (coins x)) := (runs x _ (isConversationOf_conversation _)).1
    have key (x) : P.key alice x = p.keyOf (p.transcriptOf (coins x)) :=
      ((runs x _ (isConversationOf_conversation _)).2 _).trans (keyOf_masked _).symm
    simp only [Law.pr_prod, ex_law, pr_law, transcript, key] at ideal with_key with_string ⊢
    linarith
  have other (x y : F2) : x = y + 1 ↔ ¬x = y := by revert x y; decide
  refine ⟨fun eve small i => ?_, fun eve small => ?_⟩
  · have wrong := real (small.comp_proj IsProj.id.fst) fun k => k i + 1
    have half (x : F2) : (unif (Fin 128 → F2)).pr (fun k => x = k i) = 1 / 2 := by
      simpa [eq_comm] using pr_eq_of_unif (law_apply (K := fun _ : Fin 128 => F2) i) x
    simp only [other, Law.pr_not, Law.pr_prod, half, Law.ex_const] at wrong
    linarith
  · have accepts := real small fun _ => 1
    have rejects := real small fun _ => 1 + 1
    simp only [other, Law.pr_not] at rejects
    exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

/-- If `P` implements the protocol, it never fails. -/
theorem ImplementedBy.keysAgree {P : Protocol 128} (implements : p.ImplementedBy P) : P.KeysAgree := fun x => by
  obtain ⟨coins, shown, -, -, runs⟩ := implements
  simp only [(runs x _ (isConversationOf_conversation _)).2]

end ConcreteGap.Parameters
