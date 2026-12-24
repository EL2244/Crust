import EKEX.Program.Transmission
import Shared.Probability.Part

/-! # From a dialogue and an encoding to an implementation

Each party cuts its coins into tapes for eight batches. A batch is stopped just when its messages do not fit the encoding.
The dialogue may `spell` the messages in other bits than the protocol does, so that each bit has one sender. -/

noncomputable section
namespace EKEX.Program
open Complexity
set_option exponentiation.threshold 2000
variable {Ω Ω' C M α β : Type} [Bits C] [Bits M] [Bits α] [Bits β] {P : Protocol} {turn : Idx M → ℕ} {turns L now s t : ℕ}

theorem error_small (small : s ≤ 2 ^ 100) : (s / 2 ^ 2000 : ℝ) ≤ 1 / 2 ^ 300 := (error_mono small).trans (by norm_num)

/-- A party has enough coins for any sampler, and it takes a thousand of them from each block. -/
theorem exists_tape {ν : Law C} (h : Samples (fun _ : Unit => ν) s) (small : s ≤ 2 ^ 100) :
    ∃ tape : Coins → C, HasCirc tape s ∧ Close (1 / 2 ^ 300) (law tape) ν ∧
      ∃ counters : Finset (Fin 574 → Bool), counters.card ≤ s / 1024 + 1 ∧ ∀ c c', (∀ k ∈ counters, c k = c' k) → tape c = tape c' := by
  obtain ⟨r, few, f, circuit, close⟩ := h
  obtain ⟨place⟩ : Nonempty (Fin r ↪ Fin (s / 1024 + 1) × Fin 1088) := Function.Embedding.nonempty_of_card_le <| by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]; omega
  obtain ⟨counter⟩ : Nonempty (Fin (s / 1024 + 1) ↪ (Fin 574 → Bool)) := Function.Embedding.nonempty_of_card_le <| by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin]; omega
  have fair {X Y : Type} [Finite X] [Finite Y] (e : Fin r ↪ X × Y) : (law fun (c : X → Y → Bool) i => c (e i).1 (e i).2) = unif _ :=
    (law_equiv (Equiv.curry X Y Bool).symm fun c i => c (e i)).trans (law_restrict e.injective)
  let e := place.trans (counter.prodMap (.refl _))
  exact ⟨fun c => f ((), fun i => c (e i).1 (e i).2),
    circuit.comp_proj ((IsProj.const ()).prodMk (.pi fun i => (IsProj.apply (e i).2).comp (.apply (e i).1))),
    (congrArg (Close _ · _) (law_comp (fair e) fun c => f ((), c))).mpr ((close ()).mono (error_small small)),
    Finset.univ.map counter, by simp, fun c c' same => congrArg (fun x => f ((), x)) (funext fun i =>
      congrFun (same _ (Finset.mem_map_of_mem counter (Finset.mem_univ (place i).1))) _)⟩

/-- A party first computes its tape from its `own` coins. -/
theorem _root_.EKEX.ComputedFrom.with_tape {coins : Ω → C} {heard : Ω → α} {f : Ω → β}
    (h : ComputedFrom (s + 2 ^ 88) (fun ω => (coins ω, heard ω)) f) (large : 2 ^ 86 ≤ s) {tape : Coins → C} (cheap : HasCirc tape (8 * s + 2 ^ 40))
    (e : Ω' → Ω) (own : Ω' → Coins) (same : ∀ ω, tape (own ω) = coins (e ω)) :
    ComputedFrom (16 * s) (fun ω => (own ω, heard (e ω))) fun ω => f (e ω) :=
  have ⟨g, circuit, right⟩ := h
  ⟨_, (Circuit.after circuit _ (Circuit.pair (Circuit.after cheap _ Circuit.fst) Circuit.snd)).mono (by linarith),
    fun ω => (congrArg (fun c => g (c, _)) (same ω)).trans (right (e ω))⟩

namespace Channel
variable (E : Channel turn turns L) (spell : P.Messages ≃ M)

open Classical in
def outcome (B : Batch P.Messages P.runs) : Outcome P L :=
  if E.Understood (wiresOf (spell B.messages)) turns then .completed B else .stopped (E.signal (wiresOf (spell B.messages)))

/-- The implementation in which the coins determine these batches and salts. -/
@[reducible] def implementation (batches : Coins × Coins → Fin 8 → Batch P.Messages P.runs) (salts : Coins → Fin 8 → Salt) :
    Implementation P where
  length := L
  encode m := E.write (wiresOf (spell m))
  play coins := (fun l => E.outcome spell (batches coins l), salts coins.2)
  first _ strings := Classical.epsilon (· ∈ strings)
  first_mem _ _ h := Classical.epsilon_spec h

variable {batches : Coins × Coins → Fin 8 → Batch P.Messages P.runs} {salts : Coins → Fin 8 → Salt}

theorem sent_outcome (B : Batch P.Messages P.runs) :
    (E.implementation spell batches salts).sent (E.outcome spell B) = E.signal (wiresOf (spell B.messages)) := by
  unfold outcome
  split_ifs with h
  exacts [funext fun j => (ite_eq_left (h.mono (E.slot j).2)).symm, rfl]

theorem read_completed (ends : ∀ i, turn i < turns) {B B' : Batch P.Messages P.runs} (h : E.outcome spell B' = .completed B) :
    E.read (E.write (wiresOf (spell B.messages))) = wiresOf (spell B.messages) := by
  unfold outcome at h
  split_ifs at h with understood
  exact Outcome.completed.inj h ▸ funext fun i => understood i (ends i)

theorem admissible (small : L ≤ 2 ^ 60) (efficient : HasCirc (fun m => E.write (wiresOf (spell m))) (2 ^ 86))
    (usual : (P.batch.pr fun B => ¬E.Understood (wiresOf (spell B.messages)) turns) ≤ 1 / 2 ^ 80)
    (close : Close (1 / 2 ^ 256) (law fun coins => (batches coins, salts coins.2)) ((P.batch.iid (Fin 8)).prod (unif _))) :
    (E.implementation spell batches salts).Admissible := by
  refine ⟨small, efficient, (P.batch.iid (Fin 8)).map fun B => (fun l => E.outcome spell (B l), B),
    ?_, (Law.map_map ..).trans (Law.map_id _), fun x mem l B same => ?_, ?_⟩
  · refine (congrArg₂ (Close _) (law_map ..) (Law.ext' fun φ => ?_)).mp (close.map fun x => (fun l => E.outcome spell (x.1 l), x.2))
    simp -implicitDefEqProofs only [Law.ex_map, Law.ex_prod]
  · obtain ⟨all, -, rfl⟩ := Law.mem_support_map.1 mem
    dsimp only [outcome] at same
    split_ifs at same
    exact Outcome.completed.inj same
  · rw [Law.pr_map]
    refine lt_of_le_of_lt (le_trans (Law.pr_mono _ fun all ⟨l, _, stops⟩ => ?_) (Law.pr_exists_le_card_mul_const _ fun l =>
      (Law.pr_pi_apply (fun _ : Fin 8 => P.batch) l fun B => ¬E.Understood (wiresOf (spell B.messages)) turns).trans_le usual)) (by norm_num)
    exact ⟨l, fun understood => by cases (ite_eq_left understood).symm.trans stops⟩

/-- The batch with these messages and bits. The messages say at the places `kept` which runs were kept. -/
def batchOf (kept : Fin P.runs → Idx M) (x : M × (Fin P.runs → Bool) × (Fin P.runs → Bool)) : Batch P.Messages P.runs :=
  ⟨spell.symm x.1, wiresOf x.1 ∘ kept, x.2.1, x.2.2⟩

open Classical in
theorem batch_outcome {X : Type} (kept x) (f : Batch P.Messages P.runs → X) : (E.outcome spell (batchOf spell kept x)).batch.map f =
    if E.Understood (wiresOf x.1) turns then some (f (batchOf spell kept x)) else none := by
  rw [outcome, show spell (batchOf spell kept x).messages = x.1 from spell.apply_symm_apply _]
  split_ifs <;> rfl

variable (few : P.runs ≤ 2 ^ 10) (short : len M ≤ 2 ^ 60) (small : L ≤ 2 ^ 60) (ends : ∀ i, turn i < turns) (even : now % 2 = 0)
  (large : 2 ^ 86 ≤ s) (kept : Fin P.runs → Idx M)
include few short small ends even large

theorem twoParty {D : Type} [Bits D] {play : C × D → M × (Fin P.runs → Bool) × (Fin P.runs → Bool)}
    (alice : Party turn now Prod.fst (fun c => (play c).1) (fun c => (play c).2.1) s)
    (bob : Party turn (now + 1) Prod.snd (fun c => (play c).1) (fun c => (play c).2.2) s)
    {hers : Coins → Fin 8 → C} {his : Coins → (Fin 8 → D) × (Fin 8 → Salt)} (cheap : HasCirc hers (8 * s + 2 ^ 40))
    (cheap' : HasCirc his (8 * s + 2 ^ 40)) :
    (E.implementation spell (fun coins l => batchOf spell kept (play (hers coins.1 l, (his coins.2).1 l))) fun coins => (his coins).2).TwoParty
      turns (16 * s) := by
  refine ⟨E.slot, fun l => ?_⟩
  let tapes (coins : Coins × Coins) : C × D := (hers coins.1 l, (his coins.2).1 l)
  have her := Circuit.entry cheap l
  have him := Circuit.entry (Circuit.first cheap') l
  have spelled (x) : spell (batchOf spell kept x).messages = x.1 := spell.apply_symm_apply _
  simp only [sent_outcome, batch_outcome, spelled]
  refine ⟨fun t lt => ?_, ?_, ?_, _, (Circuit.entry (Circuit.second cheap') l).mono (by linarith), fun _ => rfl⟩
  · by_cases mine : t % 2 = 0 <;> simp only [mine, ite_true, ite_false]
    · exact (E.sends short small alice (by omega) lt.le).with_tape large her tapes Prod.fst fun _ => rfl
    · exact (E.sends short small bob (by omega) lt.le).with_tape large him tapes Prod.snd fun _ => rfl
  · exact (E.concludes small few alice kept ends).with_tape large her tapes Prod.fst fun _ => rfl
  · exact (E.concludes small few bob kept ends).with_tape large him tapes Prod.snd fun _ => rfl

/-- **Two parties who can hold the dialogue of a batch have an admissible program.** -/
theorem exists_twoParty_fewQueries (limit : s ≤ 2 ^ 96) (efficient : HasCirc (fun m => E.write (wiresOf (spell m))) (2 ^ 86))
    (usual : (P.batch.pr fun B => ¬E.Understood (wiresOf (spell B.messages)) turns) ≤ 1 / 2 ^ 80)
    (dialogue : Dialogue turn now (P.batch.map fun B => (spell B.messages, B.alice, B.bob)) s)
    (announced : ∀ B ∈ P.batch.support, wiresOf (spell B.messages) ∘ kept = B.kept) :
    ∃ I : Implementation P, I.Admissible ∧ I.TwoParty turns (16 * s) ∧ I.FewQueries ((8 * s + 2 ^ 40) / 1024 + 1) ∧ I.length = L ∧
      ∃ decode, HasCirc decode (2 ^ 86) ∧ ∀ coins l B, (I.play coins).1 l = .completed B → decode (I.encode B.messages) = wiresOf (spell B.messages) := by
  obtain ⟨C, D, _, _, a, b, play, ha, hb, close, alice, bob⟩ := dialogue.parties
  obtain ⟨hers, cheap, near, u, small₁, reads⟩ := exists_tape (ν := a.iid (Fin 8)) (s := 8 * s + 2 ^ 40) (by circuit) (by omega)
  obtain ⟨his, cheap', near', v, small₂, reads'⟩ :=
    exists_tape (ν := (b.iid (Fin 8)).prod (unif (Fin 8 → Salt))) (s := 8 * s + 2 ^ 40) (by circuit) (by omega)
  refine ⟨_, E.admissible spell small efficient usual ?_, E.twoParty spell few short small ends even large kept alice bob cheap cheap',
    ⟨u, v, small₁, small₂, fun c c' h h' => by simp only [reads _ _ h, reads' _ _ h']⟩, rfl, E.read, E.reads, fun _ _ _ => E.read_completed spell ends⟩
  have one : Close (1 / 2 ^ 300) ((a.prod b).map fun c => batchOf spell kept (play c)) P.batch := by
    refine (congrArg₂ (Close _) (Law.map_map ..) ?_).mp ((close.map (batchOf spell kept)).mono (error_small (by omega)))
    exact (Law.map_map ..).trans ((Law.map_congr_support _ fun B mem => by
      simp only [batchOf, announced B mem, spell.symm_apply_apply]).trans (Law.map_id _))
  have drawn := (near.prod near').map fun c => (fun l => batchOf spell kept (play (c.1 l, c.2.1 l)), c.2.2)
  refine (Close.trans ((congrArg₂ (Close _) ?_ (Law.ext' fun φ => ?_)).mp drawn) ((one.iid (Fin 8)).prod (.refl _))).mono (by norm_num)
  · rw [← law_pair, law_map]
  · simp -implicitDefEqProofs only [Law.iid, Law.pi_map, Law.pi_prod, Law.ex_map, Law.ex_prod]

theorem exists_twoParty (limit : s ≤ 2 ^ 96) (efficient : HasCirc (fun m => E.write (wiresOf (spell m))) (2 ^ 86))
    (usual : (P.batch.pr fun B => ¬E.Understood (wiresOf (spell B.messages)) turns) ≤ 1 / 2 ^ 80)
    (dialogue : Dialogue turn now (P.batch.map fun B => (spell B.messages, B.alice, B.bob)) s)
    (announced : ∀ B ∈ P.batch.support, wiresOf (spell B.messages) ∘ kept = B.kept) :
    ∃ I : Implementation P, I.Admissible ∧ I.TwoParty turns (16 * s) ∧ I.length = L ∧ ∃ decode, HasCirc decode (2 ^ 86) ∧
      ∀ coins l B, (I.play coins).1 l = .completed B → decode (I.encode B.messages) = wiresOf (spell B.messages) :=
  (E.exists_twoParty_fewQueries spell few short small ends even large kept limit efficient usual dialogue announced).imp
    fun _ h => ⟨h.1, h.2.1, h.2.2.2⟩

end Channel
end EKEX.Program
