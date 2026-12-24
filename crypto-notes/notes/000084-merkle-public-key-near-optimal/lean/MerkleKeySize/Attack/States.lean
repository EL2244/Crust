import MerkleKeySize.Definitions
import MerkleKeySize.Background.Surprise
import MerkleKeySize.Background.Averages

/-!
# What Eve knows (Section 4.1)

Both attackers record the answers of the oracle, and wait until their last step to read the ciphertext. Until then, all
that Eve knows is her *state*: the public key and her record. The states form a Markov chain, with one step for each
algorithm that she runs.

`σ.value n` is the success probability of the best attacker that has reached `σ` and has `n` queries left. An attack is
analyzed by bounding it from below, and `ex_next_value_le` and `breakable_start` put the attacker together from its steps.
-/

noncomputable section

theorem MerkleKeySize.Agree.eq_some_getD {Key : Type} {k k' : Option Key} (default : Key) (h : Agree k k') :
    k = some (k'.getD default) := by
  obtain ⟨defined, rfl⟩ := h
  cases k <;> simp_all

namespace MerkleKeySize.KEM
open Cryptography Record
open scoped Classical

variable {PK CT Key α : Type} (E : KEM PK CT Key)

/-- What is hidden from Eve: Alice's coins and the oracle. -/
abbrev World : Type := E.AliceCoins × E.Oracle

def publicKey (w : E.World) : PK := ((E.gen w.1).run w.2).1

/-- Alice's output on the ciphertext `ct`. -/
def decapsulate (w : E.World) (ct : CT) : Option Key := (E.dec ((E.gen w.1).run w.2).2 ct).run w.2

/-- A public key and a record that can occur together. -/
@[ext] structure State where
  pk : PK
  record : Record E.Point E.Value
  possible : ∃ w, E.publicKey w = pk ∧ record.Fits w.2

/-- Eve's first state: an honest public key, and an empty record. -/
def start : Law E.State := law fun w : E.World => ⟨E.publicKey w, .empty, w, rfl, fits_empty⟩

variable {E}

namespace State
variable (σ : E.State) {w : E.World}

/-- The distribution `P_σ` of the world, given the state. -/
def posterior : Law E.World := (unif E.World).cond fun w => E.publicKey w = σ.pk ∧ σ.record.Fits w.2

/-- The distribution `π_σ` of Alice's coins, given the state. -/
def coins : Law E.AliceCoins := σ.posterior.map Prod.fst

/-- With the coins `r`, the oracle `O` leads to the public key that Eve has seen. -/
def Yields (r : E.AliceCoins) (O : E.Oracle) : Prop := E.publicKey (r, O) = σ.pk

theorem pr_pos : 0 < (unif E.World).pr fun w => E.publicKey w = σ.pk ∧ σ.record.Fits w.2 := pr_unif_pos σ.possible

theorem mem_support_posterior : w ∈ σ.posterior.support ↔ E.publicKey w = σ.pk ∧ σ.record.Fits w.2 := by
  simp [posterior, Law.mem_support_cond σ.pr_pos]

theorem pr_yields_pos {r : E.AliceCoins} (h : r ∈ σ.coins.support) : 0 < σ.record.oracles.pr (σ.Yields r) := by
  obtain ⟨w, hw, rfl⟩ := Law.mem_support_map.1 h
  obtain ⟨key, fits⟩ := σ.mem_support_posterior.1 hw
  exact Law.pr_pos_iff.2 ⟨w.2, mem_support_oracles.2 fits, key⟩

/-- Given the state and Alice's coins, the oracle is fresh outside the record, except that it yields the public key. -/
theorem ex_posterior (φ : E.World → ℝ) :
    σ.posterior.ex φ = σ.coins.ex fun r => (σ.record.oracles.cond (σ.Yields r)).ex fun O => φ (r, O) := by
  refine (σ.posterior.ex_ex_cond Prod.fst fun r w => φ (r, w.2)).symm.trans (σ.posterior.ex_congr_support fun w hw => ?_)
  obtain ⟨key, fits⟩ := σ.mem_support_posterior.1 hw
  have pos : 0 < (unif E.Oracle).pr fun O => σ.record.Fits O ∧ σ.Yields w.1 O := pr_unif_pos ⟨w.2, fits, key⟩
  have fiber : σ.posterior.cond (·.1 = w.1) =
      ((unif E.AliceCoins).cond (· = w.1)).prod (σ.record.oracles.cond (σ.Yields w.1)) := by
    rw [posterior, Law.cond_cond (pr_unif_pos ⟨w, ⟨key, fits⟩, Eq.refl w.1⟩), oracles, Law.cond_cond pos,
      ← Law.prod_cond (E := (· = w.1)) (pr_unif_pos ⟨w.1, rfl⟩) pos, unif_prod_unif]
    exact congrArg _ (funext fun ⟨r, O⟩ => by grind [Yields])
  simp only [Law.ex_pure, fiber, Law.ex_prod, Law.ex_const]

/-- The state after Eve has run `A` in the world `w`. -/
def after (A : QueryAlg E.Point E.Value α) (w : E.World) : E.State :=
  ⟨E.publicKey w, σ.record.add A w.2, w, rfl, fits_add_self⟩

/-- The next state, when Eve runs the randomized algorithm `Z` on fresh coins and records its queries. -/
def next (Z : Law (QueryAlg E.Point E.Value α)) : Law E.State := Z.bind fun A => σ.posterior.map (σ.after A)

/-- Conditioning on the view of `A` turns `P_σ` into the posterior of the next state. -/
theorem posterior_after (A : QueryAlg E.Point E.Value α) (hw : w ∈ σ.posterior.support) :
    (σ.after A w).posterior = σ.posterior.cond fun w' => σ.record.add A w'.2 = σ.record.add A w.2 := by
  obtain ⟨key, fits⟩ := σ.mem_support_posterior.1 hw
  rw [posterior, posterior, Law.cond_cond (pr_unif_pos ⟨w, ⟨key, fits⟩, by rfl⟩)]
  simp only [after, key, and_assoc, add_eq_add_iff fits]

/-- So a mean under the next posterior can be computed in the present one. -/
theorem ex_next_posterior (Z : Law (QueryAlg E.Point E.Value α)) (φ : PK → Record E.Point E.Value → E.World → ℝ) :
    ((σ.next Z).ex fun σ' => σ'.posterior.ex (φ σ'.pk σ'.record)) =
      Z.ex fun A => σ.posterior.ex fun w => φ σ.pk (σ.record.add A w.2) w := by
  refine Z.ex_congr fun A => ?_
  rw [← σ.posterior.ex_ex_cond (fun w => σ.record.add A w.2) (φ σ.pk), Law.ex_map, Law.ex_map]
  refine Law.ex_congr_support _ fun w hw => ?_
  rw [σ.posterior_after A hw, ← (σ.mem_support_posterior.1 hw).1]
  rfl

/-- A run of Bob, which Eve can make herself. -/
def encryption : Law (QueryAlg E.Point E.Value (CT × Option Key)) := law (E.enc σ.pk)

theorem encryption_queries {W : ℕ} (hW : E.QueriesAtMost W) : ∀ A ∈ σ.encryption.support, ∀ O, (A.asked O).length ≤ W := by
  intro A hA O
  obtain ⟨ω, rfl⟩ := mem_support_law.1 hA
  exact hW.bob O σ.pk ω

/-- The probability, given the state, of an event about the world and Bob's output. -/
def chance (event : E.World → CT × Option Key → Prop) : ℝ :=
  σ.posterior.ex fun w => (unif E.BobCoins).pr fun ω => event w ((E.enc σ.pk ω).run w.2)

/-- The probability that the parties agree, given the state. -/
def agreement : ℝ := σ.chance fun w bob => Agree bob.2 (E.decapsulate w bob.1)

/-- The probability that `Eve` finds the shared key, given the state. -/
def success (Eve : CT → QueryAlg E.Point E.Value Key) : ℝ := σ.chance fun w bob => bob.2 = some ((Eve bob.1).run w.2)

/-- The best that Eve can do from this state with `n` more queries. -/
def value (n : ℕ) : ℝ := sSup (σ.success '' {Eve | ∀ ct, (Eve ct).AtMost n})

variable [Nonempty Key]

theorem isGreatest_value (n : ℕ) : IsGreatest (σ.success '' {Eve | ∀ ct, (Eve ct).AtMost n}) (σ.value n) := by
  have finite : (σ.success '' {Eve | ∀ ct, (Eve ct).AtMost n}).Finite :=
    (Set.finite_range fun wins : E.World → E.BobCoins → Prop => σ.posterior.ex fun w => (unif _).pr (wins w)).subset
      fun _ ⟨_, _, e⟩ => ⟨_, e⟩
  exact ⟨Set.Nonempty.csSup_mem ⟨_, fun _ => .ret (Classical.arbitrary Key), fun _ => QueryAlg.atMost_ret _, rfl⟩ finite,
    fun _ => le_csSup finite.bddAbove⟩

theorem exists_best (n : ℕ) (pk : PK) (L : Record E.Point E.Value) : ∃ Eve : CT → QueryAlg E.Point E.Value Key,
    (∀ ct, (Eve ct).AtMost n) ∧ ∀ h, success ⟨pk, L, h⟩ Eve = value ⟨pk, L, h⟩ n := by
  by_cases h : ∃ w, E.publicKey w = pk ∧ L.Fits w.2
  · exact (isGreatest_value ⟨pk, L, h⟩ n).1.imp fun _ e => ⟨e.1, fun _ => e.2⟩
  · exact ⟨fun _ => .ret (Classical.arbitrary Key), fun _ => QueryAlg.atMost_ret _, fun h' => absurd h' h⟩

theorem success_le_value {n : ℕ} {Eve : CT → QueryAlg E.Point E.Value Key} (h : ∀ ct O, ((Eve ct).asked O).length ≤ n) :
    σ.success Eve ≤ σ.value n := by
  choose Eve' bounded same using fun ct => HasQueries.of_length_le (h ct)
  exact (σ.isGreatest_value n).2 ⟨Eve', bounded, by simp only [success, same]⟩

theorem value_mono {m n : ℕ} (h : m ≤ n) : σ.value m ≤ σ.value n :=
  have ⟨Eve, bounded, e⟩ := (σ.isGreatest_value m).1
  (σ.isGreatest_value n).2 ⟨Eve, fun ct => (bounded ct).mono h, e⟩

theorem value_nonneg (n : ℕ) : 0 ≤ σ.value n :=
  have ⟨_, _, e⟩ := (σ.isGreatest_value n).1
  e ▸ Law.ex_nonneg _ _ fun _ => Law.pr_nonneg ..

theorem value_le_one (n : ℕ) : σ.value n ≤ 1 :=
  have ⟨_, _, e⟩ := (σ.isGreatest_value n).1
  e ▸ Law.ex_le_const _ fun _ => Law.pr_le_one ..

/-- Eve can run `Z`, and then go on in the best way for the state that she has reached. -/
theorem ex_next_value_le {Z : Law (QueryAlg E.Point E.Value α)} {m : ℕ} (h : ∀ A ∈ Z.support, ∀ O, (A.asked O).length ≤ m)
    (n : ℕ) : (σ.next Z).ex (·.value n) ≤ σ.value (m + n) := by
  choose best bounded optimal using exists_best (E := E) n
  rw [Law.ex_congr _ fun σ' : E.State => (optimal σ'.pk σ'.record σ'.possible).symm]
  refine (σ.ex_next_posterior Z fun pk L w => (unif E.BobCoins).pr fun ω =>
    ((E.enc pk ω).run w.2).2 = some ((best pk L ((E.enc pk ω).run w.2).1).run w.2)).trans_le
      (Law.ex_le_const_support _ fun A hA => ?_)
  refine le_of_eq_of_le ?_ (σ.success_le_value (Eve := fun ct => (σ.record.recording A).bind (best σ.pk · ct)) fun ct O => ?_)
  · refine Law.ex_congr_support _ fun w hw => ?_
    simp only [QueryAlg.run_bind, run_recording (σ.mem_support_posterior.1 hw).2]
  · rw [QueryAlg.asked_bind, List.length_append, asked_recording]
    exact Nat.add_le_add (h A hA O) ((bounded _ _ ct).length_le O)

end State

theorem ex_start_posterior (φ : PK → Record E.Point E.Value → E.World → ℝ) :
    (E.start.ex fun σ => σ.posterior.ex (φ σ.pk σ.record)) = (unif E.World).ex fun w => φ (E.publicKey w) .empty w := by
  rw [← (unif E.World).ex_ex_cond E.publicKey (φ · .empty)]
  simp only [start, ex_law, State.posterior, fits_empty, and_true, Law.ex_map]

theorem ex_start_chance (event : PK → E.World → CT × Option Key → Prop) :
    (E.start.ex fun σ => σ.chance (event σ.pk)) = (unif E.Oracle).ex fun O => (unif E.AliceCoins).ex fun r =>
      (unif E.BobCoins).pr fun ω => event (E.publicKey (r, O)) (r, O) ((E.enc (E.publicKey (r, O)) ω).run O) :=
  (ex_start_posterior fun pk _ w => (unif E.BobCoins).pr fun ω => event pk w ((E.enc pk ω).run w.2)).trans
    (by rw [← unif_prod_unif, Law.ex_prod'])

theorem ex_start_agreement : E.start.ex State.agreement = E.agreement :=
  ex_start_chance fun _ w bob => Agree bob.2 (E.decapsulate w bob.1)

/-- Eve's queries do not change how often the parties agree. -/
theorem State.ex_next_agreement (σ : E.State) (Z : Law (QueryAlg E.Point E.Value α)) :
    (σ.next Z).ex State.agreement = σ.agreement :=
  (σ.ex_next_posterior Z fun pk _ w => (unif E.BobCoins).pr fun ω =>
    Agree ((E.enc pk ω).run w.2).2 (E.decapsulate w ((E.enc pk ω).run w.2).1)).trans (Z.ex_const _)

variable [Nonempty Key]

/-- Running `j` algorithms of `m` queries each takes `j m` queries. -/
theorem ex_steps_value_le (D : Law E.State) {Z : E.State → Law (QueryAlg E.Point E.Value α)} {m : ℕ}
    (h : ∀ σ, ∀ A ∈ (Z σ).support, ∀ O, (A.asked O).length ≤ m) (j n : ℕ) :
    (D.steps (fun σ => σ.next (Z σ)) j).ex (·.value n) ≤ D.ex (·.value (j * m + n)) := by
  induction j generalizing n with
  | zero => simp
  | succ j ih =>
    rw [Nat.succ_mul, add_assoc]
    exact (Law.ex_mono _ fun σ : E.State => σ.ex_next_value_le (h σ) n).trans (ih (m + n))

/-- The value of the first state is attained by an attacker in the sense of Definition 3.2. -/
theorem breakable_start (T : ℕ) : E.Breakable T (E.start.ex (·.value T)) := by
  choose best bounded optimal using fun pk => State.exists_best (E := E) T pk .empty
  refine ⟨best, bounded, le_of_eq (Eq.trans ?_ (ex_start_chance fun pk w bob => bob.2 = some ((best pk bob.1).run w.2)))⟩
  exact (unif E.World).ex_congr fun w => (optimal _ _).symm

omit [Nonempty Key] in
theorem Breakable.mono {T T' : ℕ} {p p' : ℝ} (h : E.Breakable T p) (hT : T ≤ T') (hp : p' ≤ p) : E.Breakable T' p' :=
  h.imp fun _ h => ⟨fun pk ct => (h.1 pk ct).mono hT, hp.trans h.2⟩

theorem HasSecurity.ex_start_value_le [Fintype Key] {bits : ℝ} (secure : E.HasSecurity bits) {T : ℕ} (pos : 1 ≤ T) :
    E.start.ex (·.value T) ≤ T / 2 ^ bits + 1 / Fintype.card Key :=
  have ⟨Eve, bounded, wins⟩ := E.breakable_start T
  wins.trans (secure T Eve pos bounded)

end MerkleKeySize.KEM
