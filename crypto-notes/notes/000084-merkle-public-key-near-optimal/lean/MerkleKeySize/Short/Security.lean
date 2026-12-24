import MerkleKeySize.Short.Table

/-!
# Security of the short-key scheme (the proof of Lemma 6.2)

We draw the ciphertext uniformly and program the oracle to match it. The key then appears only at the *key points*, so the
advantage is at most the probability of querying one (`advantage_le_of_keyPoint`). To query one is to guess a mask of the
last layer, and by `pr_guess_mask_le` this is unlikely unless something goes wrong on a uniformly random graph. What can go
wrong there is the paper's five events (`pr_keyPoint_le`).
-/

noncomputable section
namespace MerkleKeySize.Short
open Cryptography Finset Real

variable {P : Short} {Key α : Type}

/-! ## Programming the oracle -/

section
variable (O : P.Point → P.Value Key) (ct : P.Ciphertext Key)

/-- The oracle `O`, changed so that it holds the table `M`, and so that with the solutions `d` the puzzles of `ct` open to
the graph `g`. -/
def programmed (d : P.Edge → Fin P.D) (M : P.Table) (g : P.Graph) : P.Point → P.Value Key
  | .row j i => { O (.row j i) with bit := M j i }
  | .edge e x => if x = d e then { O (.edge e x) with tag := (ct.1 e).1, pad := (ct.1 e).2 - g e } else O (.edge e x)
  | .end x h => O (.end x h)

/-- The oracle `O`, changed at the key points so that `ct` decrypts to `K`. -/
def withKey [AddCommGroup Key] (φ : P.Masks) (K : Key) : P.Point → P.Value Key
  | .end x h => if h = φ (Fin.last _, x) then { O (.end x h) with string := ct.2 x - K } else O (.end x h)
  | point => O point

/-- The attacker queries a key point, in the game where these points are not programmed. -/
def AsksKeyPoint (A : P.Counts → QueryAlg P.Point (P.Value Key) α) (j : P.Row) (M : P.Table) (ω : P.Coins) : Prop :=
  ∃ x, .end x (ω.masks (Fin.last _, x)) ∈
    (A (counts (M j))).asked (programmed O ct ω.solutions M (ω.graph (counts (M j)) M))

end

section
variable [AddCommGroup Key]

/-- The oracle that holds the table `M`, and with which Bob sends `ct`. -/
def matching (j : P.Row) (ω : P.Coins) (K : Key) (O : P.Point → P.Value Key) (M : P.Table) (ct : P.Ciphertext Key) :
    P.Point → P.Value Key :=
  withKey (programmed O ct ω.solutions M (ω.graph (counts (M j)) M)) ct ω.masks K

theorem isPart_matching (j : P.Row) (ω : P.Coins) (K : Key) :
    IsPart (fun O => (table O, sealed ω (ω.graph (counts (table O j)) (table O)) K O)) fun O t => matching j ω K O t.1 t.2 where
  get_set O t := by
    have : table (matching j ω K O t.1 t.2) = t.1 := rfl
    rw [this]
    simp [sealed, matching, withKey, programmed]
  set_get O := funext fun
    | .row _ _ => rfl
    | .edge e x => by by_cases h : x = ω.solutions e <;> simp [sealed, matching, withKey, programmed, h]
    | .end x t => by by_cases h : t = ω.masks (Fin.last _, x) <;> simp [sealed, matching, withKey, programmed, h]
  set_set O _ _ := funext fun
    | .row _ _ => rfl
    | .edge e x => by by_cases h : x = ω.solutions e <;> simp [matching, withKey, programmed, h]
    | .end x t => by by_cases h : t = ω.masks (Fin.last _, x) <;> simp [matching, withKey, programmed, h]

variable [Fintype Key]

/-- The experiment is unchanged if the table and the ciphertext are drawn uniformly, and the oracle is made to match. -/
theorem pr_session (event : (P.Point → P.Value Key) → P.Counts → P.Ciphertext Key → Option Key → Prop) :
    ((P.scheme Key).session.pr fun s => event s.oracle s.pk s.ct s.sharedKey) =
      (unif Key).ex fun K => (unif _).ex fun O => (unif _).ex fun ct => (unif _).ex fun j => (unif P.Table).ex fun M =>
        (unif _).pr fun ω => event (matching j ω K O M ct) (counts (M j)) ct (some K) := by
  classical
  let real j (ω : P.Coins) K (O : P.Point → P.Value Key) :=
    event O (counts (table O j)) (sealed ω (ω.graph (counts (table O j)) (table O)) K O) (some K)
  have resampled j ω K : (unif _).pr (real j ω K) = (unif _).ex fun O => (unif P.Table).ex fun M =>
      (unif _).pr fun ct => event (matching j ω K O M ct) (counts (M j)) ct (some K) := by
    refine (pr_resample (isPart_matching j ω K) _).trans (Law.ex_congr _ fun O => (pr_unif_prod _).trans ?_)
    exact Law.ex_congr _ fun M => Law.pr_congr _ fun ct => iff_of_eq <|
      congrArg (fun t => event _ (counts (t.1 j)) t.2 _) ((isPart_matching j ω K).get_set O (M, ct))
  have session : ((P.scheme Key).session.pr fun s => event s.oracle s.pk s.ct s.sharedKey) =
      (unif _).ex fun j => (unif (P.Coins × Key)).ex fun ω => (unif _).pr (real j ω.1 ω.2) := by
    refine (KEM.pr_session ..).trans (Law.ex_congr _ fun j => Law.ex_congr _ fun ω => Law.pr_congr _ fun O => ?_)
    rw [run_gen, run_enc]
  -- It remains to change the order of the draws.
  simp only [session, resampled]
  rw [← unif_prod_unif (Ξ := P.Coins)]
  simp only [Law.ex_prod, Law.pr_eq, Law.ex_comm (unif P.Coins)]
  simp only [Law.ex_comm _ (unif (P.Ciphertext Key))]
  simp only [Law.ex_comm _ (unif (P.Point → P.Value Key))]
  simp only [Law.ex_comm _ (unif Key)]

/-- The advantage is at most the probability of querying a key point. -/
theorem advantage_le_of_keyPoint (D : (P.scheme Key).Distinguisher) {δ : ℝ}
    (h : ∀ O ct k, ((unif _).ex fun j => (unif _).ex fun M => (unif _).pr (AsksKeyPoint O ct (D · ct (some k)) j M)) ≤ δ) :
    (P.scheme Key).advantage D ≤ δ := by
  rw [KEM.advantage, pr_session fun O y ct K => (D y ct K).run O = true,
    Law.ex_congr _ fun k => pr_session fun O y ct _ => (D y ct (some k)).run O = true]
  refine Law.abs_ex_sub_le_const _ fun k => (abs_sub_comm ..).trans_le (Law.abs_ex_sub_const_le _ fun K =>
    Law.abs_ex_sub_le_const _ fun O => Law.abs_ex_sub_le_const _ fun ct => le_trans ?_ (h O ct k))
  refine Law.abs_ex_sub_le _ fun j => Law.abs_ex_sub_le _ fun M => ?_
  refine (close_map_map _ (fun ω => (D (counts (M j)) ct (some k)).run (matching j ω K O M ct))
    (fun ω => (D (counts (M j)) ct (some k)).run (matching j ω k O M ct)) (· = true)).trans (Law.pr_mono _ fun ω differ => ?_)
  by_contra missed
  have same K : (D (counts (M j)) ct (some k)).run (matching j ω K O M ct) =
      (D (counts (M j)) ct (some k)).run (programmed O ct ω.solutions M (ω.graph (counts (M j)) M)) := QueryAlg.run_congr fun
    | .row _ _, _ | .edge _ _, _ => rfl
    | .end x t, asked => ite_eq_right fun e : t = ω.masks (Fin.last _, x) => missed ⟨x, e ▸ asked⟩
  exact differ ((same K).trans (same k).symm)

end

/-! ## The five events

From here on the graph is uniformly random. A *trial* consists of Alice's row, the table, the solutions of the puzzles and
the graph. -/

abbrev Trial (P : Short) : Type := P.Row × P.Table × (P.Edge → Fin P.D) × P.Graph

variable (O : P.Point → P.Value Key) (ct : P.Ciphertext Key) (A : P.Counts → QueryAlg P.Point (P.Value Key) α) {q r m : ℕ}

/-- The edges that the attacker opens. -/
def opened : P.Trial → Finset P.Edge
  | (j, M, d, g) => {e | .edge e (d e) ∈ (A (counts (M j))).asked (programmed O ct d M g)}

/-- The attacker sees an edge of the graph only when she opens it. -/
theorem exists_edge_attacker (j : P.Row) (M : P.Table) (d : P.Edge → Fin P.D) :
    ∃ B : QueryAlg P.Edge (P.Position × P.F) (List P.Point), ∀ g,
      B.run g = (A (counts (M j))).asked (programmed O ct d M g) ∧ (B.asked g).toFinset = opened O ct A (j, M, d, g) := by
  obtain ⟨B, hB⟩ := exists_simulation (A (counts (M j))) (place := fun e => .edge e (d e)) (fun _ _ h => (Point.edge.inj h).1)
    (O := programmed O ct d M) fun g g' x h => by cases x <;> grind [programmed]
  exact ⟨B, fun g => ⟨(hB g).1, by ext; simp [opened, hB]⟩⟩

variable {A}

/-- **Event 1: she opens more than `r` edges.** -/
theorem pr_opens_many_le (hA : ∀ y, (A y).AtMost q) :
    ((unif P.Trial).pr fun t => r < #(opened O ct A t)) ≤ 2 * q / P.D / (r + 1) := by
  simp only [pr_unif_prod]
  refine Law.ex_le_const _ fun j => Law.ex_le_const _ fun M => (ex_pr_comm ..).trans_le (Law.ex_le_const _ fun g => ?_)
  refine le_trans (Law.pr_mono _ fun d h => by exact_mod_cast h) (((unif _).pr_ge_le
    (φ := fun d => #(opened O ct A (j, M, d, g))) (fun _ => Nat.cast_nonneg _) r.cast_add_one_pos).trans ?_)
  gcongr
  simpa only [opened, Law.ex_card_filter, Fintype.card_fin] using sum_pr_solved_le (hA _) (place := Point.edge)
    (fun _ _ _ _ => Point.edge.inj) (programmed O ct · M g) fun d d' x h => by cases x <;> grind [programmed]

/-- **Event 2: two of her edges have the same head.** -/
theorem pr_heads_collide_le :
    ((unif P.Trial).pr fun t => #(opened O ct A t) ≤ r ∧ ¬IsForest t.2.2.2 (opened O ct A t)) ≤ r ^ 2 / P.width := by
  simp only [pr_unif_prod]
  refine Law.ex_le_const _ fun j => Law.ex_le_const _ fun M => Law.ex_le_const _ fun d => ?_
  obtain ⟨B, hB⟩ := exists_edge_attacker O ct A j M d
  have birthday := pr_few_and_collision_le B r (h := fun _ edge => edge.1) (p := 1 / P.width) (by positivity)
    fun _ x => by rw [pr_unif_fst (· = x), pr_unif_eq, ZMod.card]
  refine le_trans (Law.pr_mono _ ?_) (birthday.trans_eq (mul_one_div ..))
  intro g
  simp only [← (hB g).2, IsForest, List.mem_toFinset]
  exact fun ⟨few, collide⟩ => ⟨le_trans (card_le_card fun e => by simp) few, by grind⟩

/-- **Event 3: she opens the start edge of Alice's row.** -/
theorem pr_opens_alice_le (hA : ∀ y, (A y).AtMost q) (hm : m < P.n) :
    ((unif P.Trial).pr fun t => #(opened O ct A t) ≤ r ∧ .start t.1 ∈ opened O ct A t) ≤
      (r + q / (m + 1)) / P.N + P.leak m := by
  rw [pr_unif_prod, Law.ex_congr _ fun j => (pr_unif_prod _).trans (ex_pr_comm ..), Law.ex_comm]
  refine Law.ex_le_const _ fun (d, g) => ?_
  let named (l : List P.Point) : Finset P.Row := {j | #{e | .edge e (d e) ∈ l} ≤ r ∧ .edge (.start j) (d (.start j)) ∈ l}
  have few l : #(named l) ≤ r := by
    by_cases h : #{e | .edge e (d e) ∈ l} ≤ r
    · exact le_trans (card_le_card_of_injOn Edge.start (fun j => by simp [named]) fun _ _ _ _ => Edge.start.inj) h
    · simp [named, h]
  simpa only [opened, named, mem_filter, mem_univ, true_and] using pr_names_row_le hA hm (place := Point.row)
    (fun _ _ _ _ => Point.row.inj) (O := (programmed O ct d · g)) (fun M M' x h => by cases x <;> grind [programmed]) few

/-- **Event 4: some other row needs few lies.** -/
theorem pr_other_row_fits_le :
    ((unif P.Trial).pr fun t => ∃ j, j ≠ t.1 ∧ liesNeeded (counts (t.2.1 t.1)) (t.2.1 j) ≤ P.c * P.u / 2) ≤ P.N / 2 ^ P.c := by
  refine (Law.pr_exists_le_card_mul_const _ (p := 1 / 2 ^ P.c) fun j => ?_).trans_eq (by rw [Fintype.card_fin, mul_one_div])
  refine (isPart_update j).fst.snd.pr_le fun t => le_trans (Law.pr_mono _ fun row h => ?_) (pr_few_lies_le (counts (t.2.1 t.1)))
  simpa [h.1.symm] using h.2

/-- The bound on the advantage of `q` queries, for a limit of `r` opened edges and `m` bits of Alice's row. -/
def risk (P : Short) (q r m : ℕ) : ℝ :=
  2 * q / P.D / (r + 1)                       -- she opens too many edges
    + r ^ 2 / P.width                         -- two of them collide
    + ((r + q / (m + 1)) / P.N + P.leak m)    -- she finds Alice's row
    + P.N / 2 ^ P.c                           -- another row nearly fits the counts
    + P.width * exp (-P.c)                    -- Bob misses the lies in one of her tries
    + q / P.p                                 -- she guesses a mask

/-- To query a key point, the attacker needs one of the five events or a lucky guess. -/
theorem pr_keyPoint_le (large : P.n < P.p) (hA : ∀ y, (A y).AtMost q) (r : ℕ) (hm : m < P.n) :
    ((unif _).ex fun j => (unif _).ex fun M => (unif _).pr (AsksKeyPoint O ct A j M)) ≤ P.risk q r m := by
  -- The probability, over Bob's columns, that the box fails in a trial.
  let fails (t : P.Trial) := (unif (Fin P.samples → P.Column)).pr fun columns =>
    ¬(IsForest t.2.2.2 (opened O ct A t) ∧ Caught (counts (t.2.1 t.1)) (univ.image columns) t.2.1 t.2.2.2 (opened O ct A t))
  have box j M : (unif _).pr (AsksKeyPoint O ct A j M) ≤
      (unif _).ex fun d => ((unif _).ex fun g => fails (j, M, d, g)) + q / P.p := by
    rw [← pr_unif_equiv (Coins.ofTuple P), pr_unif_prod]
    refine Law.ex_mono _ fun d => ?_
    obtain ⟨B, hB⟩ := exists_edge_attacker O ct A j M d
    rw [pr_unif_prod, ex_pr_comm (unif P.Graph), ← (unif (Fin P.samples → P.Column)).ex_const (q / P.p), ← Law.ex_add]
    refine Law.ex_mono _ fun columns => ?_
    have := pr_guess_mask_le (y := counts (M j)) (C := univ.image columns) (M := M) (q := q) large B
      (fun l => {guess | .end guess.1 guess.2 ∈ l}) fun g => le_trans
        (card_le_card_of_injOn (fun guess => .end guess.1 guess.2) (fun _ => by simp [hB])
          fun _ _ _ _ => by simp [Prod.ext_iff])
        ((hA (counts (M j))).card_le (programmed O ct d M g))
    simp only [hB] at this
    exact le_trans (Law.pr_mono _ fun ω ⟨x, asked⟩ => ⟨(x, _), mem_filter.2 ⟨mem_univ _, asked⟩, rfl⟩) this
  -- If none of the first four events occurs, then only Event 5 is left.
  have events := (unif P.Trial).ex_le_add_pr (φ := fails) (c := P.width * exp (-P.c))
    (bad := fun t => r < #(opened O ct A t) ∨ (#(opened O ct A t) ≤ r ∧ ¬IsForest t.2.2.2 (opened O ct A t)) ∨
      (#(opened O ct A t) ≤ r ∧ .start t.1 ∈ opened O ct A t) ∨
        ∃ j, j ≠ t.1 ∧ liesNeeded (counts (t.2.1 t.1)) (t.2.1 j) ≤ P.c * P.u / 2)
    (by positivity) (fun _ => Law.pr_le_one ..) fun t fine => by
      push Not at fine
      obtain ⟨few, forest, notAlice, far⟩ := fine
      exact le_trans (Law.pr_mono _ fun _ h caught => h ⟨forest few, caught⟩)
        (pr_not_caught_le _ fun j mem => far j fun e => notAlice few (e ▸ mem))
  have union {E F : P.Trial → Prop} {x y : ℝ} (hE : (unif _).pr E ≤ x) (hF : (unif _).pr F ≤ y) :
    ((unif _).pr fun t => E t ∨ F t) ≤ x + y := (Law.pr_or_le ..).trans (add_le_add hE hF)
  have unlikely := union (pr_opens_many_le O ct (r := r) hA) (union (pr_heads_collide_le O ct (A := A) (r := r))
    (union (pr_opens_alice_le O ct (r := r) hA hm) pr_other_row_fits_le))
  refine (Law.ex_mono _ fun j => Law.ex_mono _ fun M => box j M).trans ?_
  simp only [ex_unif_pair] at events
  simp only [Law.ex_add, Law.ex_const, risk]
  linarith

theorem advantage_le_risk [AddCommGroup Key] [Fintype Key] (large : P.n < P.p) {D : (P.scheme Key).Distinguisher}
    (bounded : ∀ y ct k, (D y ct k).AtMost q) (r : ℕ) (hm : m < P.n) : (P.scheme Key).advantage D ≤ P.risk q r m :=
  advantage_le_of_keyPoint D fun O ct _ => pr_keyPoint_le O ct large (fun _ => bounded ..) r hm

end MerkleKeySize.Short
