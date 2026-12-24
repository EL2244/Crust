import Garbling.Blind.Decoupling.Follow

/-!
# Learning among decoys is a step that Eve can follow

Three things can go wrong. A decoy may hold a query that matters to the real execution, and a test may guess a garbled
circuit; both are rare, as in Lemma A.14. And the new state takes the two views to be independent, which they are not
quite. But they are distributed like any others in the crowd, so by pinning the resampling (D5) costs little, as in
Corollary A.9.
-/

noncomputable section
namespace Garbling.Blind.State
open Cryptography Classical Crowd

variable {σ : Setting} {S : State σ} {P : Seating} {ε δ : ℝ}

/-! ## The real execution does not notice the decoys -/

section
variable {c : (S.crowd P).Seat → View σ} {v : Party → View σ} {H : Table} {ω : Reality σ} {q : Query} {a : Answer}
  {t : ℕ}

/-- If a view holds no query of `K`, then publishing one of its entries does not affect `K`. -/
theorem misses_of_not_carries {B : Board σ} (settled : B.Settled) {w : View σ} {K : Finset Query}
    (get : (B.learnable w).lookup q = some a) (away : ∀ q ∈ K, ¬B.Carries w q) : B.Misses K q a := by
  refine ⟨fun h => away q h (Board.carries_of_learnable (Finmap.mem_of_lookup_eq_some get)), ?_⟩
  rintro z e rfl needed prog secret m
  obtain ⟨get, learnable⟩ := Board.lookup_learnable.1 get
  exact away _ needed ⟨Board.Owns.holds_eval ⟨learnable.2.2, a, get, m⟩ secret prog,
    fun deferred => (settled _ deferred).elim (fun plain => prog (plain e rfl)) secret⟩

/-- The new board still gives a true account of the real execution, because every wrong answer on it comes from a decoy
(Lemma A.17). -/
theorem tracks_learn (proper : S.Proper) (settled : S.board.Settled) (tracks : Tracks S.board v H ω)
    (safe : ¬S.Intrudes P c v ω) {H' : Table} (same : ∀ q ∉ (S.crowd P).read t (S.seated P c v, H), H' q = H q) :
    Tracks (S.board.publish ((S.crowd P).record t (S.seated P c v, H)).pub) v H' ω := by
  refine (tracks.publish proper.board fun q a get _ wrong => ?_).refresh same fun q read => ?_
  · have learnable := proper.learnable_of_published (Finmap.mem_of_lookup_eq_some get)
    rw [pub_record, Entries.lookup_of_eq_some, merged_seated tracks safe learnable] at get
    obtain ⟨-, rfl⟩ := get
    obtain ⟨b, listed⟩ : ∃ b, (S.crowd P).Lists (S.decoysOnly P c) q b :=
      by_contra fun none => wrong (merged_of_unlisted (not_exists.1 none))
    obtain ⟨k, -, get⟩ := lists_decoysOnly.1 (lists_merged (ω := (S.decoysOnly P c, ω.truth S.board.prog)) listed)
    have away : q ∉ S.sensitive v ω := fun h =>
      safe ⟨k, q, h, Board.carries_of_learnable (Finmap.mem_of_lookup_eq_some get)⟩
    simp only [sensitive, Finset.mem_union, not_or, Finmap.mem_keys, mem_lists, not_exists] at away
    exact ⟨away.1.1, away.1.2,
      misses_of_not_carries settled get fun q' needed h => safe ⟨k, q', Finset.mem_union_right _ needed, h⟩⟩
  · obtain ⟨mem, unlisted⟩ := mem_read.1 read
    have learnable := proper.learnable_of_published mem
    refine ⟨.inl (Board.public_publish_of_mem mem), ?_⟩
    rw [Board.publish_pub, Entries.overlay_union, Entries.overlay_of_notMem learnable.2.2, overlay_record, ite_eq_left mem,
      merged_seated tracks safe learnable]
    exact merged_of_unlisted fun a h => unlisted a (lists_seated.2 (.inl h))

end

/-! ## The real views are like any others -/

theorem map_real : ((S.crowd P).views.map fun u p => u ((S.crowd P).real p)) = S.views :=
  Law.pi_map_comp (fun k : (S.crowd P).Seat => S.law k.1) (e := (S.crowd P).real) fun _ _ e => congrArg Prod.fst e

/-- Seating the real views among decoys gives a crowd with the right law. -/
theorem ex_seated (φ : ((S.crowd P).Seat → View σ) → ℝ) :
    ((S.crowd P).views.ex fun c => S.views.ex fun v => φ (S.seated P c v)) = (S.crowd P).views.ex φ := by
  rw [← map_real (P := P)]
  refine Eq.trans (Law.ex_congr _ fun c => (S.crowd P).views.ex_congr fun u => congrArg φ (funext fun ⟨p, j⟩ => ?_))
    (congrArg (·.ex φ) (Law.pi_resample (fun k : (S.crowd P).Seat => S.law k.1) fun k => k.2 = .inl 0))
  by_cases real : j = .inl 0 <;> simp [seated, real]

variable (S P) in
/-- Given the record, the real views are within `δ` of being independent. -/
def Resamples (δ : ℝ) : Prop :=
  Close δ ((S.crowd P).runs.map fun r => (S.learn P r.final, fun p => r.2.1 ((S.crowd P).real p)))
    ((S.crowd P).runs.bind fun r => (S.learn P r.final).views.map (S.learn P r.final, ·))

/-- This is pinning, for the first watched view of each party. -/
theorem resamples {h : ℝ} (lists : (S.crowd P).ListEntropy h) (pos : 0 < δ) :
    S.Resamples P (δ + 2 * P.d * (2 * P.d * h / P.M) / δ) := by
  have close := (close_resample lists pos).map fun x => (S.learn P x.1, fun p => x.2 (p, 0))
  have views (R : (S.crowd P).Record) : (S.learn P R).views = R.resample.map fun Y p => Y (p, 0) :=
    (Law.pi_map_comp (fun i : Party × Fin P.d => R.posterior i.1) (e := (·, 0))
      fun _ _ e => congrArg Prod.fst e).symm
  simp only [Resamples, views]
  exact close

/-! ## The bad events -/

/-- The pair that is tested depends only on entries that have been read, so it is unlikely to match an unread one. -/
theorem Proper.pr_guessed_le (proper : S.Proper) (t : ℕ) (u : (S.crowd P).Seat → View σ) :
    (σ.table.pr fun H => S.Guessed P t (u, H)) ≤ 1 / (σ.x : ℝ) ^ 18 := by
  let tested : Option Probe → Finset GarbledPair
    | some (.test e _) => {e}
    | _ => ∅
  have reads : Reads (fun H => tested ((S.crowd P).record t (u, H)).probe) fun H => (S.crowd P).read t (u, H) :=
    fun H H' h => (reads_record t u H H' h).imp_left (congrArg fun R : (S.crowd P).Record => tested R.probe)
  have few : ∀ o, (tested o).card ≤ 1 := by rintro (_ | _ | _) <;> simp [tested]
  refine le_trans (Law.pr_mono _ ?_) ((reads.pr_guess_le σ.x_pos fun _ => few _).trans (by simp))
  rintro H ⟨e, e', chosen, z, new, valid⟩
  exact ⟨e, by simp [chosen, tested], (proper.of_test chosen).1, z, fun read => new (mem_read.1 read).1, valid⟩

theorem Proper.card_sensitive_le (proper : S.Proper) {v : Party → View σ} (mem : v ∈ S.views.support) (ω : Reality σ) :
    (S.sensitive v ω).card ≤ 5 * σ.n := by
  grw [sensitive, lists, Finmap.keys_union, Finset.card_union_le, Finset.card_union_le, Finset.card_union_le,
    (proper.allows mem .alice).card_le, (proper.allows mem .bob).card_le, ω.K_card, proper.board.card_needs_le]
  omega

/-- The decoys are independent of the real execution, so they are unlikely to intrude on it. -/
theorem Proper.pr_intrudes_le (proper : S.Proper) (sparse : (S.crowd P).Sparse S.board.Carries ε) {v : Party → View σ}
    (mem : v ∈ S.views.support) (ω : Reality σ) :
    (S.crowd P).views.pr (S.Intrudes P · v ω) ≤ (S.crowd P).size * ((5 * σ.n : ℕ) * ε) := by
  refine le_trans ((S.crowd P).views.pr_mono ?_) (sparse.pr_meets_le (fun _ => True) (A := fun _ => S.sensitive v ω)
    (fun _ => proper.card_sensitive_le mem ω) fun _ _ _ _ => rfl)
  exact fun c ⟨k, h⟩ => ⟨k, trivial, h⟩

/-! ## The step -/

theorem time_le (s : Fin P.M) : (S.crowd P).time s ≤ P.M * (P.N + 1) :=
  le_trans (by simp only [time, Nat.succ_mul]; omega) (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt s.2))

variable (P) in
/-- The learning as a step of the attack. Eve's coins are the number of openings and the decoys. -/
def learnAmongDecoys (proper : S.Proper) (settled : S.board.Settled) :
    Step S (Fin P.M × ((S.crowd P).Seat → View σ)) (P.M * (P.N + 1)) where
  coins := (unif _).prod (S.crowd P).views
  next c v H := (S.learn P ((S.crowd P).record ((S.crowd P).time c.1) (S.seated P c.2 v, H)), v)
  drawn c v H := (S.crowd P).read ((S.crowd P).time c.1) (S.seated P c.2 v, H)
  reads _ v H H' h := (reads_record _ _ H H' h).imp_left (congrArg fun R => (S.learn P R, v))
  eve c _ stored := (S.follow P c.2 stored ((S.crowd P).time c.1)).map fun R => (S.learn P R, stored)
  bad c v H := ∃ t ∈ Finset.range (P.M * (P.N + 1)), S.Guessed P t (S.seated P c.2 v, H)
  unlucky c v ω := S.Intrudes P c.2 v ω
  sound c _ v _ H _ ω tracks unguessed safe := by
    have follows := yields_follow (t := (S.crowd P).time c.1) proper tracks safe fun t lt h =>
      unguessed ⟨t, Finset.mem_range.2 (lt.trans_le (time_le _)), h⟩
    exact ⟨ω.stored, (follows.map rfl).mono (time_le _), fun _ same => tracks_learn proper settled tracks safe same⟩

/-- **Eve gets from the old state to that of the final record.** She loses track only through the resampling, a guess or
a decoy. -/
theorem leads_learn (proper : S.Proper) (settled : S.board.Settled) (sparse : (S.crowd P).Sparse S.board.Carries ε)
    (close : S.Resamples P δ) :
    Leads S ((S.crowd P).runs.map fun r => S.learn P r.final) (P.M * (P.N + 1))
      (δ + (P.M * (P.N + 1) : ℕ) * (1 / (σ.x : ℝ) ^ 18) + (S.crowd P).size * ((5 * σ.n : ℕ) * ε)) := by
  let step := learnAmongDecoys P proper settled
  have outcome : (step.coins.bind fun i => S.views.bind fun v => σ.table.map (step.next i v)) =
      (S.crowd P).runs.map fun r => (S.learn P r.final, fun p => r.2.1 ((S.crowd P).real p)) := by
    refine Law.ext' fun φ => (unif (Fin P.M)).ex_congr fun s => Eq.trans ?_ (ex_seated fun u => σ.table.ex fun H =>
      φ (S.learn P ((S.crowd P).record ((S.crowd P).time s) (u, H)), fun p => u ((S.crowd P).real p)))
    simp only [show ∀ c v p, S.seated P c v ((S.crowd P).real p) = v p from fun _ _ _ => ite_eq_left rfl]
    rfl
  have nonneg := sparse.nonneg
  refine step.leads (by rw [outcome]; exact close) ?_ (by positivity) fun v mem ω =>
    (unif (Fin P.M)).ex_le_const fun _ => proper.pr_intrudes_le sparse mem ω
  exact Law.ex_le_const _ fun c => Law.ex_le_const _ fun v =>
    (σ.table.pr_exists_mem_le_card_mul _ fun t _ => proper.pr_guessed_le t _).trans (by rw [Finset.card_range])

end Garbling.Blind.State
