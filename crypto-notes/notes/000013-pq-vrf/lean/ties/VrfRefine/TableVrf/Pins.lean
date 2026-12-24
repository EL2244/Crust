import VrfRefine.TableVrf.Main
/-! # Pins: the games are played with the crate's calls

Each pin on calls holds for all outside calls, whether or not they compute a hash, so no value of the model can stand for a
call. Each pin on games takes code that is the same under every hash, and reads the game in the terms of the model. -/
noncomputable section
namespace VrfRefine.TableVrf.Pins
open Classical Aeneas Aeneas.Std Result Rust table_vrf Vrf.Hash Vrf.Core Vrf.Core.Proof Common Quantum
/-- The output in a verifier's result. -/
def shown : core.result.Result types.Output error.Error → Option Node | .Ok y => some (full y) | .Err _ => none
theorem onSlice_bytes {α : Type} {s : Slice U8} {b : Bytes} (h : bytes s.val = b) (k : Slice U8 → Result α) : onSlice b k = k s := by
  obtain ⟨t, e, hk⟩ := onSlice_fits (α := α) b (by simp [← h])
  rw [hk, (Slice.eq_iff t s).2 (bytes_injective (e.trans h.symm))]
theorem word_eq {c : U32} {n : ℕ} (h : c.val = n) : word n = c := UScalar.eq_of_val_eq (by rw [word_val (by scalar_tac), h])
theorem arr_fixed (a : Digest) : arr 32#usize (Rust.fixed 32 a.val) = a :=
  Aeneas.Std.Array.ext _ _ (bytes_injective (by simp only [arr, Array.from_val, bytes_unbytes]; exact ofFn_fix 32 _ (by simp)))
theorem got_shown (r) : (got (given (ok r) fun y => types.Output.to_bytes y >>= fun b => ok (some b))).map (Rust.fixed 32 ·.val) = shown r := by
  cases r with
  | Err _ => rw [given_err rfl, got_ok]; rfl
  | Ok y =>
    obtain ⟨b, e, h⟩ := WP.spec_imp_exists (to_bytes_spec y)
    rw [given_ok rfl, types.Output.to_bytes, e, bind_tc_ok, got_ok, Option.map_some, fixed_of h]; rfl
/-- A verifier that parses a key and then a proof of n bytes refuses all other lengths. -/
theorem refused {K S P : Type} {n : ℕ} {k p : Bytes} {key : Slice U8 → Result (core.result.Result K error.Error)}
    {slot : Result (core.result.Result S error.Error)} {read : Slice U8 → Result (core.result.Result P error.Error)}
    {m : ℕ} {Q : Slice U8 → K → Prop} {Q' : Slice U8 → P → Prop} (hk : ∀ b, Parses (key b) b m (Q b)) {r} (hs : slot = ok r)
    (h : ∀ b, Parses (read b) b n (Q' b)) (hp : p.length ≠ n) (go : K → S → P → Result (Option Digest)) :
    got (onSlice k fun k => onSlice p fun p => given (key k) fun k => given slot fun s => given (read p) (go k s)) = none := by
  by_cases a : k.length ≤ Usize.max
  swap; · exact onSlice_long _ a _
  obtain ⟨s, -, e⟩ := onSlice_fits (α := Option Digest) k a
  rw [e]
  by_cases a : p.length ≤ Usize.max
  swap; · exact onSlice_long _ a _
  obtain ⟨t, ht, e⟩ := onSlice_fits (α := Option Digest) p a
  obtain ⟨r, er, hr⟩ := WP.spec_imp_exists (h t)
  obtain ⟨u, eu, -⟩ := WP.spec_imp_exists (hk s)
  rw [e]
  cases r with
  | Ok x => exact absurd (by simpa [← ht] using hr.1) hp
  | Err _ =>
    simp only [given_err er]
    cases u
    · rw [given_ok eu]; cases ‹core.result.Result S _›; exacts [by rw [given_ok hs, got_ok], by rw [given_err hs, got_ok]]
    · rw [given_err eu, got_ok]

/-- The table's code gives what the crate's calls return. -/
theorem table_calls (e) (X : Ext) : let S := (Table.code e X).scheme
    (∀ k x p (pk π : Slice U8) (c : U32) K P r, bytes pk.val = .ofFn k → bytes π.val = wire p → c.val = x.1.val →
      table.PublicKey.from_bytes pk = ok (.Ok K) → table.Proof.from_bytes π = ok (.Ok P) → K.verify c x.2 P = ok r →
      S.verify k x p = pure (shown r)) ∧
    (∀ k x p, (wire p).length ≠ 656 → S.verify k x p = pure none) ∧
    ∃ key : Node → Table.Key, S.keygen = (fun s => (key s, s)) <$> sample (unif Node) ∧
      ∀ (seed : Digest) K, types.Seed.from_bytes seed >>= table.SecretKey.generate = ok K → let s := Rust.fixed 32 seed.val
        (∀ u, table.SecretKey.impl.public_key K = ok u → key s = Table.pub u) ∧ ∀ x (c : U32), c.val = x.1.val →
          (∀ y, K.evaluate c x.2 = ok y → S.eval (key s) s x = pure (some (full y))) ∧
          ∀ π, K.prove c = ok π → S.prove (key s) s x () = pure ((some (Table.proof π), ()), s) := by
  refine ⟨fun k x p pk π c K P r h1 h2 hc e1 e2 e3 => congrArg pure ?_, fun k x p h => congrArg pure ?_, Table.keyOf X, by simp [Table.code],
    fun seed K h => ?_⟩
  · rw [onSlice_bytes h1, onSlice_bytes h2, Table.check, given_ok e1, word_eq hc, given_ok ((slot_new c).trans (by
      rw [if_pos (hc ▸ x.1.2)])), given_ok e2, e3, got_shown]
  · exact (congrArg _ (refused (fun b => (Table.parsers.1 b).1) (slot_new _) (fun b => (Table.parsers.1 b).2) h _)).trans rfl
  · have h : Table.owner X (Rust.fixed 32 seed.val) = ok K := by rw [Table.owner, arr_fixed, h]
    refine ⟨fun u e => ?_, fun x c hc => ⟨fun y e => (if_pos rfl).trans (congrArg pure ?_), fun π e => (if_pos rfl).trans ?_⟩⟩
    · obtain ⟨b, eb, hb⟩ := WP.spec_imp_exists (Table.parsers.2.1 u)
      rw [Table.keyOf, h, bind_tc_ok, e, bind_tc_ok, eb, bind_tc_ok, got_ok, fixed_of hb]; rfl
    · obtain ⟨b, eb, hb⟩ := WP.spec_imp_exists (to_bytes_spec y)
      rw [h, bind_tc_ok, word_eq hc, e, bind_tc_ok, types.Output.to_bytes, eb, bind_tc_ok, got_ok, fixed_of hb]
    · rw [h, bind_tc_ok, word_eq hc, e, bind_tc_ok, got_ok]
theorem slot_eq {l} {c : U32} {h p} (e : Chain.place l ⟨c.val, h⟩ = p) : Chain.slot l p = c := by
  obtain ⟨h', e'⟩ := Chain.place_slot l p
  exact UScalar.eq_of_val_eq (Fin.mk.inj ((Chain.places l).1 (e'.trans e.symm)))
/-- The same for the chain tree, where c is the slot at the position. -/
theorem chain_calls (e l) (X : Ext) : let S := (Chain.code e l X).scheme
    (∀ k x p (pk π : Slice U8) (c : U32) h K P r, bytes pk.val = .ofFn k → bytes π.val = wire p → Chain.place l ⟨c.val, h⟩ = x.1 →
      chain_tree.PublicKey.from_bytes pk l = ok (.Ok K) → chain_tree.Proof.from_bytes π = ok (.Ok P) → K.verify c x.2 P = ok r →
      S.verify k x p = pure (shown r)) ∧
    (∀ k x p, (wire p).length ≠ 352 → S.verify k x p = pure none) ∧
    ∃ key : Node → Node, S.keygen = (fun s => (key s, s)) <$> sample (unif Node) ∧
      ∀ (seed : Digest) K, types.Seed.from_bytes seed >>= (chain_tree.SecretKey.generate · l) = ok K → let s := Rust.fixed 32 seed.val
        (∀ u, K.public_key = ok u → key s = full u.root) ∧ ∀ x (c : U32) h, Chain.place l ⟨c.val, h⟩ = x.1 →
          (∀ y K', K.evaluate c x.2 = ok (y, K') → S.eval (key s) s x = pure (some (full y))) ∧
          ∀ π K', K.prove c = ok (π, K') → S.prove (key s) s x () = pure ((some (Chain.proof π), ()), s) := by
  refine ⟨fun k x p pk π c h K P r h1 h2 hc e1 e2 e3 => congrArg pure ?_, fun k x p h => congrArg pure ?_, Chain.keyOf l X,
    by simp [Chain.code], fun seed K h => ?_⟩
  · rw [onSlice_bytes h1, onSlice_bytes h2, Chain.check, given_ok e1, slot_eq hc, given_ok ((slot_new c).trans (by rw [if_pos h])),
      given_ok e2, e3, got_shown]
  · exact (congrArg _ (refused (fun b => (Chain.parsers.1 b).1 l) (slot_new _) (fun b => (Chain.parsers.1 b).2) h _)).trans rfl
  · have h : Chain.owner l X (Rust.fixed 32 seed.val) = ok K := by rw [Chain.owner, arr_fixed, h]
    refine ⟨fun u e => ?_, fun x c _ hc => ⟨fun y _ e => (if_pos rfl).trans (congrArg pure ?_), fun π _ e => ?_⟩⟩
    · obtain ⟨b, eb, hb⟩ := WP.spec_imp_exists (Chain.parsers.2.1 u)
      rw [Chain.keyOf, h, bind_tc_ok, e, bind_tc_ok, eb, bind_tc_ok, got_ok, fixed_of hb]; rfl
    · obtain ⟨b, eb, hb⟩ := WP.spec_imp_exists (to_bytes_spec y)
      rw [h, bind_tc_ok, slot_eq hc, e, bind_tc_ok, types.Output.to_bytes, eb, bind_tc_ok, got_ok, fixed_of hb]
    · show pure _ = _
      rw [h, bind_tc_ok, slot_eq hc, e, bind_tc_ok, got_ok]

section Lottery
open lottery Vrf.Hash.Lottery VrfRefine.TableVrf.Lottery
/-- Calls of next_candidate from the key k on, up to the first that gives no candidate before the slot c. The result is the
candidate in c. -/
inductive Reaches [Ext] (B : draw.Beacons) (c : U32) : owner.SecretKey → Option owner.Candidate → Prop
  | stop {k v k'} : k.next_candidate B = ok (v, k') → (∀ u, v ≠ .Ok (some u)) → Reaches B c k none
  | past {k u k'} : k.next_candidate B = ok (.Ok (some u), k') → c.val < u.slot.val → Reaches B c k none
  | found {k u k'} : k.next_candidate B = ok (.Ok (some u), k') → u.slot = c → Reaches B c k (some u)
  | more {k u k' r} : k.next_candidate B = ok (.Ok (some u), k') → u.slot.val < c.val → Reaches B c k' r → Reaches B c k r
theorem reach_of {X : Ext} {B c k r} (h : Reaches B c k r) : reach X B c k = ok r := by
  induction h with
  | @stop k v k' e n =>
    rw [reach, loop, e, bind_tc_ok]
    rcases v with (_ | u) | _; exacts [by simp, absurd rfl (n u), by simp]
  | past e n => rw [reach, loop, e]; simp [owner.Candidate.impl.slot, n.not_gt, n.ne']
  | found e n => rw [reach, loop, e]; simp [owner.Candidate.impl.slot, n]
  | more e n _ ih => rw [reach, loop, e]; simpa [owner.Candidate.impl.slot, n, reach] using ih
/-- B holds the beacons of β from the first epoch to that of the slot c. -/
def Handed (B : draw.Beacons) (β : Beacons) (T : Terms) (c : ℕ) : Prop :=
  B.first_epoch.val = 0 ∧ B.values.val.length = c / T.epoch + 1 ∧ Agrees B β
theorem supply_eq {t T B β} {c : Fin T.slots} (h : IsTerms t T) (hB : Handed B β T c) : supply β (c / T.epoch + 1) = B := by
  obtain ⟨n, v⟩ := B
  obtain ⟨h1, h2, h3⟩ := hB
  have : c.val < 2 ^ 20 := h.1 ▸ c.2
  have := Nat.div_le_self c T.epoch
  obtain rfl : n = 0#u32 := UScalar.eq_of_val_eq h1
  refine congrArg _ ((Slice.eq_iff ..).2 (List.ext_getElem (by simp at h2 ⊢; omega) fun i a b => ?_))
  have := h3 i ⟨Nat.zero_le _, by simpa using b⟩
  simp only [Slice.from_val, List.getElem_map, List.getElem_range, this]
  rw [arr_fixed]; simp [b]
theorem rate_eq {r ρ} (h : IsRate r ρ) : rate ρ = r := by rw [rate, word_eq h.1.symm, word_eq h.2.symm]
/-- The output and the ticket in a claim's result. -/
def claimed : core.result.Result (Option (types.Output × verifier.Ticket)) error.Error → Option (Node × Terms.Ticket)
  | .Ok (some (y, π)) => some (full y, Chain.proof π)
  | _ => none
/-- The lottery's verdicts, keys and claims in the games are what the crate's calls return. -/
theorem lottery_calls (X : Ext) (t T) (h : IsTerms t T) (a : Digest) (β) (c : Fin T.slots) (w : U32) (ρ r B) :
    w.val = c.val → IsRate r ρ → Handed B β T c → let account := Rust.fixed 32 a.val
    (∀ k p (pk π : Slice U8) K P v, bytes pk.val = .ofFn k → bytes π.val = wire p →
      verifier.PublicKey.from_bytes pk t a = ok (.Ok K) → verifier.Ticket.from_bytes π t = ok (.Ok P) → K.verify w r B P = ok v →
      verifyOf X t T k account β c ρ p = shown v) ∧
    (∀ k p, (wire p).length ≠ 32 * (1 + T.h) → verifyOf X t T k account β c ρ p = none) ∧
    ∀ (seed : Digest) K, types.Seed.from_bytes seed >>= (owner.SecretKey.generate · t a) = ok K → let s := Rust.fixed 32 seed.val
      (∀ u, owner.SecretKey.impl.public_key K = ok u → keyOf X t s account = full u.root) ∧ ∀ K', K.seek_window w = ok K' →
        (Reaches B w K' none → claimOf X t T s account β c ρ = none) ∧
        ∀ u v, Reaches B w K' (some u) → u.claim r = ok v → claimOf X t T s account β c ρ = claimed v := by
  intro hw hr hB
  refine ⟨fun k p pk π K P v h1 h2 e1 e2 e3 => ?_, fun k p n => ?_, fun seed K e => ?_⟩
  · rw [verifyOf, onSlice_bytes h1, onSlice_bytes h2, Lottery.check, arr_fixed, given_ok e1, word_eq hw, given_ok ((slot_new w).trans (by
      rw [if_pos (hw ▸ h.1 ▸ c.2)])), given_ok e2, supply_eq h hB, rate_eq hr, e3, got_shown]
  · exact (congrArg _ (refused (fun b => (Lottery.parsers b t).1 _) (slot_new _) (fun b => ((Lottery.parsers b t).2 T h).2) n _)).trans rfl
  · have e : holder X t (Rust.fixed 32 seed.val) (Rust.fixed 32 a.val) = ok K := by rw [Lottery.holder, arr_fixed, arr_fixed, e]
    refine ⟨fun u eu => ?_, fun K' e' => ⟨fun n => ?_, fun u v n ev => ?_⟩⟩
    · obtain ⟨b, eb, hb⟩ := WP.spec_imp_exists (Lottery.reads.2.2.2 u)
      rw [keyOf, e, bind_tc_ok, eu, bind_tc_ok, eb, bind_tc_ok, got_ok, fixed_of hb]; rfl
    · rw [claimOf, claimCall, e, bind_tc_ok, word_eq hw, e', bind_tc_ok, supply_eq h hB, reach_of n, bind_tc_ok]; exact got_ok _
    · rw [claimOf, claimCall, e, bind_tc_ok, word_eq hw, e', bind_tc_ok, supply_eq h hB, reach_of n, bind_tc_ok, Option.elim_some,
        rate_eq hr, ev, bind_tc_ok]
      rcases v with (_ | ⟨y, π⟩) | _ <;> exact got_ok _
/-- The premises of this pin hold where the calls compute a hash, and the run finds a candidate wherever the model has one. The
claims Parsers, Judges and Owns give the premises of the pins on trees. -/
theorem reached (g) (X : Ext) (hX : Computes g X) (t T) (h : IsTerms t T) (seed a : Digest) (β) (c : Fin T.slots) :
    ∃ (w : U32), ∃ B K K' u, w.val = c.val ∧ Handed B β T c ∧ types.Seed.from_bytes seed >>= (owner.SecretKey.generate · t a) = ok K ∧
      K.seek_window w = ok K' ∧ Reaches B w K' u ∧ let s := Rust.fixed 32 seed.val
      (u = none → T.candidate (M := Id) (T.outputs (M := Id) (onDraws g) s (ChainTree.key (M := Id) (onDraws g) T.shape s))
        (Rust.fixed 32 a.val) β c = none) := by
  obtain ⟨At, h0, hA⟩ := Lottery.owns g X hX t T h seed a
  obtain ⟨K, e, h0⟩ := WP.spec_imp_exists h0
  have hc := slot_word h c
  obtain ⟨K', e', h1⟩ := WP.spec_imp_exists ((hA β _ _ (h0 β)).2.1 (word c) (hc.symm ▸ c.2))
  have : c.val < 2 ^ 20 := h.1 ▸ c.2
  have := Nat.div_le_self c T.epoch
  have hB : Handed (supply β (c / T.epoch + 1)) β T c := ⟨rfl, by simp [supply]; omega, agrees_supply _⟩
  let rest := tail T (T.outputs (M := Id) (onDraws g) (Rust.fixed 32 seed.val)
    (ChainTree.key (M := Id) (onDraws g) T.shape (Rust.fixed 32 seed.val))) (Rust.fixed 32 a.val) β
  have run (n k z) (hz : At β k z) (l : (rest z).length = n) : ∃ u, Reaches (supply β (c / T.epoch + 1)) (word c) k u := by
    induction n using Nat.strong_induction_on generalizing k z with | _ n ih =>
    obtain ⟨⟨v, k'⟩, e, z', a', hv⟩ := WP.spec_imp_exists ((hA β _ _ hz).2.2 _ hB.2.2)
    rcases v with (_ | u) | _
    · exact ⟨_, .stop e (by simp)⟩
    · obtain ⟨u', cons, -⟩ := hv
      rcases lt_trichotomy u.slot.val (word c).val with o | o | o
      · obtain ⟨r, hr⟩ := ih _ (by rw [← l, show rest z = u' :: rest z' from cons]; simp) k' z' a' rfl
        exact ⟨r, .more e o hr⟩
      · exact ⟨_, .found e (UScalar.eq_of_val_eq o)⟩
      · exact ⟨_, .past e o⟩
    · exact ⟨_, .stop e (by simp)⟩
  obtain ⟨u, hu⟩ := run _ _ _ (h1 β) rfl
  refine ⟨_, _, K, K', u, hc, hB, e, e', hu, fun n => ?_⟩
  have := ((Main.lottery_runs g X hX t T h (Rust.fixed 32 a.val) β c).2 (Rust.fixed 32 seed.val)).2.2.2
  rw [(((lottery_calls X t T h a β c _ T.cap _ _ hc (isRate _) hB).2.2 seed K e).2 K' e').1 (n ▸ hu)] at this
  exact Option.map_eq_none_iff.1 this.symm
/-- The lottery's games read these verdicts, keys and claims. -/
theorem lottery_games (X : Ext) (t T) :
    (∀ (ι : Type) k on (l : Fin k → ι × T.Claim) z, z ∈ accepted X t T on l ↔ ∃ j, let c := l j; let u := on c.1
      z.1 = (c.1, c.2.1.val) ∧ verifyOf X t T u.1 u.2.1 u.2.2 c.2.1 c.2.2.1 c.2.2.2 = some z.2) ∧
    (∀ A, avg (fun g => errs X t T g A) = (rom Bytes).Pr do
      let s ← sample (unif Node); let (a, β, c, ρ) ← A s
      pure (∃ y π, claimOf X t T s a β c ρ = some (y, π) ∧ verifyOf X t T (keyOf X t s a) a β c ρ π ≠ some y)) ∧
    (∀ k A, avg (fun g => forks X t T g k A) = (rom Bytes).Pr ((fun σ => T.Forked (accepted X t T (fun _ => σ.1) σ.2)) <$> A)) ∧
    (∀ a N χ W k A, avg (fun g => steers (a := a) (N := N) X t T g χ W k A) =
      Terms.steersWith χ W (fun f σ => pure (accepted X t T (fun i => ((f.1.1 i).1, (f.1.1 i).2, f.2)) σ)) A) ∧
    ∀ n (account : Fin n → Node), let G := game X t T account
      G.first () = (fun s => (fun i => keyOf X t (s i) (account i), s, [])) <$> each n (fun _ => sample (unif Node)) ∧
      ∀ (s : Fin n → Node) (l : List Node), let claim i c ρ := if T.Due l c then claimOf X t T (s i) (account i) (Terms.known l) c ρ else none
        (∀ x, G.host (.inl x) (s, l) = (·, s, l) <$> call x) ∧ (∀ b, G.host (.inr (.beacon b)) (s, l) = pure ((), s, l ++ [b])) ∧
        (∀ i c, G.host (.inr (.value i c)) (s, l) = pure ((claim i c T.cap).map (·.1), s, l)) ∧
        (∀ i c ρ, G.host (.inr (.claim i c ρ)) (s, l) = pure (claim i c ρ, s, l)) ∧ ∀ a, G.last a (s, l) = pure a := by
  refine ⟨fun ι k on l z => ?_, fun A => avg_of fun g => ?_, fun k A => avg_of fun g => ?_, fun a N χ W k A => ?_,
    fun n account => ⟨rfl, fun s l => ⟨fun _ => rfl, fun _ => rfl, fun i c => ?_, fun _ _ _ => rfl, fun _ => rfl⟩⟩⟩
  · simp only [Lottery.accepted, List.reduceOption_mem_iff, List.mem_ofFn, Option.map_eq_some_iff]
    exact exists_congr fun j => ⟨fun ⟨_, e, u⟩ => u ▸ ⟨rfl, e⟩, fun ⟨u, e⟩ => ⟨_, e, Prod.ext u.symm rfl⟩⟩
  · simp only [errs, Option.mem_def, Prod.exists]
  · rw [forks, bind_pure_comp]
  · rw [Terms.steersWith, Bias.steers]; exact avg_late fun g => by simp only [steers, map_pure]
  · simp only [game]; split <;> rfl
end Lottery

/-- The scheme of a code has the code's four calls, and each claim on games speaks of that scheme. -/
theorem games {S} (c : Code S) : let S' := c.scheme; let C := fun _ : Bytes → Node => c; let E := rom Bytes
    (S'.keygen = c.keygen ∧ S'.eval = c.eval ∧ S'.prove = c.prove ∧ S'.verify = c.verify) ∧
    (∀ g, c.Fits g ↔ fixed g S.keygen = fixed g S'.keygen ∧ (∀ k s x, fixed g (S.eval k s x) = fixed g (S'.eval k s x)) ∧
      (∀ k s x a, fixed g (S.prove k s x a) = fixed g (S'.prove k s x a)) ∧ ∀ k x π, fixed g (S.verify k x π) = fixed g (S'.verify k x π)) ∧
    (∀ g, Sound c g ↔ (∀ x a, S'.gapAt (.fixed g) x a = 0) ∧ ∀ (U : S'.Users) due A,
      (S'.system U).chance (.fixed g) (Scheme.gaps U due) A = 0 ∧ (S'.system U).chance (.fixed g) (Scheme.errs U) A = 0) ∧
    (Carries S C ↔ (∀ A, S'.forks E A = S.forks E A) ∧ (∀ T A, S'.wrong E T A = S.wrong E T A) ∧
      (∀ A, S'.collides E A = S.collides E A) ∧ (∀ T A, S'.hits E T A = S.hits E T A) ∧ (∀ w A, S'.displays E w A = S.displays E w A) ∧
      (∀ m N χ w (A : S.Owner m N), S'.steers E χ w A = S.steers E χ w A) ∧
      (∀ (K B : Type) k β (key : K × B → S.In → Option S.PK) W A, Bias.steers β (fun f => Bias.accepted S'.toVerifier (key f) (k := k)) W A =
        Bias.steers β (fun f => Bias.accepted S.toVerifier (key f)) W A) ∧
      ∀ U : S.Users, let T := S.system U; let T' := S'.system U
        (∀ A, T'.real E A = T.real E A) ∧ (∀ μ A, T'.pseudorandom E μ A = T.pseudorandom E μ A) ∧
        (∀ n A, T'.chance E (T'.predicts n) A = T.chance E (T.predicts n) A) ∧
        (∀ A, T'.chance E (Scheme.lies (S := S') U) A = T.chance E (Scheme.lies U) A) ∧
        ∀ A, T'.chance E (Scheme.mauls (S := S') U) A = T.chance E (Scheme.mauls U) A) ∧
    ∀ [Fintype S.Out] [Nonempty S.Out],
      (∀ [Fintype S.In] v, Fair C v ↔ Bias.Lists S'.toVerifier v (3 / 2 ^ 256) ∧ Bias.Unbiased S'.toVerifier v (3 / 2 ^ 256)) ∧
      ∀ (U : S.Users) (M : (S.system U).Sim) ε, let μ (_ : (S.system U).Entry) := unif S.Out
        let δ A := |(S'.system U).real E A - E.Pr ((M.game μ).run A ())|
        (∀ p, Hides C U M p ε ↔ (∀ A (q d h : ℕ), Delay.Plays Sum.isLeft q d h A → δ A ≤ 2 * √(q * d * p) + h * p + ε) ∧
          ∀ A (q d h : ℕ), Delay.Plays Sum.isLeft q d h A → |(S'.system U).pseudorandom E μ A| ≤ 2 * (2 * √(q * d * p) + h * p + ε)) ∧
        ∀ P, Figures C U M ε P ↔ (∀ A (q : ℕ), (∀ i, Law.Calls Sum.isLeft (A i) q) → δ (Secrecy.only P A) ≤ q / 2 ^ 128 + ε) ∧
          ∀ (A : Attacker _ _ _ Prop) (q h : ℕ), A.Caps Sum.isLeft 1 q q h → δ (Secrecy.only P A.shadow) ≤ 2 * (q + h) / 2 ^ 64 + ε := by
  intro S' C E
  have late {K B Show : Type} β (l : K × B → Show → Prog Bytes (Nodes Bytes) Prop) A : avg (fun g => late g β l A) = Bias.late β l A :=
    avg_late fun _ => rfl
  have real (U : S'.Users) A : avg (fun g => (S'.system U).real (.fixed g) A) = (S'.system U).real E A := avg_pr _
  have test (U : S'.Users) μ A : avg (fun g => (S'.system U).pseudorandom (.fixed g) μ A) = (S'.system U).pseudorandom E μ A := avg_sub ..
  have chance (U : S'.Users) {α} (w : (S'.system U).Goal α) A :
    avg (fun g => (S'.system U).chance (.fixed g) w A) = (S'.system U).chance E w A := avg_pr _
  have displays w A : avg (fun g => S'.displays (.fixed g) w A) = S'.displays E w A := avg_pr _
  have steers m N χ w (A : S'.Owner m N) : avg (fun g => S'.steers (.fixed g) χ w A) = S'.steers E χ w A := avg_pr _
  have forks A : avg (fun g => S'.forks (.fixed g) A) = S'.forks E A := avg_pr _
  have wrong T A : avg (fun g => S'.wrong (.fixed g) T A) = S'.wrong E T A := avg_pr _
  have collides A : avg (fun g => S'.collides (.fixed g) A) = S'.collides E A := avg_pr _
  have hits T A : avg (fun g => S'.hits (.fixed g) T A) = S'.hits E T A := avg_pr _
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, fun g => ?_, fun _ => .rfl, ?_, fun v => ?_, fun U M ε => ⟨fun p => ?_, fun P => ?_⟩⟩
  · simp only [← agreeFixed _ _ _ g]
    exact ⟨fun h => ⟨h.1, h.2, h.3, h.4⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩
  · simp only [← late, ← real, ← test, ← chance, ← displays, ← steers, ← forks, ← wrong, ← collides, ← hits, Bias.steers]
    simp only [Carries, Bias.steers, ← late]; rfl
  · simp only [E, rom] at displays steers
    have allowed m N χ w (A : S'.Owner m N) μ : S'.allowed (.random fun _ => unif Node) χ w A μ = S.allowed (rom Bytes) χ w A μ := by
      simp only [Verifier.allowed, Verifier.late]; congr 3; funext x; cases x <;> rfl
    simp only [Bias.Lists, Bias.Unbiased, ← displays, ← steers, allowed]; rfl
  · simp only [← real, ← test]; rfl
  · simp only [← real]; rfl
end VrfRefine.TableVrf.Pins
