import VrfRefine.LatticeVrf.Main
import VrfRefine.LatticeVrf.Proof.WitnessCalls
/-! # The premises can be met, honest runs are accepted, and altered calls fail the claims

Wide is a fact on the machine, which Lean leaves open. -/
noncomputable section
namespace VrfRefine.LatticeVrf.Witness
open Aeneas Aeneas.Std Result Rust lattice_vrf Vrf.Lattice Vrf.Lattice.Witness Vrf.Core Aeneas.Std.WP MeasureTheory
open Common (Bytes)

/-! ## Outside calls for each table -/
/-- A hash module that reads the table g at the strings that a and b form. -/
@[reducible] def reading (g : Oracle) (a : Fin 256 → Bytes → Bytes) (b : Bytes → Input → Fin 256 → Bytes → Bytes) : Ext where
  Stream := cat1.Stream × ℕ
  KeyHash := Bytes
  InputHash := Bytes × Input
  xof t d := ok (g (a (byte t) (bytes d.val)), 0)
  fill s out := ok ((s.1, s.2 + out.val.length), .from (unbytes (read s.1 s.2 out.val.length)) (by simp [read]))
  keyHash pk := ok (bytes pk.val)
  withInput h x := ok (h, input x)
  stream h t d := ok (g (b h.1 h.2 (byte t) (bytes d.val)), 0)
@[reducible] def ideal (g : Oracle) : Ext := reading g (xofIn cat1) (hashIn cat1)
def views (g : Oracle) : Views (ideal g) g where
  At s f i := s = (f, i)
  Keyed h pk := h = pk
  Given h pk x := h = (pk, x)
  xof _ _ := (spec_ok _).2 rfl
  keyHash _ := (spec_ok _).2 rfl
  withInput _ _ _ e := (spec_ok _).2 (e ▸ rfl)
  stream _ _ _ _ _ e := (spec_ok _).2 (e ▸ rfl)
  fill _ _ _ _ e _ := (spec_ok _).2 (e ▸ ⟨rfl, by simp⟩)
/-- Each table is computed by some outside calls. -/
theorem met (g : Oracle) : Computes (ideal g) g ∧ Cached (ideal g) (eager (ideal g)) := ⟨⟨views g⟩, fun _ => rfl⟩
/-- The premises of Played on rules and calls hold together. -/
theorem premises : ∃ (rule : Rule) (X : Oracle → Ext) (D : Oracle → Cache),
    Precise cat1 rule ∧ ProvesBy rule ∧ ∀ g, Computes (X g) g ∧ Cached (X g) (D g) :=
  let ⟨rule, h⟩ := Main.proves; ⟨rule, ideal, fun g => eager (ideal g), h.1, h.2, met⟩

/-! ## Pins for the games -/
section
variable (S : Scheme Bytes Answers)
def own : Code S := ⟨S.keygen, S.eval, S.prove, S.verify⟩
/-- Code that accepts each proof with the output y, and code that gives no proof. -/
def trusting (y : S.Out) : Code S := { own S with verify := fun _ _ _ => pure (some y) }
def mute : Code S := { own S with prove := fun pk k x a => (fun r => ((none, r.1.2), r.2)) <$> S.prove pk k x a }
end
theorem trusting_hits (S y g c) : (trusting S y).scheme.hits (.fixed g) (fun _ _ => .univ) (fun _ => pure c) = 1 :=
  pr_one (Proof.whole_tabled (Proof.whole_fixed g) _) fun _ => congrArg PMF.pure (eq_true ⟨y, rfl, trivial⟩)
theorem mute_gaps (S g x a) : (mute S).scheme.gapAt (.fixed g) x a = 1 :=
  pr_one (Proof.whole_tabled (Proof.whole_fixed g) _) fun g => fixed_sure g (Common.Hop.leaves_true _) fun _ _ =>
    fixed_sure g (Common.Hop.leaves_true _) fun _ _ => by
      rw [mute, bind_map_left]; exact fixed_sure g (Common.Hop.leaves_true _) fun _ _ => congrArg PMF.pure (eq_self true)
theorem mean_one : meanOf (fun _ => 1) = 1 := by simp [meanOf]
/-- A scheme's own code has the scheme's values. -/
theorem own_same (S : Scheme Bytes Answers) : SameVerdicts (fun _ => own S) ∧ SameOwners fun _ => own S :=
  ⟨verdicts_of fun _ _ _ _ _ => rfl, owners_of (fun _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl) fun _ _ _ _ _ => rfl⟩
/-- Other code has other values. -/
theorem other_differs (rule : Rule) : (∀ y, ¬ SameVerdicts fun _ => trusting (scheme cat1 rule) y) ∧
    (Precise cat1 rule → ¬ SameOwners fun _ => mute (scheme cat1 rule)) := by
  let x : Input := ⟨[], by simp⟩
  refine ⟨fun y h => ?_, fun hr h => ?_⟩
  · have := h.2.2.2.1 (fun _ _ => .univ) fun _ => pure ([], x, [])
    rw [hits, funext fun g => trusting_hits _ y g _, mean_one] at this
    exact one_ne_zero (this.trans (empty_hits (by decide +kernel) rule x))
  · have := h.1 x 0
    rw [gapAt, funext fun g => mute_gaps _ g _ _, mean_one] at this
    exact absurd (this.trans_le (theorem3.2.2.2.1.1 rule hr x 0)) (by norm_num)

/-! ## Runs -/
/-- The zero key, and the proof with a zero body and the longest claim of ones. -/
def Blank (pk π : Slice U8) : Prop := bytes pk.val = zeroKey cat1 ∧ bytes π.val = blank cat1 1
theorem blank_exists : ∃ pk π, Blank pk π :=
  let ⟨pk, e⟩ := key_slice; let ⟨π, e'⟩ := proof_slice _ List.length_replicate; ⟨pk, π, e, e'⟩
/-- The verifier accepts the blank proof at the table of zeros, and refuses it at the table of 255s. -/
theorem blank_runs : (∃ pk π, Blank pk π) ∧ ∀ (X : Ext) (D : Cache), Cached X D → ∀ pk x π, Blank pk π →
    (Computes X (fun _ _ => 0) → verifies pk x π ⦃ o => o = some fun _ => 0 ⦄) ∧
    (Computes X (fun _ _ => 255) → verifies pk x π ⦃ o => o = none ⦄) :=
  ⟨blank_exists, fun X D hD pk x π ⟨e, e'⟩ =>
    ⟨fun hX => gives (f := id) (Main.verifies X D _ hX hD pk x π) (by rw [e, e']; exact blank_zero blankProofs.1 _),
    fun hX => gives (f := id) (Main.verifies X D _ hX hD pk x π) (by rw [e, e']; exact blank_top blankProofs.1 (by decide) (by decide) _)⟩⟩
/-- The premises of Refuses hold together, and both errors occur. -/
theorem refusals : ∀ e ∈ [error.Error.ChallengeMismatch, .BodyEncoding], ∃ g pk π, ∀ (X : Ext) (D : Cache), Computes X g → Cached X D →
    ∀ x, ∃ k p, keys.PublicKey.from_bytes pk = ok (.Ok k) ∧ verify.Proof.from_bytes π = ok (.Ok p) ∧
      verify.PublicKey.verify k x p = ok (.Err e) := by
  obtain ⟨pk, π, ek, ep⟩ := blank_exists
  obtain ⟨body, l, d⟩ := padded_body
  obtain ⟨π', ep'⟩ := proof_slice body l
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨⟨fun _ _ => 255, pk, π, fun X D hX hD x => refusal hX hD x ek ep List.length_replicate
      (by rw [ek, ep]; exact blank_top blankProofs.1 (by decide) (by decide) _) fun K => (if_pos (blankProofs.1.2.1 K).1).symm⟩,
    fun _ _ => 0, pk, π', fun X D hX hD x => refusal hX hD x ek ep' l
      (by rw [ep']; exact rest_refused _ _ _ _ _ l fun K => by rw [(d K).1]; decide) fun K => (if_neg (by rw [(d K).1]; decide)).symm⟩
/-- For each input and rnd, at some table and seed the prover returns a proof, which verifies with the output of Evaluate. -/
theorem honest (x : Slice U8) (rnd : Word) : ∃ g seed, ∀ (X : Ext) (D : Cache), Computes X g → Cached X D → ∃ (pk π : Slice U8) (y : Output),
    publicKey seed = ok (bytes pk.val) ∧ proves seed x rnd = ok (some (bytes π.val)) ∧ evaluates seed x = ok y ∧
      verifies pk x π = ok (some y) := by
  obtain ⟨rule, hr, hp⟩ := Main.proves
  obtain ⟨g, seed, b, run⟩ := some_run (e := 131) theorem3.2.2.2.1.1 hr (input x) (fixed 32 rnd.val)
  refine ⟨g, arr 32#usize seed, fun X D hX hD => ?_⟩
  obtain ⟨o, eo, ho⟩ := spec_imp_exists (hp X D g hX hD (arr 32#usize seed) x rnd)
  obtain ⟨l, -, hl⟩ := spec_imp_exists ho
  rw [show fixed 32 (arr 32#usize seed).val = seed from fixed_arr 32#usize seed] at hl
  obtain rfl : o = some b := first_of hl run
  obtain ⟨pk, ek, -⟩ := spec_imp_exists (Main.generates X D g hX hD (arr 32#usize seed)).1
  obtain ⟨k, rfl⟩ := key_bytes ek
  obtain ⟨π, rfl⟩ := proof_bytes eo
  obtain ⟨y, ey, v⟩ := spec_imp_exists (Main.correct X D g hX hD _ x rnd k π ek eo)
  exact ⟨k, π, y, ek, eo, ey, v⟩

/-! ## Altered verifiers -/
section
variable [X : Ext] [D : Cache]
abbrev Check := keys.PublicKey → Slice U8 → verify.Proof → Result (core.result.Result function.Output error.Error)
/-- PublicKey::verify, where the flags keep the test that the body is used up and the test of the challenge. -/
def lax (rest test : Bool) : Check := fun k x p => do
  let (r, z, exhausted) ← verify.decode k p.body
  if exhausted || !rest then
    let h ← function.HashedInput.new k x
    let m ← expand.message.first_message k h p.claim r.c z
    let c ← expand.message.challenge h m
    let b ← expand.message.Challenge.is_answered_by c r.c
    if b || !test then
      let a ← claim.Claim.impl.centres p.claim
      let o ← function.HashedInput.output h a
      ok (.Ok o)
    else ok (.Err .ChallengeMismatch)
  else ok (.Err .BodyEncoding)
/-- `verifies`, with v for PublicKey::verify. -/
def verifiesBy (v : Check) (pk x π : Slice U8) : Result (Option Output) := do
  let k ← keys.PublicKey.from_bytes pk
  match k with
  | .Ok k => do
    let p ← verify.Proof.from_bytes π
    match p with
    | .Err _ => ok none
    | .Ok p => do
      let r ← v k x p
      match r with
      | .Ok y => do let b ← y.as_bytes; ok (some (fixed 32 b.val))
      | .Err _ => ok none
  | .Err _ => ok none
end
def VerifiesBy (v : [Ext] → [Cache] → Check) : Prop := Always fun g => ∀ pk x π,
  verifiesBy v pk x π ⦃ o => Common.fixed g (verify cat1 (bytes pk.val) (input x) (bytes π.val)) = .pure o ⦄
/-- With both tests the form is the claim Verifies. -/
theorem lax_is : VerifiesBy (lax true true) = Verifies := by
  have (X : Ext) (D : Cache) : lax true true = verify.PublicKey.verify := by
    funext k x p; simp only [lax, verify.PublicKey.verify, Bool.not_true, Bool.or_false]
  simp only [VerifiesBy, this]; rfl
theorem lax_accepts {X : Ext} {D : Cache} {g} (hX : Computes X g) (hD : Cached X D) (rest test : Bool) {pk π : Slice U8} (x) {body} (ek : bytes pk.val = zeroKey cat1)
    (ep : bytes π.val = body ++ flatClaim cat1 1) (l : body.length = cat1.body) (h1 : rest → ∀ K : Head cat1, (decode cat1.tables K body).2 = 0)
    (h2 : test → ∀ (K : Head cat1) m j, (decode cat1.tables K body).1.1 j % 2 = challenge (g m) j) : verifiesBy (lax rest test) pk x π ⦃ o => o ≠ none ⦄ := by
  obtain ⟨V⟩ := hX
  unfold verifiesBy
  step with from_bytes_spec V hD pk as ⟨k, hk⟩
  rcases k with k | e
  swap; · exact absurd (ek ▸ blankProofs.1.1) hk.1
  step with proof_from_bytes_spec π as ⟨p, hp⟩
  rw [ep, show (_ : Bytes).take 852 = _ from (parts _ _ l).1, show (_ : Bytes).drop 852 = _ from (parts _ _ l).2] at hp
  rcases p with p | e
  swap; · exact absurd blankProofs.1.2.2.1 hp.1
  replace hk := hk.2
  generalize Head.read cat1 _ _ = K, Binding.read cat1 _ _ = K7 at hk
  refine spec_bind (Pₘ := fun r => ∃ y, r = .Ok y) ?_ (by rintro _ ⟨y, rfl⟩; simp [function.Output.as_bytes])
  unfold lax
  step with decode_spec V hk p.body as ⟨r, y, b, g1, g2, g3, g4⟩
  have h1 (h) := h1 h K
  have h2 (h) := h2 h K
  rw [hp.1] at g1 g3 g4
  generalize decode cat1.tables K body = M at *
  rw [if_pos (by cases rest; exacts [by simp, by simp [g4.2 (h1 rfl)]])]
  step with input_new_spec V k _ hk.hash x as ⟨h, hi⟩
  step with first_message_spec V hk hi hp.2 r.c _ g1.ec y g2 as ⟨m, _, _⟩
  step with challenge_spec V hi m as ⟨ch, hch⟩
  step with answered_spec ch _ hch r.c _ g1.ec as ⟨a, ha⟩
  rw [if_pos (by cases test; exacts [by simp, by simp [ha.2 (h2 rfl _)]])]
  unfold lattice_vrf.claim.Claim.impl.centres
  step with output_spec V hi p.claim.centres (by rw [hp.2.centres]; exact hp.2.facts.2.2.2) as ⟨o, _⟩
  exact ⟨o, rfl⟩
theorem differs {v : [Ext] → [Cache] → Check} (g : Oracle) (pk π : Slice U8) {o} (p : Option Output → Prop) (n : ¬ p o)
    (m : ∀ x, Common.fixed g (verify cat1 (bytes pk.val) x (bytes π.val)) = .pure o)
    (h : ∀ x, verifiesBy (X := ideal g) (@v (ideal g) (eager (ideal g))) pk x π ⦃ p ⦄) : ¬ VerifiesBy v := fun all => by
  obtain ⟨a, e, ha⟩ := spec_imp_exists (gives (f := id) (all _ _ g (met g).1 (met g).2 pk pk π) (m _))
  exact n (ha ▸ (spec_ok _).1 (e ▸ h pk))
/-- A verifier that refuses all proofs. -/
theorem must_accept (e : error.Error) : ¬ VerifiesBy fun _ _ _ => ok (.Err e) := by
  obtain ⟨pk, π, ek, ep⟩ := blank_exists
  refine differs (fun _ _ => 0) pk π (· = none) (Option.some_ne_none _) (fun x => by rw [ek, ep]; exact blank_zero blankProofs.1 _) fun x => ?_
  unfold verifiesBy
  refine spec_bind (Main.parsesKeys _ _ _ (met _).1 (met _).2 pk) fun k _ => ?_
  cases k
  · exact spec_bind (Main.parsesProofs π) fun p _ => by cases p <;> simp
  · simp
/-- A verifier that does not test the challenge. -/
theorem must_test : ¬ VerifiesBy (lax true false) := by
  obtain ⟨pk, π, ek, ep⟩ := blank_exists
  exact differs (fun _ _ => 255) pk π (· ≠ none) (· rfl) (fun x => by rw [ek, ep]; exact blank_top blankProofs.1 (by decide) (by decide) _)
    fun x => lax_accepts (met _).1 (met _).2 _ _ x ek ep List.length_replicate (fun _ K => (blankProofs.1.2.1 K).1) fun h => nomatch h
/-- A verifier that does not test that the body is used up. -/
theorem must_exhaust : ¬ VerifiesBy (lax false true) := by
  obtain ⟨body, l, d⟩ := padded_body
  obtain ⟨pk, ek⟩ := key_slice
  obtain ⟨π, ep⟩ := proof_slice body l
  exact differs (fun _ _ => 0) pk π (· ≠ none) (· rfl) (fun x => by rw [ep]; exact rest_refused _ _ _ _ _ l fun K => by rw [(d K).1]; decide)
    fun x => lax_accepts (met _).1 (met _).2 _ _ x ek ep l (fun h => nomatch h) fun _ K m j => by rw [(d K).2, challenge_zero]; rfl

/-! ## Altered outside calls -/
theorem first_byte {g g' a b} (V : Views (reading g' a b) g) {f f'} (h : V.At (f, 0) f' 0) : f ⟨0, by decide⟩ = f' ⟨0, by decide⟩ := by
  have := ((spec_ok _).1 (V.fill _ _ _ (.from [0#u8] (by have := usize_big; simp; omega)) h (by simp))).2
  simpa [read, show 0 < cat1.stream by decide] using this
theorem reads {g a b} (h : Computes (reading g a b) g) : let e : Slice U8 := .from [] (by simp); let z := ⟨0, by decide⟩
    (∀ t, g (a (byte t) []) z = g (xofIn cat1 (byte t) []) z) ∧ ∀ t, g (b [] (input e) (byte t) []) z = g (hashIn cat1 [] (input e) (byte t) []) z := by
  obtain ⟨V⟩ := h
  intro e z
  have n : bytes e.val = [] := by simp [e]
  exact ⟨fun t => n ▸ first_byte V ((spec_ok (_, 0)).1 (V.xof t e)), fun t => n ▸ first_byte V ((spec_ok (_, 0)).1
    (V.stream (bytes e.val, input e) _ _ t e ((spec_ok (_, _)).1 (V.withInput (bytes e.val) _ e ((spec_ok (p := fun h => V.Keyed h _) _).1 (V.keyHash e))))))⟩
/-- Hash modules that drop the tag of XOF, the tag of H, or the length of the input. -/
theorem must_separate : (∃ g, ¬ Computes (reading g (fun _ => xofIn cat1 0) (hashIn cat1)) g) ∧
    (∃ g, ¬ Computes (reading g (xofIn cat1) fun pk x _ => hashIn cat1 pk x 0) g) ∧
    ∃ g, ¬ Computes (reading g (xofIn cat1) fun pk x t d => xofIn cat1 3 (pk ++ x.1 ++ t :: d)) g :=
  ⟨⟨fun m _ => m.getLastD 0, fun h => absurd ((reads h).1 1#u8) (by simp [xofIn, byte])⟩,
   ⟨fun m _ => m.getLastD 0, fun h => absurd ((reads h).2 1#u8) (by simp [hashIn, xofIn, byte, toLE, input])⟩,
   ⟨fun m _ => Fin.ofNat 256 m.length, fun h => absurd ((reads h).2 0#u8) (by simp [hashIn, xofIn, toLE, input])⟩⟩
/-- Without the length, two inputs reach the hash as one string. -/
theorem length_separates : ¬ ∀ (pk pk' : Bytes) (x x' : Input) t t' d d', pk.length = pk'.length →
    xofIn cat1 3 (pk ++ x.1 ++ t :: d) = xofIn cat1 3 (pk' ++ x'.1 ++ t' :: d') → pk = pk' ∧ x = x' ∧ t = t' ∧ d = d' := fun h =>
  nomatch (h [] [] ⟨[0], by simp⟩ ⟨[], by simp⟩ 0 0 [] [0] rfl rfl).2.2.2
/-- A cache that returns the next matrix. -/
theorem must_index (X : Ext) (g : Oracle) (h : Computes X g) : ¬ Cached X ⟨fun i => i + 1#usize >>= (eager X).shared⟩ := fun c => by
  obtain ⟨V⟩ := h
  obtain ⟨m, e, hm⟩ := spec_imp_exists (shared_spec (D := eager X) V (fun _ => rfl) 1#usize (by simp))
  have := shared_spec (D := ⟨_⟩) V c 0#usize (by simp)
  obtain ⟨n, en, hn⟩ := spec_imp_exists (Usize.add_spec (x := 0#usize) (y := 1#usize) (by scalar_tac))
  obtain rfl : n = 1#usize := UScalar.eq_of_val_eq (by simpa using hn)
  simp only [cache.shared] at e this
  rw [en, bind_tc_ok, e, spec_ok] at this
  exact absurd (this.1.symm.trans hm.1) (by decide)

/-! ## Members -/
/-- Each type that a statement quantifies has a member. Attackers are those of Vrf.Lattice.Witness.attackers. -/
theorem inhabited : (Nonempty Ext ∧ Nonempty Cache ∧ Nonempty Oracle ∧ Nonempty Word ∧ Nonempty (Slice U8) ∧ Nonempty verify.Proof ∧
      Nonempty function.Output ∧ Nonempty Rule ∧ Nonempty Seed ∧ Nonempty Input ∧ Nonempty (Shared cat1) ∧ Nonempty (SecretKey cat1)) ∧
    (∀ (X : Ext) g, Computes X g → Nonempty keys.PublicKey ∧ Nonempty keys.SecretKey) ∧
    ∀ S : Scheme Bytes Answers, Nonempty (Code S) ∧ Nonempty S.Truth ∧ Nonempty S.Users ∧ (∀ m N, Nonempty (S.Owner m N)) ∧
      ∀ U : S.Users, Nonempty (S.system U).Tester ∧ ∀ α, Nonempty α → Nonempty ((S.system U).Player α) ∧ Nonempty (Hashing cat1 α) := by
  have w : Word := .repeat _ 0#u8
  have c : claim.Claim := ⟨.new _, .repeat _ default⟩
  refine ⟨⟨⟨crate⟩, ⟨eager crate⟩, ⟨shake⟩, ⟨w⟩, ⟨.new _⟩, ⟨.repeat _ 0#u8, c⟩, ⟨w⟩, ⟨exactRule cat1⟩, ⟨0⟩, ⟨[], by simp⟩,
    ⟨sharedOf shake⟩, ⟨keyOf shake 0⟩⟩, fun X g h => ?_, fun S => ⟨⟨own S⟩, ⟨fun _ _ => pure none, fun _ _ => trivial⟩, ⟨S.lasting 1⟩,
    fun _ _ => ⟨fun _ => pure fun _ => none⟩, fun _ => ⟨⟨fun _ => pure True⟩, fun _ ⟨a⟩ => ⟨⟨fun _ => pure a⟩, ⟨pure a⟩⟩⟩⟩⟩
  obtain ⟨k, -⟩ := spec_imp_exists (Main.handsOver X (eager X) g h (fun _ => rfl) w (.new _) w)
  exact ⟨⟨k.public⟩, ⟨k⟩⟩
end VrfRefine.LatticeVrf.Witness
