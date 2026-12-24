import Vrf.Symmetric.Statement.QuantumSecrecy
import Vrf.Qrom.Played
import Vrf.Qrom.Normal
import Vrf.Core.Main
import Vrf.Symmetric.Proof.Ends
/-! # The teller, the simulator and the holder of H′ keep a quantum player's counts -/
noncomputable section
namespace Vrf.Symmetric
open Classical Vrf.Core Function Vole Qrom
open Common hiding right
open Quantum (Code Tabled)
open Nizk (World own Asker Ask rom)
variable {G Z Q Q' Y α β σ I J : Type} {RG : G → Type} {V : Z → Type} {A : Q → Type} {A' : Q' → Type}

theorem own_of_calls {a : Q → Bool} {o : Q' → Bool} {h : (x : Q) → σ → Prog Q' A' (A x × σ)} {w : ℕ}
    (hw : ∀ x s, ¬ a x → Law.Calls o (h x s) w) {p : Prog Q A α} {n} (c : Law.Calls (!a ·) p n) (s : σ) : Law.Own a o h p s (w * n) := by
  induction p generalizing s n with
  | ret b => trivial
  | draw d k ih => exact fun b hb => ih b (c b hb) s
  | ask x k ih =>
    have c₁ := c.1; have c₂ := c.2
    rw [Law.Own]; split_ifs with u
    · simp only [u, Bool.not_true, Bool.toNat_false, Nat.sub_zero] at c₂; exact fun r => ih r (c₂ r) s
    · simp only [u, Bool.not_false, Bool.toNat_true] at c₁ c₂
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' c₁
      refine Law.spends_of_calls (hw x s u) (by rw [Nat.mul_succ]; omega) fun r m l => (ih r.1 (c₂ _) r.2).mono ?_
      rw [Nat.mul_succ] at l; simp only [Nat.add_sub_cancel] at l ⊢; omega
/-- Code around a counted program, which spends r calls at first and w for each message. -/
theorem counted_code [Nonempty β] [∀ x, Nonempty (A x)] (c : Code I A α J A' β) {p : I → Prog Q A α} {a o a' o' j q d h k r w n}
    (i : J → I) (hp : ∀ i, Counted a o j q d h (p i)) (hn : Sends a p n)
    (oracle : ∀ x s, a x → ∃ f, Reads a' o' f (if o x then k else 0) ∧ c.host x s = (·, s) <$> f)
    (first : ∀ y, Law.Calls o' (c.first y) r ∧ Leaves (·.1 = i y) (c.first y)) (msg : ∀ x s, ¬ a x → Law.Calls o' (c.host x s) w)
    (last : ∀ b s, Law.Calls o' (c.last b s) 0) (y : J) : Counted a' o' (j * k) q d (r + w * n + k * h) (c.run p y) := by
  let c' : Code Unit A α Unit A' β := ⟨c.σ, fun _ => (fun u => ((), u.2)) <$> c.first y, c.host, c.last⟩
  have := playing.2.1 Unit Unit _ _ _ _ A A' (fun _ => p (i y)) c' a o a' o' j q d h k r (w * n) 0
    ((playing.1 ..).2.2.2.1 _ (hp (i y))) oracle (fun _ => Law.spends_map.2 (Law.spends_of_calls (first y).1 le_rfl fun u _ _ =>
      own_of_calls msg (hn _) _)) last
  refine (((playing.1 ..).2.2.2.2 _ this).1 ()).same (.of_eq ?_)
  simp only [Code.run, c', bind_map_left]
  exact Nizk.bind_congr_leaves (first y).2 fun u e => by rw [e]
/-- The premises of counted_code, with one counted call for each counted call. -/
structure Lifting (c : Code I A α J A' β) (a o : Q → Bool) (a' o' : Q' → Bool) (i : J → I) (r w : ℕ) : Prop where
  oracle : ∀ x s, a x → ∃ f, Reads a' o' f (if o x then 1 else 0) ∧ c.host x s = (·, s) <$> f
  first : ∀ y, Law.Calls o' (c.first y) r ∧ Leaves (·.1 = i y) (c.first y)
  (msg : ∀ x s, ¬ a x → Law.Calls o' (c.host x s) w) (last : ∀ b s, Law.Calls o' (c.last b s) 0)
theorem Lifting.counted [Nonempty β] [∀ x, Nonempty (A x)] {c : Code I A α J A' β} {a o a' o' i r w} (u : Lifting c a o a' o' i r w)
    {p : I → Prog Q A α} {j q d h n} (hp : ∀ i, Counted a o j q d h (p i)) (hn : Sends a p n) (y : J) :
    Counted a' o' j q d (r + w * n + h) (c.run p y) := by
  simpa only [mul_one, one_mul] using counted_code c i hp hn u.oracle u.first u.msg u.last y
theorem Lifting.played [Nonempty β] [∀ x, Nonempty (A x)] {c : Code I A α J A' β} {a o a' o' i r w} (u : Lifting c a o a' o' i r w)
    {p : I → Prog Q A α} {j q d h n} (hp : Qrom.Played a o j q d h p) (hn : Sends a p n) : Qrom.Played a' o' j q d (r + w * n + h) (c.run p) := by
  simpa only [mul_one, one_mul, add_zero] using playing.2.1 _ _ _ _ _ _ A A' p c a o a' o' j q d h 1 r (w * n) 0 hp u.oracle
    (fun y => Law.spends_of_calls (u.first y).1 le_rfl fun _ _ _ => own_of_calls u.msg (hn _) _) u.last
theorem reads_of {a o : Q → Bool} {p : Prog Q A α} {f : (x : Q) → Prog Q' A' (A x)} {a' o' : Q' → Bool} {j} (n : NoDraw p)
    (c : Law.Calls o p j) (hf : ∀ x, Reads a' o' (f x) (o x).toNat) : Reads a' o' (p.via f) j := by
  induction p generalizing j with
  | ret b => trivial
  | draw => exact n.elim
  | ask x k ih => exact ((hf x).bind fun r => ih r (n r) (c.2 r)).mono (by have := c.1; omega)
theorem counted_less {a o m : Q → Bool} (hm : ∀ x, m x → o x) {p : Prog Q A α} {j q d h} (c : Counted a o j q d h p) : Counted a m j q d h p := by
  have r {γ : Type} {f : Prog Q A γ} {j} (u : Reads a o f j) : Reads a m f j := by
    induction f generalizing j with
    | ret => trivial
    | draw => exact u.elim
    | ask x k ih =>
      have : (m x).toNat ≤ (o x).toNat := by have := hm x; cases h1 : m x <;> cases h2 : o x <;> simp_all
      exact ⟨u.1, this.trans u.2.1, fun y => (ih y (u.2.2 y)).mono (by omega)⟩
  obtain ⟨B, b, e⟩ := c
  exact ⟨B, ⟨b.1, fun i => (caps_mark (b.2 i) hm).mono (fun _ => r) le_rfl le_rfl le_rfl⟩, e⟩
namespace Told
variable (D : Told RG V) {up : (c : G ⊕ Z) → Prog Q A (Two RG V c)} {test : Bits D.S.Label → Prog Q A (Option D.F.Key)} {a o : Q → Bool}
instance [∀ g, Nonempty (RG g)] [∀ z, Nonempty (V z)] (c) : Nonempty (Two (Two RG V) D.values.Reply c) := by
  rcases c with (c | c) | e | (_ | _) | p
  exacts [inferInstance, inferInstance, ⟨none⟩, ⟨(none, ())⟩, ⟨none⟩, ⟨()⟩]
/-- A query makes one test at most, and one call of a hash. -/
theorem reads_query {m : G → Bool} {u v : ℕ} (hz : ∀ z, Reads a o (up (.inr z)) u) (ht : ∀ δ, Reads a o (test δ) v)
    (hg : ∀ g, Reads a o (up (.inl g)) (m g).toNat) (hw : ∀ s k, Law.Calls m (D.F.witness s k) 0) (l z) :
    Reads a o ((D.T.query l z).via (D.answer up test)) (v + u) := by
  unfold Ops.Tells.query
  split
  · trivial
  split
  · rw [via_call]; exact (hz z).mono (Nat.le_add_left ..)
  rename_i m' δ _
  rw [via_bind, via_call]
  refine Reads.bind (j := v) (n := u) (Reads.bind (n := 0) (ht δ) fun | none => trivial | some k => .map ?_ _) fun w => ?_
  · rw [left, via_via]
    exact reads_of (a := fun _ => true) (D.F.plain.2.2.2 ..) (hw ..) fun g => by rw [via_call]; exact hg g
  · cases w.bind (D.T.tell m' · z)
    exacts [by rw [Option.elim_none, via_call]; exact hz z, trivial]
/-- A request for a proof calls G for the statement, and then the hashes. -/
theorem calls_proof {m : G → Bool} {w} (hz : ∀ z, Law.Calls o (up (.inr z)) 0) (hg : ∀ g, Law.Calls o (up (.inl g)) (m g).toNat)
    {pk d x y} (hw : Law.Calls m (D.F.claim pk d x y) w) (l) : Law.Calls o (D.proof up test pk d x y l) w := by
  refine Hop.calls_add (m := 0) ?_ fun t => Law.calls_map.2 ?_
  · rw [left, via_via]; simpa using Hop.calls_via (k := 1) hw fun g => by rw [one_mul]; exact hg g
  unfold Ops.Tells.host
  dsimp only
  split
  · trivial
  simp only [via_bind, via_call, answer, pure_bind, via_via, via_pure]
  exact Hop.calls_add (m := 0) (n := 0) (Nizk.calls_via_zero hz _) fun _ => trivial
theorem still (ω η) : (D.sim ω).Still (fun _ => η) 1 := by
  refine ((systemPlayed _ Prop _ D.values (fun a _ => pure a) (fun _ => η) true).2.2.2.2 (D.sim ω) 1).1 ?_ (·.elim)
  rintro (g | z) t
  · exact ⟨_, by exact ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
  refine ⟨_, ?_, rfl⟩
  unfold oracle Ops.Tells.query
  dsimp only
  split
  · trivial
  split <;> exact ⟨rfl, one_pos, fun _ => trivial⟩
end Told
section
variable (D : Told RG V)
theorem teller_up {o} (c : G ⊕ Z) {k} (u : (o (.inl c)).toNat ≤ k) :
    Reads D.F.keyed.tested.mark o (left (R' := D.F.keyed.tested.Reply) (call (R := Two RG V) c)) k := ⟨rfl, u, fun _ => trivial⟩
theorem teller_msg {o : _ → Bool} {m : G → Bool} {w u} (hz : ∀ z, o (.inl (.inr z)) = false) (hg : ∀ g, o (.inl (.inl g)) = m g)
    (ho : ∀ x, (o (.inr (.output x))).toNat ≤ u) (hw : ∀ pk c x y, Law.Calls m (D.F.claim pk c x y) w) (x s) (hx : ¬ Sum.isLeft x) :
    Law.Calls o (D.teller.host x s) (u + w) := by
  rcases x with x | e | (⟨_, x, _⟩ | _) | p
  · exact (hx rfl).elim
  · exact ⟨(ho _).trans (Nat.le_add_right ..), fun _ => trivial⟩
  · exact Hop.calls_add (p := right (call _)) ⟨ho _, fun _ => trivial⟩ fun _ => Law.calls_map.2
      (D.calls_proof (fun z => by exact ⟨by simp [hz], fun _ => trivial⟩) (fun g => by exact ⟨by simp [hg], fun _ => trivial⟩) (hw ..) _)
  · trivial
  · exact p.elim
theorem teller_first {o : _ → Bool} {m r} (hm : ∀ c, o (.inl c) = m c) (pk) (u : Law.Calls m (D.F.read pk) r) :
    Law.Calls o (D.teller.first pk) r ∧ Leaves (·.1 = fun _ => pk) (D.teller.first pk) :=
  ⟨Hop.calls_add (m := 0) (Proof.calls_left.2 (by rwa [show o ∘ .inl = m from funext hm])) fun _ => trivial,
    Hop.leaves_bind (Hop.leaves_true _) fun _ _ => rfl⟩
theorem teller_tests : Lifting D.teller Sum.isLeft onZ D.F.keyed.tested.mark tests (fun pk _ => pk) 0 (0 + 0) := by
  refine ⟨?_, fun pk => teller_first D (m := fun _ => false) (fun _ => rfl) pk (calls_none _ fun _ => rfl),
    teller_msg D (m := fun _ => false) (fun _ => rfl) (fun _ => rfl) (fun _ => le_rfl) fun _ _ _ _ => calls_none _ fun _ => rfl, fun _ _ => trivial⟩
  rintro ((g | z) | x) s hx
  · exact ⟨_, teller_up D _ le_rfl, rfl⟩
  · exact ⟨_, D.reads_query (m := fun _ => false) (u := 0) (v := 1) (fun _ => teller_up D _ le_rfl) (fun _ => by exact ⟨rfl, le_rfl, fun _ => trivial⟩)
      (fun _ => teller_up D _ le_rfl) (fun _ _ => calls_none _ fun _ => rfl) _ z, rfl⟩
  · cases hx
theorem teller_hashes {o r w} (hr : ∀ pk, Law.Calls (Sum.elim o fun _ => false) (D.F.read pk) r) (hw : ∀ pk c x y, Law.Calls o (D.F.claim pk c x y) w)
    (h0 : ∀ s k, Law.Calls o (D.F.witness s k) 0) : Lifting D.teller Sum.isLeft (onG o) D.F.keyed.tested.mark (hashes o) (fun pk _ => pk) r (1 + w) := by
  refine ⟨?_, fun pk => teller_first D (fun | .inl _ => Bool.or_false _ | .inr _ => rfl) pk (hr pk),
    teller_msg D (fun _ => rfl) (fun _ => Bool.or_false _) (fun _ => le_rfl) hw, fun _ _ => trivial⟩
  rintro ((g | z) | x) s hx
  · exact ⟨_, teller_up D _ (by cases e : o g <;> simp [hashes, onG, asks, e]), rfl⟩
  · exact ⟨_, D.reads_query (m := o) (u := 0) (v := 0) (fun _ => teller_up D _ le_rfl) (fun _ => by exact ⟨rfl, le_rfl, fun _ => trivial⟩)
      (fun g => teller_up D _ (by simp [hashes, onG, asks])) h0 _ z, rfl⟩
  · cases hx
end
theorem tellerLifts : TellerLifts := fun G Z RG V _ _ _ _ D _ _ ok _ A j q d h n hn => by
  intro B a
  refine ⟨fun pk => ?_, fun hA pk => by simpa using (teller_tests D).counted hA hn pk,
    fun o r w hA hr hw h0 pk => (teller_hashes D hr hw h0).counted hA hn pk⟩
  refine Law.calls_mono (Hop.calls_add (teller_first D (m := fun _ => false) (fun _ => rfl) pk (calls_none _ fun _ => rfl)).1 fun y =>
    Hop.calls_add (m := 0) (Nizk.calls_serve_one (k := 1) (fun x s => ?_) (hn _) _) fun _ => trivial) (by omega)
  rcases x with c | x
  · refine Law.calls_map.2 ?_
    rcases c with g | z
    exacts [⟨le_rfl, fun _ => trivial⟩, (D.reads_query (a := a) (m := fun _ => false) (u := 0) (v := 0) (fun _ => teller_up D _ le_rfl)
      (fun _ => by exact ⟨rfl, le_rfl, fun _ => trivial⟩) (fun _ => teller_up D _ le_rfl) (fun _ _ => calls_none _ fun _ => rfl) _ z).calls]
  · exact teller_msg D (m := fun _ => false) (u := 1) (w := 0) (fun _ => rfl) (fun _ => rfl) (fun _ => le_rfl)
      (fun _ _ _ _ => calls_none _ fun _ => rfl) _ s nofun
theorem holder_lift {m : ℕ} {W P K SK : Type} {F : Frame RG V W K} {rel : F.St → W → Prop} (Γ : Nizk.System rel V P K) (gen key)
    (prove : SK → F.St → W → Prog Z V (Option P)) (μ : PMF Y) {o} (ho : ∀ c, o (.inr c) = false) :
    Lifting (codeOf (Normal.toValues (S := (F.owned Γ SK gen key prove).system ((F.owned Γ SK gen key prove).lasting m false true)) id Normal.named μ))
      Sum.isLeft (belowOuter o) (Sum.elim Sum.isLeft all) (Sum.elim o fun _ => false) id 0 0 := by
  refine ⟨?_, fun _ => ⟨trivial, rfl⟩, ?_, fun _ _ => trivial⟩
  · rintro ((c | z) | x) s hx
    · exact ⟨left (left (call c)), ⟨rfl, by cases e : o (.inl c) <;> simp [belowOuter, e], fun _ => trivial⟩, rfl⟩
    · exact ⟨right (call z), ⟨rfl, Nat.zero_le _, fun _ => trivial⟩, rfl⟩
    · cases hx
  · rintro (x | e | x | p) s hx
    · exact (hx rfl).elim
    · exact Law.calls_map.2 ⟨(congrArg _ (ho _)).le, fun | none => trivial | some _ => ⟨Nat.zero_le _, fun _ => trivial⟩⟩
    · exact Law.calls_map.2 ⟨(congrArg _ (ho _)).le, fun _ => trivial⟩
    · exact p.elim
theorem holder_counts {m : ℕ} [∀ g, Finite (RG g)] [∀ g, Nonempty (RG g)] [∀ z, Finite (V z)] [∀ z, Nonempty (V z)] {W P K SK : Type} {F : Frame RG V W K}
    {rel : F.St → W → Prop} (Γ : Nizk.System rel V P K) (gen key) (prove : SK → F.St → W → Prog Z V (Option P)) (μ : PMF Y)
    (A : (((F.owned Γ SK gen key prove).hashed Y).system ((F.owned Γ SK gen key prove).lasting m false true)).Player Prop) (n) (hn : Sends Sum.isLeft A n) :
    let B : ((F.owned Γ SK gen key prove).system ((F.owned Γ SK gen key prove).lasting m false true)).Player Prop :=
      (Normal.toValues id Normal.named μ).run A
    Sends Sum.isLeft B n ∧ ∀ o j q d h, (∀ c, o (.inr c) = false) → (∀ k, Counted Sum.isLeft (belowOuter o) j q d h (A k)) →
      ∀ k, Counted Sum.isLeft o j q d h (B k) := by
  intro B
  let S := F.owned Γ SK gen key prove
  let L := Normal.toValues (S := S.system (S.lasting m false true)) id Normal.named μ
  refine ⟨fun k => Law.calls_map.2 (Normal.calls_keeps _ (Hop.calls_add (m := 0) (Nizk.calls_serve_one (k := 1) (fun x s => ?_) (hn k) k)
    fun _ => by trivial) _ |> (Law.calls_mono · (by omega))), fun o j q d h ho hA k => ?_⟩
  · rcases x with (x | z) | e | x | p <;> refine Law.calls_map.2 ?_
    exacts [⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun | none => trivial | some _ => ⟨le_rfl, fun _ => trivial⟩⟩,
      ⟨le_rfl, fun _ => trivial⟩, p.elim]
  have : ∀ c, Nonempty (Two (Normal.Hash (Two RG V) ((F.PK × F.In) × F.Val) Y) ((S.hashed Y).system (S.lasting m false true)).Reply c) := by
    rintro (((c | c) | c) | e | (_ | _) | p)
    exacts [inferInstance, inferInstance, ⟨μ.support_nonempty.some⟩, ⟨none⟩, ⟨(none, ())⟩, ⟨none⟩, ⟨()⟩]
  have := (holder_lift Γ gen key prove μ ho).counted hA hn k
  refine (playing.2.2.1 Unit _ _ _ _ _ _ _ _ j q d h (.inr ?_)).2 _ (by simp only [zero_mul, zero_add] at this; exact this)
  rintro ((c | c) | c) u
  exacts [inferInstance, inferInstance, nomatch u]
theorem holderLifts : HolderLifts := fun _ _ _ _ _ _ _ _ D _ _ _ _ _ μ A n hn => holder_counts D.Γ D.gen D.key D.prove μ A n hn
theorem tested_any [∀ g, Nonempty (RG g)] [∀ z, Nonempty (V z)] (D : Told RG V) (m : ℕ) (μ : PMF Y) :
    let S := (D.scheme.hashed Y).system (D.scheme.lasting m false true); ∀ (M : S.Sim) E (A : S.Tester),
    let B (b : Bool) := (S.answers (fun _ => μ) b).run A
    |S.pseudorandom E (fun _ => μ) A| ≤ M.delta E (fun _ => μ) (B true) + M.delta E (fun _ => μ) (B false) ∧
    ∀ b n, Sends Sum.isLeft A n → Sends Sum.isLeft (B b) n ∧ ∀ o : _ → Bool,
      Lifting (S.answers (fun _ => μ) b) Sum.isLeft (Sum.elim o fun _ => false) Sum.isLeft (Sum.elim o fun _ => false) id 0 0 := by
  intro S M E A B
  have msg {m : _ → Bool} {u} (hm : ∀ x, (m (.inr x)).toNat ≤ u) (b x s) : Law.Calls m ((S.answers (fun _ => μ) b).host (.inr x) s) u := by
    rcases x with x | x
    · exact ⟨hm _, fun _ => trivial⟩
    · refine ⟨hm _, fun y => Law.calls_mono (n := 0) ?_ (Nat.zero_le _)⟩
      refine Hop.calls_ite (c := m) trivial (Law.calls_map.2 ?_)
      cases s.2.2 x
      exacts [fun _ _ => trivial, trivial]
  refine ⟨(deltaHides _ _ _ _).1 M E A, fun b n hn => ⟨fun k => (Proof.calls_run (c := S.answers (fun _ => μ) b)
    (n₁ := 0) (n₃ := 0) (fun _ => trivial) (fun x s => ?_) (fun _ _ => trivial) hn k |> (Law.calls_mono · (by omega))), fun o => ?_⟩⟩
  · cases x
    exacts [⟨le_rfl, fun _ => trivial⟩, msg (fun _ => le_rfl) ..]
  refine ⟨?_, fun _ => ⟨trivial, rfl⟩, ?_, fun _ _ => trivial⟩
  · rintro (x | x) s hx
    exacts [⟨_, by exact ⟨rfl, by cases e : o x <;> simp [e], fun _ => trivial⟩, rfl⟩, nomatch hx]
  · rintro (x | x) s hx
    exacts [(hx rfl).elim, msg (fun _ => le_rfl) ..]
theorem tests_nonempty [∀ g, Nonempty (RG g)] [∀ z, Nonempty (V z)] (D : Told RG V) (m : ℕ) (μ : PMF Y) (c) :
    Nonempty (((D.scheme.hashed Y).system (D.scheme.lasting m false true)).Tests c) := by
  rcases c with ((c | c) | c) | (e | (_ | _) | p) | e
  exacts [inferInstance, inferInstance, ⟨μ.support_nonempty.some⟩, ⟨none⟩, ⟨(none, ())⟩, ⟨none⟩, ⟨()⟩, ⟨none⟩]
theorem tested : Tested := fun _ _ _ _ _ _ _ _ D _ _ _ _ _ μ M E A =>
  have := tests_nonempty D 1 μ
  (tested_any D 1 μ M E A).imp_right fun u b n hn => (u b n hn).imp_right fun v o _ _ _ _ hA k => by simpa using (v o).counted hA hn k
end Vrf.Symmetric
