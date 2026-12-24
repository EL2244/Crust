import Vrf.Symmetric.ManyQuantum.Proof.Real
/-! # The teller and the simulator keep a quantum player's counts -/
noncomputable section
namespace Vrf.Symmetric
open Classical Function Vole Qrom
open Vrf.Core hiding Played
open Common hiding right
open Quantum (Code Tabled)
open Nizk (World own Asker Ask rom)
variable {G Z Q Q' Y α : Type} {RG : G → Type} {V : Z → Type} {A : Q → Type} {A' : Q' → Type}
theorem calls_each_mul {o : Q → Bool} {m r : ℕ} {f : Fin m → Prog Q A α} (h : ∀ i, Law.Calls o (f i) r) : Law.Calls o (each m f) (m * r) := by
  induction m with
  | zero => trivial
  | succ m ih =>
    rw [each_succ]
    exact Hop.calls_le (h 0) (fun _ => Hop.calls_add (m := 0) (ih fun i => h i.succ) fun _ => trivial) (by rw [Nat.succ_mul]; omega)
theorem reads_two {a o o₂ : Q → Bool} {p : Prog Q A α} {j k} (h : Reads a o p j) (c : Law.Calls o₂ p k) {f : (x : Q) → Prog Q' A' (A x)}
    {a' o' : Q' → Bool} {u v} (hf : ∀ x, a x → Reads a' o' (f x) (u * (o x).toNat + v * (o₂ x).toNat)) : Reads a' o' (p.via f) (u * j + v * k) := by
  induction p generalizing j k with
  | ret => trivial
  | draw => exact h.elim
  | ask x g ih =>
    refine ((hf x h.1).bind fun r => ih r (h.2.2 r) (c.2 r)).mono (le_of_eq ?_)
    rw [add_add_add_comm, ← Nat.mul_add, ← Nat.mul_add, Nat.add_sub_cancel' h.2.1, Nat.add_sub_cancel' c.1]
theorem plain_from_reads {a : Q → Bool} {p : Prog Q A α} {j} (h : Reads a all p j) : Law.Plain a p j := by
  induction p generalizing j with
  | ret => trivial
  | draw => exact h.elim
  | ask x g ih => exact ⟨h.1, h.2.1, fun r => ih r (h.2.2 r)⟩
theorem played_layer {I J β : Type} [Nonempty β] [∀ x, Nonempty (A x)] {L : Layer I A α J A' β} {a o a' o' i r w}
    (u : Lifting (codeOf L) a o (Sum.elim a' all) (Sum.elim o' fun _ => false) i r w) (f : ∀ y, a' y → Finite (A' y)) {p : I → Prog Q A α} {j q d h n}
    (hp : Played a o j q d h p) (hn : Sends a p n) : Played a' o' j q d (r + w * n + h) (L.run p) :=
  (playing.2.2.1 J _ _ _ _ _ _ _ _ j q d _ (.inr f)).1 _ (u.played hp hn)
namespace Told
variable {D : Told RG V} {X : D.Mimic} (x : X.Ok) {m : ℕ} {up : (c : G ⊕ Z) → Prog Q A (Two RG V c)}
  {test : Fin m × Bits D.S.Label → Prog Q A (Option D.F.Key)} {a o : Q → Bool}
instance crowdReplies [∀ g, Nonempty (RG g)] [∀ z, Nonempty (V z)] (c) : Nonempty (Two (Two RG V) (D.crowd m).Reply c) := by
  rcases c with (c | c) | e | (_ | _) | p
  exacts [inferInstance, inferInstance, ⟨none⟩, ⟨(none, ())⟩, ⟨none⟩, ⟨()⟩]
include x
/-- A query makes one test at most, and one call of a hash. -/
theorem Mimic.Ok.reads {n : G → Bool} {u v : ℕ} (hz : ∀ z, Reads a o (up (.inr z)) u) (ht : ∀ δ, Reads a o (test δ) v)
    (hg : ∀ g, Reads a o (up (.inl g)) (n g).toNat) (hw : ∀ s k, Law.Calls n (D.F.witness s k) 0) (pk l z) :
    Reads a o ((X.query l z).via (reply up test pk)) (v + u) := by
  have := reads_two (x.query l z).1 (x.query l z).2 (f := reply up test pk) (a' := a) (o' := o) (u := v) (v := u) ?_
  · simpa only [mul_one] using this
  rintro (g | z | s | ⟨s, δ⟩) h
  · cases h
  · exact (hz z).mono (by simp)
  · cases h
  refine Reads.mono (Reads.bind (j := v) (n := 0) ?_ fun | none => trivial | some k => .map ?_ _) (by simp)
  · dsimp only; cases holder pk (D.back s).pk; exacts [trivial, ht _]
  · rw [left, via_via]
    exact reads_of (a := fun _ => true) (D.F.plain.2.2.2 ..) (hw ..) fun g => by rw [via_call]; exact hg g
/-- A request for a proof calls G for the statement, and then the hashes. -/
theorem Mimic.Ok.calls {n : G → Bool} {w} (hz : ∀ z, Law.Calls o (up (.inr z)) 0) (hg : ∀ g, Law.Calls o (up (.inl g)) (n g).toNat)
    {pk d e y} (hw : Law.Calls n (D.F.claim (pk e.1) (d e.1) e.2 y) w) (l) : Law.Calls o (X.proof up test pk d e y l) w := by
  refine Hop.calls_add (m := 0) ?_ fun t => Law.calls_map.2 ?_
  · rw [left, via_via]; simpa using Hop.calls_via (k := 1) hw fun g => by rw [one_mul]; exact hg g
  have := x.prove (D.st t) l
  generalize X.prove (D.st t) l = p at this
  induction p with
  | ret => trivial
  | draw d k ih => exact fun b hb => ih b (this b hb)
  | ask c k ih =>
    refine Hop.calls_add (m := 0) (n := 0) (p := reply up test pk c) ?_ fun r => ih r (Law.calls_mono (this.2 r) (Nat.sub_le ..))
    rcases c with g | z | s | _
    exacts [(nomatch this.1), hz z, trivial, nomatch this.1]
theorem Mimic.Ok.blind {pk : Fin m → D.F.PK} (hu : ∀ c, Law.Plain all (up c) 1) (c l) : Law.Plain all (X.oracle up (fun _ => pure none) pk c l) 1 := by
  rcases c with g | z
  · exact hu _
  have := reads_two (x.query l z).1 (x.query l z).2 (f := reply up (fun _ => pure none) pk) (a' := all) (o' := all) (u := 0) (v := 1) ?_
  · exact plain_from_reads this
  rintro (g | z | s | ⟨s, δ⟩) h
  · cases h
  · exact Reads.of_plain (hu _) fun _ _ => rfl
  · cases h
  · simp only [reply, answer]; cases holder pk (D.back s).pk <;> trivial
theorem Mimic.Ok.still (ω η) : (X.sim m ω).Still (fun _ => η) 1 :=
  ((systemPlayed _ Prop _ (D.crowd m) (fun a _ => pure a) (fun _ => η) true).2.2.2.2 (X.sim m ω) 1).1
    (fun c t => ⟨_, x.blind (fun _ => by exact ⟨rfl, one_pos, fun _ => trivial⟩) c _, rfl⟩) (·.elim)
omit x in
theorem up_any {o} (c : G ⊕ Z) {k} (u : (o (.inl c)).toNat ≤ k) :
    Reads (D.F.keyed.testedAny m).mark o (left (R' := (D.F.keyed.testedAny m).Reply) (call (R := Two RG V) c)) k := ⟨rfl, u, fun _ => trivial⟩
theorem Mimic.Ok.msg {o : _ → Bool} {n : G → Bool} {w u} (hz : ∀ z, o (.inl (.inr z)) = false) (hg : ∀ g, o (.inl (.inl g)) = n g)
    (ho : ∀ x, (o (.inr (.output x))).toNat ≤ u) (hw : ∀ pk c x y, Law.Calls n (D.F.claim pk c x y) w) (c s) (hx : ¬ Sum.isLeft c) :
    Law.Calls o ((X.teller m).host c s) (u + w) := by
  rcases c with c | e | (⟨_, c, _⟩ | _) | p
  · exact (hx rfl).elim
  · exact ⟨(ho _).trans (Nat.le_add_right ..), fun _ => trivial⟩
  · exact Hop.calls_add (p := right (call _)) ⟨ho _, fun _ => trivial⟩ fun _ => Law.calls_map.2
      (x.calls (fun z => by exact ⟨by simp [hz], fun _ => trivial⟩) (fun g => by exact ⟨by simp [hg], fun _ => trivial⟩) (hw ..) _)
  · trivial
  · exact p.elim
omit x in
theorem first_any {o : _ → Bool} {n r} (hm : ∀ c, o (.inl c) = n c) (pk) (u : ∀ pk, Law.Calls n (D.F.read pk) r) :
    Law.Calls o ((X.teller m).first pk) (m * r) ∧ Leaves (·.1 = pk) ((X.teller m).first pk) :=
  ⟨Hop.calls_add (m := 0) (Proof.calls_left.2 (by rw [show o ∘ .inl = n from funext hm]; exact calls_each_mul fun _ => u _)) fun _ => trivial,
    Hop.leaves_bind (Hop.leaves_true _) fun _ _ => rfl⟩
theorem Mimic.Ok.tests : Lifting (X.teller m) Sum.isLeft onZ (D.F.keyed.testedAny m).mark tests id (m * 0) (0 + 0) := by
  refine ⟨?_, fun pk => first_any (n := fun _ => false) (fun _ => rfl) pk fun _ => calls_none _ fun _ => rfl,
    x.msg (n := fun _ => false) (fun _ => rfl) (fun _ => rfl) (fun _ => le_rfl) fun _ _ _ _ => calls_none _ fun _ => rfl, fun _ _ => trivial⟩
  rintro ((g | z) | c) s hx
  · exact ⟨_, up_any _ le_rfl, rfl⟩
  · exact ⟨_, x.reads (n := fun _ => false) (u := 0) (v := 1) (fun _ => up_any _ le_rfl) (fun _ => by exact ⟨rfl, le_rfl, fun _ => trivial⟩)
      (fun _ => up_any _ le_rfl) (fun _ _ => calls_none _ fun _ => rfl) _ _ z, rfl⟩
  · cases hx
theorem Mimic.Ok.hashes {o r w} (hr : ∀ pk, Law.Calls (Sum.elim o fun _ => false) (D.F.read pk) r) (hw : ∀ pk c x y, Law.Calls o (D.F.claim pk c x y) w)
    (h0 : ∀ s k, Law.Calls o (D.F.witness s k) 0) :
    Lifting (X.teller m) Sum.isLeft (onG o) (D.F.keyed.testedAny m).mark (hashes o) id (m * r) (1 + w) := by
  refine ⟨?_, fun pk => first_any (fun | .inl _ => Bool.or_false _ | .inr _ => rfl) pk hr,
    x.msg (fun _ => rfl) (fun _ => Bool.or_false _) (fun _ => le_rfl) hw, fun _ _ => trivial⟩
  rintro ((g | z) | c) s hx
  · exact ⟨_, up_any _ (by cases e : o g <;> simp [Symmetric.hashes, onG, asks, e]), rfl⟩
  · exact ⟨_, x.reads (n := o) (u := 0) (v := 0) (fun _ => up_any _ le_rfl) (fun _ => by exact ⟨rfl, le_rfl, fun _ => trivial⟩)
      (fun g => up_any _ (by simp [Symmetric.hashes, onG, asks])) h0 _ _ z, rfl⟩
  · cases hx
theorem Mimic.Ok.asks {B : (D.crowd m).Player Prop} {n} (hn : Sends Sum.isLeft B n) (pk) : Law.Calls asks ((X.teller m).run B pk) n := by
  refine Law.calls_mono (Hop.calls_add (first_any (n := fun _ => false) (r := 0) (fun _ => rfl) pk fun _ => calls_none _ fun _ => rfl).1 fun y =>
    Hop.calls_add (m := 0) (Nizk.calls_serve_one (k := 1) (fun c s => ?_) (hn _) _) fun _ => trivial) (by omega)
  rcases c with c | c
  · refine Law.calls_map.2 ?_
    rcases c with g | z
    exacts [⟨le_rfl, fun _ => trivial⟩, (x.reads (a := (D.F.keyed.testedAny m).mark) (n := fun _ => false) (u := 0) (v := 0) (fun _ => up_any _ le_rfl)
      (fun _ => by exact ⟨rfl, le_rfl, fun _ => trivial⟩) (fun _ => up_any _ le_rfl) (fun _ _ => calls_none _ fun _ => rfl) _ _ z).calls]
  · exact x.msg (n := fun _ => false) (u := 1) (w := 0) (fun _ => rfl) (fun _ => rfl) (fun _ => le_rfl)
      (fun _ _ _ _ => calls_none _ fun _ => rfl) _ s nofun
omit x in
theorem tells_run (D : Told RG V) (p : Asker RG V D.R.St Unit (Proof D.O) α) : D.tells.run p = D.T.simulate D.once p :=
  congrArg (fun h => Prod.fst <$> p.serve h []) (funext fun c => by cases c <;> rfl)
omit x in
theorem tells_ok (D : Told RG V) : D.tells.Ok := by
  refine ⟨fun l z => ?_, fun s l => ?_⟩
  · dsimp only; unfold Ops.Tells.query
    split
    · exact ⟨trivial, trivial⟩
    split
    · exact ⟨⟨rfl, Nat.zero_le _, fun _ => trivial⟩, le_rfl, fun _ => trivial⟩
    rename_i y δ _
    refine ⟨⟨rfl, le_rfl, fun w => ?_⟩, Nat.zero_le _, fun w => ?_⟩ <;> dsimp only [Prog.bind] <;> cases w.bind (D.T.tell y · z)
    exacts [⟨rfl, le_rfl, fun _ => trivial⟩, trivial, ⟨le_rfl, fun _ => trivial⟩, trivial]
  · dsimp only; unfold Ops.Tells.host
    dsimp only
    split
    · trivial
    refine ⟨by simp, fun | none => trivial | some _ => ?_⟩
    exact Law.calls_mono (Hop.calls_add (m := 0) (n := 0) (p := Prog.via _ (D.O.keep ..))
      (Nizk.calls_via_zero (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) _) fun _ => by trivial) (Nat.zero_le _)
end Told
namespace Many
theorem tellerLifts : TellerLifts := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ x _ _ _ _ _ _ hn =>
  ⟨x.asks hn, fun hA => by simpa using x.tests.played hA hn, fun _ _ _ hA hr hw h0 => (x.hashes hr hw h0).played hA hn⟩
theorem holderLifts : HolderLifts := fun _ _ _ _ _ _ _ _ D _ _ _ _ m _ μ A n hn =>
  ⟨(holder_counts D.Γ D.gen D.key D.prove μ A n hn).1, fun _ _ _ _ _ ho hA => by
    have := fun c => tests_nonempty D m μ (Sum.map id .inl c)
    have : ∀ c, Nonempty (Two (Normal.Hash _ _ _) (D.outputsAny m _).Reply c) := fun | .inl c => this (.inl c) | .inr c => this (.inr c)
    simpa using played_layer (holder_lift D.Γ D.gen D.key D.prove μ ho) (by rintro ((c | c) | c) u; exacts [inferInstance, inferInstance, nomatch u]) hA hn⟩
theorem tested : Tested := fun _ _ _ _ _ _ _ _ D _ _ _ _ m _ μ M E A =>
  have := tests_nonempty D m μ
  (tested_any D m μ M E A).imp_right fun u b n hn => (u b n hn).imp_right fun v o _ _ _ _ hA => by simpa using (v o).played hA hn
theorem hashed : Hashed := fun G RG S R X T e C sa co M more F U say back good y₀ => by
  intro D D'
  have hide (one ε) (h : QHides M more one ε) (Us) [Fintype Us] (owner : R.St → Us) (E : Env G RG) (wit : Wits R RG) (p j q d l n) (hE : Math.Steady E)
      (hw : wit.Valid) (hp : Vole.Plays j q d l n p) :
      |(rom E Pt.law).Pr (do let κ ← sample (unif (Us → X.Key)); Prog.via (proving wit fun x => rekeyed (κ (owner x.1)) x) p) -
        (rom E Pt.law).Pr (((hashedTells M more).simulate co.once p).via wit.answer)| ≤ hideAt one ε j q d l n := by
    unfold hideAt
    split_ifs with o
    · exact h G Us RG E wit owner p j q d l n hE hw hp o
    · exact abs_sub_le_iff.2 ⟨(sub_le_self _ ENNReal.toReal_nonneg).trans (Env.pr_le_one ..), (sub_le_self _ ENNReal.toReal_nonneg).trans (Env.pr_le_one ..)⟩
  refine ⟨D.tells_ok, D'.tells_ok, fun one ε h => ⟨?_, ?_⟩⟩ <;> intro Us _ owner E wit p j q d l n hE hw hp <;> rw [Told.tells_run] <;>
    exact hide one ε h Us owner E wit p j q d l n hE hw hp
end Many
end Vrf.Symmetric
