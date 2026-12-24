import Vrf.Transparency.Witness.Met
import Vrf.Qrom.Proof.Until
import Vrf.Transparency.Main.Planted
import Vrf.Transparency.Main.Verdicts
import Vrf.Transparency.Main.Figures
import Vrf.Transparency.Cipher.Proof.IdealTotals
import Vrf.Transparency.Cipher.Proof.Stalls
import Vrf.Transparency.Quantum.Witness.AuditHashed
/-! # Further premises on directories hold together -/
noncomputable section
namespace Vrf.Transparency.Met
open Classical Common Fintype Vrf.Nizk Vrf.Vole Vrf.Math Transparency.Lists Nets Alternating Post

example := fun keep trees => let ⟨⟨d, h, _⟩, _, ⟨a, b, c, e, f, g, i⟩, _⟩ := totals keep trees
  totalBlock _ _ _ _ _ _ _ _ padding _ _ _ keep _ _ _ _ _ _ _ _ _ _ _ _ trees a b c d e f g h i
example := fun keep trees => let ⟨⟨d, _, h⟩, _, _, b, c, e, f, g, i⟩ := totals keep trees
  totalHidden _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ keep (·.2.2.t) (fun _ _ => true) (shard 18) (shard 18) 0 (fun _ => True) _ _ _ 1 1 0 1 _ _ _ _ trees
    (.inl (ascon_sized.1 F320 _).1) b c d e (shard_sub _) (shard_sub _) (fun _ _ => le_rfl) (fun _ _ => le_rfl) f g (by norm_num) (by norm_num) h i

/-! ## Planted labels -/
/-- Hash a point of the proofs, insert a name, look it up, rotate, and compare the label of a challenge with the first label. -/
def visitorOf {G X U Y Key Pub Z P K : Type} {R : G → Type} {V : Z → Type} {L : Labelling R U Y Key Pub} (_Γ : System L.rel V P K) (z : Z)
    (a b c : X) : Attacker R X U Y Key Pub V P 12 := do
  let _ ← call (Call.pass (.inr z))
  let y : Option Y ← call (Call.insert a)
  let _ ← call (Call.lookup [a])
  let _ ← call Call.rotate
  let y' : Option Y ← call (Call.challenge b c)
  pure (y = y')
theorem visitorOf_fits {G X U Y Key Pub Z P K : Type} {R : G → Type} {V : Z → Type} {L : Labelling R U Y Key Pub} (Γ : System L.rel V P K) (z : Z)
    {a b c : X} (h : b ≠ a) (h' : c ≠ a) (x) : (run (shard 18) x (visitorOf Γ z a b c)).Fits 1 2 := by
  refine ⟨?_, ?_⟩
  all_goals simp [run, visitorOf, shard, front, h, h', Law.Calls, call, Prog.bind_eq, Prog.map_eq, Prog.bind, Prog.serve, pure]
theorem reserved : (0 : Nets.Block) ≠ 1 := padding.ne
/-- The premises of Theorem 2 with planted labels hold for the AES directory on all blocks but two, in twelve generations, against a
player with three different names. -/
theorem blockPlanted : ∃ (e : (Aes.keys aes.G.K Seed (.all reserved)).Exact (aes.dm + 1)) (a b c : {u : Nets.Block // u ≠ 0 ∧ u ≠ 1}),
    let J := (aesRotate aes.G.K Seed (.all reserved)).jobs (ν := 18) num 3; let Γ := directory aes e J; let r := 41 * 18 + 648
    (b ≠ c ∧ b ≠ a ∧ c ≠ a) ∧ ¬ Γ.once ∧ Γ.Lawful aes.t (calls aes r + 2 * aes.z.counters) (calls aes r) (calls aes r) ∧
      Γ.Hides (directoryLaw aes e J) (fun q n => card (Option (Fin 4)) * zkErr aes r q n) ∧ (∀ w, id (Γ.secret w) = w) ∧
      (∀ l : List (Nets.Block × Nets.Block), ∀ s ∈ shard 18 l, s ⊆ l) ∧ ∀ x, (run (shard 18) x (visitorOf Γ ⟨some none, .one (0 : Bits (Fin 256))⟩ a b c)).Fits 1 2 := by
  have r := aesRounds aes.G.K Seed (.all reserved) 18 3 num
  obtain ⟨once, sec, law, -⟩ := serves aes _ _ _ _ _ _ _ (Aes.exact ..) _ _ _ (paddedSized _ _).2.1 r
  have n {i j : Fin 3} (h : i ≠ j) : (⟨_, padding.free i⟩ : {u : Nets.Block // u ≠ 0 ∧ u ≠ 1}) ≠ ⟨_, padding.free j⟩ :=
    fun e => h (padding.inj (Subtype.ext_iff.1 e))
  exact ⟨Aes.exact .., _, _, _, ⟨n (i := 1) (j := 2) (by decide), n (j := 0) (by decide), n (by decide)⟩,
    once, law, conceals aes _ _ _ _ _ _ _ _ _ _ _ (paddedSized _ _).2.1 r (show 128 ≤ card Aes.Str by simp) Nat.two_pos,
    fun w => congrFun sec w, shard_sub _, visitorOf_fits _ _ (n (by decide)) (n (by decide))⟩
example : _root_.True := by
  obtain ⟨_, _, _, _, _, a, b, c, d, f, e⟩ := blockPlanted
  have := (planting_block _ _ _ _ _ _ _ _ aesPerm _ _ reserved).2 _ id _ (.random fun _ => unif Nets.Block) _ _ _ _ _ _ _ _ _ a b c d f e
  trivial

/-! ## Honest proofs -/
theorem returns {G S W Z P K : Type} {RG : G → Type} {V : Z → Type} {rel : S → W → Prop} {Γ : System rel V P K} {E : Env (G ⊕ Z) (Two RG V)}
    (hE : Quantum.Tabled E Qrom.all) {s w} (r : rel s w) (h : Γ.incomplete E (pure (s, w)) < 1) :
    ∃ z π, some π ∈ (Common.fixed z (Γ.prove s w)).support := by
  by_contra n
  have up {α : Type} (g) (p : Prog Z V α) : Common.fixed g (own (RG := RG) p) = Common.fixed (fun x => g (.inr x)) p := by
    induction p with
    | ret a => rfl
    | draw l k ih => exact congrArg l.bind (funext ih)
    | ask x k ih => exact ih _
  refine h.ne ((Qrom.tabled_eq hE (p' := pure True) fun g => ?_).trans (pr_one E trivial))
  simp only [pure_bind, Vole.fixed_bind, up, mean_bind]
  refine (mean_congr _ (g' := fun _ => mean (Common.fixed g (pure _root_.True)) ind) fun π m => ?_).trans (mean_const ..)
  rcases π with _ | π
  · exact (mean_pure ..).trans (by simp [r])
  · exact absurd ⟨_, _, m⟩ n
theorem two_keys (long : Bool) : (0 : KeyBit long → ZMod 2) ≠ 1 := fun e => absurd (congrFun e ⟨0, by omega⟩) (show (0 : ZMod 2) ≠ 1 by decide)
theorem told (long : Bool) (i) : ∃ (s : ((rotating' long i).live covered).St) (w : _),
    (labelling (S := Seed) (E (long := long))).rel ((rotating' long i).claim s.1) w ∧ (i = none → w.1 ≠ w.2) := by
  obtain ⟨h, e⟩ := (asconExact covered.G.K Seed long).2
  let p (b : Bool) : Pub Seed F320 := ⟨b, 0, E (long := long) (cond b 1 0) (h + 1), h + 1, 1, 0⟩
  have live : ∀ b k, (asconKeys covered.G.K Seed long).fill (p b) k ≠ 0 := fun b k z => by simpa [p] using e _ _ z
  rcases i with _ | n
  · exact ⟨⟨⟨((p false, p true), fun _ => (label (E (long := long)) ⟨false, 0, 1, 0⟩ 1, label (E (long := long)) ⟨true, 1, 1, 0⟩ 1)), 0, rfl, rfl⟩,
      fun b => by cases b <;> exact live _⟩, (0, 1), ⟨rfl, rfl, ⟨0, rfl, rfl⟩, List.forall_mem_ofFn_iff.2 fun _ => ⟨1, rfl, rfl⟩⟩, fun _ => two_keys long⟩
  · exact ⟨⟨(p false, fun _ => (1, label (E (long := long)) ⟨false, 0, 1, 0⟩ 1)), fun _ => live _⟩, (0, 0), ⟨rfl, rfl, List.forall_mem_ofFn_iff.2 fun _ => rfl⟩, nofun⟩
theorem gives {I : Type} [Fintype I] (long : Bool) (f : I → Option (Fin 4)) (hI : card I ≤ 5) (i) : ∃ s w z π,
    (labelling (S := Seed) (E (long := long))).rel s w ∧ (∃ t : ((rotating' long (f i)).live covered).St, (rotating' long (f i)).claim t.1 = s) ∧
      some π ∈ (Common.fixed z ((directory covered (exact' long) fun i => rotating' long (f i)).prove s w)).support ∧ (f i = none → w.1 ≠ w.2) := by
  obtain ⟨s, w, r, ne⟩ := told long (f i)
  have c := formsComplete covered _ _ _ _ _ _ _ (exact' long) _ (fun i => rotating' long (f i)) 1058 .digests _ _ Side Qrom.all (pure ((rotating' long (f i)).claim s.1, w)) 0 0 0
    (coveredAt _ 1 256 le_rfl).1 (fun i => ⟨(finite long).1 _, (told long _).nonempty⟩) ⟨(rotating' long (f i)).claim s.1, w⟩
    (Core.Proof.whole_tabled (Core.Proof.whole_random _) _) (counted (by exact trivial) _ _) ⟨i, s, rfl⟩
  have d := allDigests (2 ^ 32) 1 (by norm_num) covered (.head _)
  have p : (1 : ℝ) ≤ card covered.z.D := Nat.one_le_cast.2 card_pos
  have k : (card I : ℝ) ≤ 5 := by exact_mod_cast hI
  obtain ⟨z, π, m⟩ := returns (Core.Proof.whole_tabled (Core.Proof.whole_beside (Core.Proof.whole_random _) (Core.Proof.whole_random _)) _) r
    (c.trans_lt (by
      have : (1 : ℝ) / 2 ^ 380 ≤ 1 / 2 ^ 3 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by decide))
      have z : (0 : ℝ) ≤ card I := Nat.cast_nonneg _
      rw [show Core.work (0 : ℕ) (0 : ℕ) ((0 : ℕ) + 1) = 1 by simp [Core.work], one_mul]
      generalize covered.faker.stuck = x at *
      rcases le_total x 0 with n | n <;> nlinarith))
  exact ⟨_, _, z, π, r, ⟨s, rfl⟩, m, ne⟩
theorem returns' {S W Z P K : Type} {V : Z → Type} {rel : S → W → Prop} {Γ : System rel V P K} {ν} {s w} (r : rel s w)
    (h : Γ.incomplete (world (.random fun _ : Unit => unif Bool) (fun _ : Unit => unif Bool) ν) (pure (s, w)) < 1) :
    ∃ z π, some π ∈ (Common.fixed z (Γ.prove s w)).support := by
  by_contra n
  have up {α : Type} (g) (p : Prog Z V α) :
      Common.fixed g (own (RG := Pubs (fun _ : Unit => Bool) Unit Bool) p) = Common.fixed (fun x => g (.inr x)) p := by
    induction p with
    | ret a => rfl
    | draw l k ih => exact congrArg l.bind (funext ih)
    | ask x k ih => exact ih _
  refine h.ne ?_
  have key (q : PMF Prop) (hq : ∀ a ∈ q.support, a) : (q True).toReal = 1 := by
    rw [(PMF.apply_eq_one_iff q True).2 (Set.eq_singleton_iff_unique_mem.2
      ⟨let ⟨v, m⟩ := q.support_nonempty; eq_true (hq v m) ▸ m, fun v m => eq_true (hq v m)⟩), ENNReal.toReal_one]
  refine key _ fun a m => ?_
  obtain ⟨g, -, m⟩ := onTables _ _ _ _ _ _ _ _ _ _ _ a m
  simp only [pure_bind, Vole.fixed_bind, up, PMF.mem_support_bind_iff] at m
  obtain ⟨ok, ⟨π, m, o⟩, e⟩ := m
  rcases π with _ | π
  · obtain rfl := (PMF.mem_support_pure_iff ..).1 o
    exact (PMF.mem_support_pure_iff ..).1 e ▸ ⟨r, rfl⟩
  · exact absurd ⟨_, _, m⟩ n
/-- For each shape of the Ascon directory, a true statement has a table on which the prover returns a proof. The rotation is between
two keys. -/
theorem returned (long : Bool) (i) : Sized ascon ∧ ∃ z s w π, (labelling (S := Seed) (E (long := long))).rel s w ∧
    some π ∈ (Common.fixed z ((directory ascon (exact long) (rotating long)).prove s w)).support ∧
    (∃ t : ((rotating long i).live ascon).St, (rotating long i).claim t.1 = s) ∧ (i = none → w.1 ≠ w.2) := by
  obtain ⟨s, w, r, ne⟩ := told long i
  have c := completes ascon _ _ _ _ _ _ _ (exact long) _ (rotating long) _ _
    (Core.beside Side Side) 0 (pure ((rotating' long i).claim s.1, w))
    (paddedSized _ _).1 (fun i => (told long i).nonempty) ⟨(rotating' long i).claim s.1, w⟩ trivial ⟨i, s, rfl⟩
  have d := (givingUp (2 ^ 32) 2 0 (by norm_num)).2.1
  obtain ⟨z, π, m⟩ := returns' r (c.trans_lt ((mul_le_mul_of_nonneg_left d (Nat.cast_nonneg _)).trans_lt (by simp; norm_num)))
  exact ⟨(paddedSized _ _).1, z, _, w, π, r, m, ⟨s, rfl⟩, ne⟩
example (long) : ∃ z s π, Common.fixed z ((directory ascon (exact long) (rotating long)).verify s π) = .pure true :=
  let ⟨a, z, s, w, π, r, m, _⟩ := returned long none; ⟨z, s, π, accepts _ _ _ _ _ _ _ _ _ _ _ a z s w π r m⟩
/-- The premises of completeness hold for the Ascon directory with digests and 2^32 counters, against a classical player that hashes
once and names a true rotation between two keys. -/
theorem completing (long : Bool) : ∃ x : Says F320 F320 (Pub Seed F320) × (KeyBit long → ZMod 2) × (KeyBit long → ZMod 2),
    let Ψ := (Form.digests : Form covered (rotating' long)).suite (exact' long) 1058
    let B := hasher (R := fun _ : Unit => Bool) (V := Ψ.V) ⟨some none, .one (0 : Bits (Fin 256))⟩ x
    2 ^ 22 ≤ 2 ^ 32 ∧ Covered covered ∧ (∀ i, Finite (rotating' long i).A.St ∧ Nonempty ((rotating' long i).live covered).St) ∧
      Quantum.Tabled Side Qrom.all ∧ Qrom.Counted (Sum.elim Qrom.all Qrom.all) Sum.isRight 1 (2 ^ 64) (2 ^ 40) 1 B ∧
      Leaves (fun x => ∃ i, ∃ t : ((rotating' long i).live covered).St, (rotating' long i).claim t.1 = x.1) B ∧
      (labelling (S := Seed) (E (long := long))).rel x.1 x.2 ∧
      (∃ t : ((rotating' long none).live covered).St, (rotating' long none).claim t.1 = x.1) ∧ x.2.1 ≠ x.2.2 :=
  let ⟨s, w, r, ne⟩ := told long none
  ⟨(_, w), by norm_num, (coveredAt _ 1 256 le_rfl).1, fun i => ⟨(finite long).1 _, (told long _).nonempty⟩,
    Core.Proof.whole_tabled (Core.Proof.whole_random _) _, hasher_counted .., fun _ => ⟨none, s, rfl⟩, r, ⟨s, rfl⟩, ne rfl⟩
example (long : Bool) : _root_.True := by
  obtain ⟨x, a, b, c, d, e, f, _⟩ := completing long
  have := And.intro (allDigests _ 1 a _ (.head _)) (formsComplete _ _ _ _ _ _ _ _ (exact' long) _ _ 1058 .digests _ _ _ _ _ _ _ _ b c ⟨x⟩ d e f)
  trivial

/-! ## Joined shapes -/
abbrev shapes (long : Bool) (i) := (rotating' long i).piece covered (exact' long)
theorem filled (long : Bool) (i) : Nonempty ((shapes long i).St × (shapes long i).P) :=
  let ⟨_, _, _, π, _, ⟨t, _⟩, _⟩ := gives long (fun _ : Unit => i) (by simp) ()
  match π with | ⟨some _, p⟩ => ⟨t, p⟩ | ⟨none, p⟩ => p.elim
/-- Hash a point, ask for a proof of `s`, and accept if there is one. -/
def curious {G S Z P : Type} {R : G → Type} {V : Z → Type} (z : Z) (s : S) : Asker R V S Unit P Prop := do
  let _ ← call (Ask.hash z); let π : Option P ← call (Ask.prove s ()); pure π.isSome
/-- The five shapes of the Ascon directory have simulators, an order, claims and answers, and classical players that hash once
meet the counts, on a true rotation. -/
theorem joining (long : Bool) : ∃ (_ : LinearOrder (Option (Option (Fin 4)))) (T : Testers (shapes long)) (s : _) (w : _)
    (d : (i : _) → (shapes long i).St × (shapes long i).P),
    let z : Σ o, (orIdle (shapes long) o).Z := ⟨some none, .one (0 : Bits (Fin 256))⟩
    (T = fun i => tester (use covered (exact' long) (rotating' long i))) ∧ ((labelling (S := Seed) (E (long := long))).rel s w ∧
      ∃ t : ((rotating' long none).live covered).St, (rotating' long none).claim t.1 = s) ∧
      (∀ i z, Nonempty ((orIdle (shapes long) i).V z)) ∧
      Vole.Plays 1 (2 ^ 64) (2 ^ 40) 1 1 (curious (R := fun _ : Unit => Bool) (V := Hash (orIdle (shapes long)))
        (P := Σ o, (orIdle (shapes long) o).P) z s) ∧
      Qrom.Counted (Sum.elim Qrom.all Qrom.all) Sum.isRight 1 (2 ^ 64) (2 ^ 40) 1 (hasher (R := fun _ : Unit => Bool)
        (V := Hash (orIdle (shapes long))) z (s, (⟨some none, (d none).2⟩ : Σ o, (orIdle (shapes long) o).P))) :=
  let ⟨t, _, r, _⟩ := told long none
  ⟨.lift' _ (equivFin _).injective, _, _, _, fun i => (filled long i).some, rfl, ⟨r, t, rfl⟩, fun i z => ⟨((orIdle _ i).law z).support_nonempty.some⟩,
    ⟨counted (by exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩) _ _, zero_le_one, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, hasher_counted ..⟩
example (long : Bool) : _root_.True := by
  obtain ⟨_, T, s, w, d, _, _, a, b, c⟩ := joining long
  have l := joinLifts _ _ _ _ Prop _ _ (orIdle (shapes long)) T.orIdle (place _) (some none) (2 ^ 64) (2 ^ 40) 1 (fun _ : Unit => (inferInstance : Nonempty Bool)) a
  have := And.intro (And.intro (l.1 (fun _ => some w) {none} _ _ b) (l.2 _ (d none) _ c))
    (And.intro ((joinAdds _ _ _ _ _ _ _ T Side).1 (fun _ => some w) (curious ⟨some none, .one (0 : Bits (Fin 256))⟩ s)) ((joinAdds _ _ _ _ _ _ _ T Side).2 · d))
  trivial

/-! ## The tree's hash as a random oracle -/
/-- Hash a point of the tree and a point of the proofs, and print `o`. -/
def climber {X N G Z O : Type} {R : G → Type} {V : Z → Type} (x : X) (z : Z) (o : O) : Prog _ (Two (fun _ : X => N) (Two R V)) O := do
  let _ ← call (Sum.inl x); let _ ← call (Sum.inr (Sum.inr z)); pure o
/-- The premises of the audit with a random hash of 256 bits hold for the Ascon directory with digests, against classical servers that
hash once in the tree and once in the proofs, show no proof, and hold one leaf. There are two public keys and two values. -/
theorem hashedAudit (long : Bool) : let Ψ := (Form.digests : Form covered (rotating' long)).suite (exact' long) (25 * 18 + 608)
    let L := labelling (S := Seed) (E (long := long)); let N := Bits (Fin 256)
    let a : Bool × Merkle.Path F320 Bool N := (false, ⟨0, some true, [], none⟩)
    let B (O : Type) (o : O) := climber (N := N) (R := fun _ : Unit => Bool) (V := Ψ.V) (Merkle.Point.wrap (Pk := Bool) (Y := F320) (N := N) true)
      ⟨some none, .one (0 : Bits (Fin 256))⟩ o
    let B₁ := B (Agreement.Twice F320 F320 (Pub Seed F320) Bool Bool N Ψ.P) ⟨[], 0, 1, a, a⟩
    let B₂ := B (Agreement.Run F320 F320 (Pub Seed F320) Bool Bool N Ψ.P) ⟨fun _ => false, fun _ => [(0, true)], 0, fun _ => none, [], 1, 0, 1, a, a⟩
    Nonempty (Says F320 F320 (Pub Seed F320) × Ψ.P) ∧ Nonempty (Merkle.Point Bool F320 Bool N) ∧ (∀ s π, NoDraw (Ψ.Γ.verify s π)) ∧
      Core.Whole Side ∧ Core.Whole Ψ.E₀ ∧ Post.Sound Ψ.Γ Ψ.E₀ Ψ.sound ∧
      Qrom.Counted Qrom.all (Sum.elim (fun _ => false) Sum.isRight) 1 (2 ^ 64) (2 ^ 40) 1 B₁ ∧ Qrom.Counted Qrom.all Sum.isLeft 1 (2 ^ 40) (2 ^ 20) 1 B₁ ∧
      (∀ k p, (L.label k p).Injective) ∧ (∀ g : Merkle.Point Bool F320 Bool N → N, Merkle.Tree.Apart ⟨g, 0, (bitTree Bool Bool).bits⟩) ∧
      Qrom.Counted Qrom.all (Sum.elim (fun _ => false) Sum.isRight) 1 (2 ^ 64) (2 ^ 40) 1 B₂ ∧ Qrom.Counted Qrom.all Sum.isLeft 1 (2 ^ 40) (2 ^ 20) 1 B₂ ∧
      Leaves (fun o => (o.leaves o.e).length ≤ 1 ∧ (o.leaves o.e').length ≤ 1) B₂ :=
  let ⟨_, s, n, w, _⟩ := quantumPrivacy long; let ⟨x, _, _, π, _⟩ := gives long id (by simp) none
  ⟨⟨x, π⟩, ⟨.wrap true⟩, n, Core.Proof.whole_random _, w, s, counted (by exact ⟨zero_le_one, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩) _ _,
    counted (by exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩) _ _, Agreement.one_to_one.1 _ _ _ _, fun _ => bitTree_apart Bool Bool,
    counted (by exact ⟨zero_le_one, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩) _ _, counted (by exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩) _ _,
    fun _ _ => ⟨le_rfl, le_rfl⟩⟩
example (long : Bool) : _root_.True := by
  obtain ⟨a, b, c, d, e, f, g, h, i, j, k, l, m⟩ := hashedAudit long
  have t := auditHashed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun b => (⟨b, 0, 0, 0, 1, 0⟩ : Pub Seed F320)) 0 (bitTree Bool Bool).bits _ _ _ _
    (2 ^ 64) (2 ^ 40) 1 (2 ^ 40) (2 ^ 20) 1 1 a b c d e f
  have := And.intro (t.1 _ g h) (t.2 _ i j k l m)
  trivial

namespace Bytes
open Vrf.Transparency.Bytes Vrf.Vole.Sound
theorem table (cap : ℕ) (hc : 384 ≤ cap) (long : Bool) (k : ℕ → Key long) : ∃ (g : Full cap) (p : ℕ → Bytes.Pub),
    (∀ n, ∃ c, p n = Vole.val g (pub n c)) ∧ (∀ n, E (k n) (p n).h = (p n).c) ∧ (∀ c : Claim, (∀ a ∈ c.says.pubs, ∃ n, a = p n) → Live (long, c)) ∧
    ∀ (x : Item cap) co w, ∃ π, Vole.val g (x.F.proveTo 1 co x.s w) = some π := by
  obtain ⟨h₀, lv⟩ := live_pin long
  obtain ⟨v, hv⟩ : ∃ v : Fin (2 ^ cap), (Form.pass 0 (v.val % 2 ^ 137)).filter (Form.seeds ·.2 ≤ 106) ≠ none := by
    by_contra n
    have := Back.share (cap := cap) (by omega) 0
    simp only [not_exists] at n
    simp only [n, frac] at this
    norm_num at this
  have lt : num320 (h₀ + 1) < 2 ^ cap := (num320_lt_pow _).trans_le (Nat.pow_le_pow_right two_pos (le_trans (by decide) hc))
  let g : Full cap := fun | .seed _ => ⟨_, lt⟩ | _ => v
  have ph (n c) : (Vole.val g (pub n c)).h = h₀ + 1 := (el_mod _).trans (el_num320 _)
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 hv
  obtain ⟨e, s⟩ := Option.filter_eq_some_iff.1 hy
  refine ⟨g, fun n => Vole.val g (pub n (E (k n) (h₀ + 1))), fun _ => ⟨_, rfl⟩, fun n => by rw [ph]; rfl,
    fun c h => lv c fun a m => by obtain ⟨n, rfl⟩ := h a m; simp [ph], fun x co w => ?_⟩
  have key (σ a h) : ∃ r, Vole.val g (x.F.find σ a h (List.range 1)) = some r := by
    obtain ⟨o, ho⟩ : ∃ o, Vole.val g (x.O.T.reveal σ a 0 y.2) = some o :=
      ⟨_, (congrArg (Vole.val g) (if_neg (not_lt.2 (of_decide_eq_true s)))).trans ((val_bind ..).trans ((val_bind ..).trans rfl))⟩
    rw [val_find, List.range_one, List.findSome?_cons, show g (.last h 0) = v from rfl, e, Option.bind_some, ho]
    exact ⟨_, rfl⟩
  rw [Form.proveTo, val_bind, val_bind, val_bind, val_map]
  exact (key _ _ _).elim fun r a => ⟨_, congrArg (Option.map _) a⟩
/-- On one table the crate accepts a lookup of one input and reads a public key, and the prover does not refuse a true key, the true
label of that input, or a true rotation of 2^15 rows between two keys. -/
theorem crated (long : Bool) : ∃ (cap : ℕ) (g : Full cap) (p p' : Bytes.Pub) (k k' : Key long) (x : Fin 1 → Common.Bytes) (π b : Common.Bytes)
    (y : Fin 1 → F320) (l : List (F320 × F320)),
    y ∈ Vole.val g (verifyLabels long p x π) ∧ Vole.val g (hashed p) = true ∧ (∃ a, a ∈ Vole.val g (readPub (cap := cap) b)) ∧
      Live (long, .key p) ∧ 1 ≤ 2 ^ 16 ∧
      Live (long, .labels p (List.ofFn fun i : Fin 1 => let u := Vole.val g (input (x i)); (u, (Bytes.keys long).label k p u))) ∧
      Live (long, .rotation p p' l) ∧ (job (cap := cap) builds 0 long (.rotation p p' l)).ok ∧ rel (long, .key p) ⟨long, k, k⟩ ∧
      rel (long, .rotation p p' l) ⟨long, k, k'⟩ ∧ k ≠ k' ∧ l.length = 2 ^ 15 := by
  obtain ⟨g, p, hp, op, lv, one⟩ := table 384 le_rfl long fun n => if n = 0 then 0 else 1
  let u := Vole.val g (input []); let y := (Bytes.keys long).label 0 (p 0) u
  have hs : Vole.val g (hashed (p 0)) = true := by obtain ⟨c, e⟩ := hp 0; rw [e]; exact hashed_pub ..
  have live : Live (long, Claim.labels (p 0) [(u, y)]) := lv _ (by simp [Claim.says, Says.pubs])
  have ok : (job (cap := 384) builds 1 long (.labels (p 0) [(u, y)])).ok := le_refl 1
  have kd := kind (h := builds) (D := 1) (cap := 384) (long, .labels (p 0) [(u, y)]) ok
  obtain ⟨π, hπ⟩ := one (jobOf builds 1 (long, .labels (p 0) [(u, y)])).toItem (read fun _ : Fin 2048 => 0) _
  have v := complete 384 builds 1 2 (2 ^ 32) g (long, .labels (p 0) [(u, y)]) ⟨long, 0, 0⟩ π le_rfl
    (((rel_pin long (p 0) (p 0) _ 0 0).2.1).2 ⟨op 0, rfl, by simp [y]⟩) (by simpa [Claim.says, Says.pubs] using hs) (by
      rw [prove_eq ok live]
      exact (mem_fixed_bind g).2 ⟨fun _ => 0, by simp [Common.fixed, sample], (mem_fixed_val g (kd.plain.proveTo ..).1).2 (Back.proveTo_more (by norm_num) hπ).symm⟩)
  rw [verify_eq', val_bind, val_ite, if_pos ⟨ok, (val_all' _).2 (by simpa [Claim.says, Says.pubs] using hs)⟩] at v
  have odd (n) : (p n).odd = n.bodd := by obtain ⟨c, e⟩ := hp n; rw [e]; rfl
  refine ⟨384, g, p 0, p 1, 0, 1, fun _ => [], le 40 (num320 y) ++ π, List.replicate 56 0, fun _ => y, List.replicate (2 ^ 15) (y, (Bytes.keys long).label 1 (p 1) u), ?_, hs,
    ⟨_, by rw [readPub, if_pos List.length_replicate, val_map]; rfl⟩, lv _ (by simp [Claim.says, Says.pubs]), by norm_num, live,
    lv _ fun a m => ?_, ?_, ((rel_pin long _ (p 0) [] 0 0).1).2 ⟨op 0, rfl⟩, ⟨(0, 1), dif_pos rfl, op 0, op 1, ⟨0, odd 0, odd 1⟩,
    fun a m => ⟨u, by rw [List.eq_of_mem_replicate m]; exact ⟨rfl, rfl⟩⟩⟩, two_keys long, List.length_replicate⟩
  · have r : (fun i : Fin 1 => el (number (((le 40 (num320 y) ++ π).drop (40 * i)).take 40))) = fun _ => y := funext fun i => by
      rw [Subsingleton.elim i 0, Fin.val_zero, mul_zero, List.drop_zero, List.take_left' (length_le ..),
        number_le ((num320_lt_pow _).trans_eq (pow_mul 2 8 40)), el_num320]
    have c := lookup_cast (cap := 384) (long := long) (kn := false) (s := (p 0, fun _ : Fin 1 => (u, y))) (s' := (p 0, List.get [(u, y)])) rfl rfl rfl
    have a := (congrArg (fun z : Item 384 => Vole.val g (z.F.verify z.s π)) c).trans v
    simp only [verifyLabels, val_bind, val_each, val_pure, Option.mem_def, fun i => congrFun r i, List.drop_left' (length_le 40 _)]
    exact if_pos ⟨a, by norm_num⟩
  · rcases List.mem_pair.1 m with rfl | rfl <;> exact ⟨_, rfl⟩
  · refine ⟨by simp [odd], ?_, ?_⟩ <;> rw [List.length_replicate, Nat.log2_two_pow]; decide
example (long : Bool) : _root_.True := by
  obtain ⟨cap, g, p, p', k, k', x, π, b, y, l, h₁, h₂, ⟨a, h₃⟩, h₄, h₅, h₆, h₇, h₈, -⟩ := crated long
  obtain ⟨-, -, c₁, c₂, c₃, c₄, c₅⟩ := isCrate cap builds 2 long
  have := And.intro (And.intro (c₁ g p 1 x π y h₁ h₂) (c₂ g b a h₃)) (And.intro (c₃ g p (k, k) h₄) (And.intro (c₄ g p (k, k) 1 x h₅ h₆) (c₅ g p p' l (k, k') h₇ h₈)))
  trivial
end Bytes
end Vrf.Transparency.Met
