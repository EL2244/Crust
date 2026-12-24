import Vrf.Transparency.Main.Totals
import Vrf.Transparency.Main.Hiding
import Vrf.Transparency.Main.Quantum
import Vrf.Transparency.Main.Running
import Vrf.Transparency.Main.Simulator
import Vrf.Transparency.Main.Histories
import Vrf.Transparency.Main.Ideal
import Vrf.Transparency.Main.Many
import Vrf.Transparency.Main.Tight
import Vrf.Transparency.Witness.PinsBytes
/-! # Pins of the headline statements: shapes served, rules in all generations, and the instances on bytes -/
set_option exponentiation.threshold 600
noncomputable section
namespace Vrf.Transparency.Witness
open Classical Common Fintype Vrf.Nizk Vrf.Vole Vrf.Math Vrf.Core Nets
theorem ofFn_cast {α : Type} (l : List α) {n : ℕ} (h : l.length = n) : List.ofFn (fun i : Fin n => l.get (i.cast h.symm)) = l := by
  subst h; exact List.ofFn_get l
/-- The statements that the jobs `J` serve. -/
def Listed {F : Whole} {Key Pub U Y S I : Type} {C : Keys F.G.K Key Pub U Y} {rel : S → Key × Key → Prop} (J : I → Job C rel) (s : S) : Prop :=
  ∃ i, ∃ t : ((J i).live F).St, (J i).claim t.1 = s
/-- But for one value of a seed's hash, the Ascon directories serve all lookups of at most `D` labels and all full shards. -/
theorem ascon_listed (S : Type) [Fintype S] [Nonempty S] (long : Bool) (c t ν ν' D : ℕ) (o o') : let F := padded 8 9 106 c t
    let J := (asconRotation F.G.K S long).jobs (ν := ν) o D; let J' := anchoredJobs F.G.K S long (ν := ν) (ν' := ν') o o' D
    ∃ h₀, ∀ p p' : Alternating.Pub S F320, p.h ≠ h₀ → p'.h ≠ h₀ →
      (∀ l, l.length ≤ D → Listed (F := F) J (.direct p l) ∧ Listed (F := F) J' (.direct p l)) ∧
      (∀ l, l.length = 2 ^ ν → p.odd ≠ p'.odd → Listed (F := F) J (.rotate p p' l)) ∧
      (∀ l, l.length = 2 ^ ν → Listed (F := F) J' (.anchors p l)) ∧
      ∀ γ l, l.length = 2 ^ ν' → Listed (F := F) J' (.carry p p' γ l) := by
  intro F J J'
  obtain ⟨h, e⟩ := (asconExact F.G.K S long).2
  refine ⟨h, fun p p' a a' => ?_⟩
  have v : ∀ k, (asconKeys F.G.K S long).fill p k ≠ 0 := fun k z => a (e _ _ z)
  have v' : ∀ k, (asconKeys F.G.K S long).fill p' k ≠ 0 := fun k z => a' (e _ _ z)
  refine ⟨fun l b => ⟨⟨some ⟨l.length, by omega⟩, ⟨(p, l.get), fun _ => v⟩, congrArg _ (List.ofFn_get l)⟩,
      ⟨.inl ⟨l.length, by omega⟩, ⟨(p, l.get), fun _ => v⟩, congrArg _ (List.ofFn_get l)⟩⟩, fun l b n => ?_,
    fun l b => ⟨.inr false, ⟨(p, fun i => l.get (i.cast b.symm)), fun _ => v⟩, congrArg _ (ofFn_cast l b)⟩,
    fun γ l b => ⟨.inr true, ⟨((p, p'), γ, fun i => l.get (i.cast b.symm)), fun i => by cases i; exacts [v, v']⟩,
      congrArg _ (ofFn_cast l b)⟩⟩
  refine ⟨none, ⟨⟨((p, p'), fun i => l.get (i.cast b.symm)), p.odd.toNat, ?_⟩, fun i => ?_⟩, congrArg _ (ofFn_cast l b)⟩
  · show p.odd = _ ∧ p'.odd = _
    revert n; cases p.odd <;> cases p'.odd <;> decide
  · obtain ⟨_ | _, _⟩ := p <;> cases i
    exacts [v', v, v, v']
/-- The AES directory serves them under all public keys. -/
theorem aes_listed (X S : Type) [Fintype S] [Nonempty S] (P : Block.Padding X Block) (c t ν D : ℕ) (o) (p p' : Block.Pub S Block) :
    let F := padded 14 10 109 c t; let J := (aesRotate F.G.K S P).jobs (ν := ν) o D
    (∀ l, l.length ≤ D → Listed (F := F) J (.direct p l)) ∧ ∀ l, l.length = 2 ^ ν → Listed (F := F) J (.rotate p p' l) :=
  ⟨fun l b => ⟨some ⟨l.length, by omega⟩, ⟨(p, l.get), fun _ => Aes.live _ _ _ P _⟩, congrArg _ (List.ofFn_get l)⟩,
    fun l b => ⟨none, ⟨⟨((p, p'), fun i => l.get (i.cast b.symm)), 0, trivial, trivial⟩, fun _ => Aes.live _ _ _ P _⟩,
      congrArg _ (ofFn_cast l b)⟩⟩

theorem mapM_length {Q α β : Type} {A : Q → Type} (f : α → Prog Q A β) (l : List α) : Leaves (·.length = l.length) (l.mapM f) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.mapM_cons]; exact Hop.leaves_bind (Hop.leaves_true _) fun _ _ => Hop.leaves_bind ih fun _ e => congrArg (· + 1) e
/-- In the game of Theorem 2, with any number of generations, each call that the rules allow is served: a theft by the key, and a
rotation with all rows and one reply for each shard. -/
theorem front_serves {G X U Y Key Pub Z P : Type} {R : G → Type} {V : Z → Type} {N : ℕ} (cut) (b : Bool) (t : Books X Y Pub N) :
    let f := front (R := R) (U := U) (Key := Key) (V := V) (P := P) cut b
    (∀ j ≤ t.gen, (∀ g ∈ t.first, j < g) → f (.steal j) t = (·, { t with stolen := j :: t.stolen }) <$> call (Back.key j)) ∧
    (∀ x ∉ t.barred, x ∉ t.entries.map (·.1) → Leaves (·.1.isSome) (f (.insert x) t)) ∧
    (∀ xs, (∀ x ∈ xs, x ∉ t.barred) → Leaves (·.1.isSome) (f (.lookup xs) t)) ∧
    (∀ x x', t.gen ∉ t.stolen → (∀ y ∈ [x, x'], y ∉ t.barred ∧ y ∉ t.looked ∧ y ∉ t.entries.map (·.1)) →
      Leaves (·.1.isSome) (f (.challenge x x') t)) ∧
    (t.gen.val + 1 < N → Leaves (fun r => r.2.looked = [] ∧ r.2.barred = t.barred ∧ r.2.stolen = t.stolen ∧
      ∃ x ∈ r.1, x.2.1.length = t.entries.length ∧ x.2.2.length = (cut x.2.1).length) (f .rotate t)) := by
  refine ⟨fun j a c => if_pos ⟨a, c⟩, fun x a c => ?_, fun xs a => ?_, fun x x' a c => ?_, fun h => ?_⟩ <;> simp only [front]
  · rw [if_neg (not_or.2 ⟨a, c⟩)]; exact Hop.leaves_map _ fun _ => rfl
  · rw [if_neg fun ⟨x, m, e⟩ => a x m e]
    exact Hop.leaves_bind (Hop.leaves_true _) fun _ _ => Hop.leaves_bind (Hop.leaves_true _) fun _ _ => rfl
  · rw [if_neg (not_or.2 ⟨a, fun ⟨y, m, e⟩ => by have := c y m; tauto⟩)]; exact Hop.leaves_map _ fun _ => rfl
  · rw [dif_pos h]
    exact Hop.leaves_bind (Hop.leaves_true _) fun _ _ => Hop.leaves_bind (mapM_length _ _) fun _ e =>
      Hop.leaves_bind (mapM_length _ _) fun _ e' => ⟨rfl, rfl, rfl, _, rfl, (List.length_map _).trans e, e'⟩
open Anchored in
/-- In the game of Theorem 4, with any number of generations, each key from before generation `first` can be stolen, and each
name that is not hidden, or not yet, can be looked up. -/
theorem server_serves {X Key S F Sh C Sd Z P : Type} [Field F] [AddCommGroup Sh] [Inhabited C] {V : Z → Type} {N : ℕ}
    (c : Cipher Key F Sh) (dig le cutA cut) (first : ℕ) (hidden : X → Prop) (b : Bool) (t : Desk X Key S F C N) :
    let f := server (P := P) (Sd := Sd) (V := V) c dig le cutA cut first hidden b
    (∀ j ≤ t.gen, j.val < first → f (.steal j) t = (·, t) <$> back' (.key j)) ∧
    ∀ x, ¬ t.dead → t.gen < first ∨ ¬ hidden x → Leaves (·.1.isSome) (f (.lookup x) t) := by
  refine ⟨fun j a c => if_pos ⟨a, c⟩, fun x a e => ?_⟩
  simp only [server]
  rw [if_neg (not_or.2 ⟨a, fun ⟨u, v⟩ => e.elim (fun w => by omega) (· v)⟩)]
  exact Hop.leaves_bind (Hop.leaves_true _) fun _ _ => Hop.leaves_bind (Hop.leaves_true _) fun _ _ =>
    Hop.leaves_bind (Hop.leaves_true _) fun _ _ => rfl
open Anchored in
/-- So are registrations, updates and rotations, unless two labels meet and the server stops. -/
theorem server_puts {X Key S F Sh C Sd Z P : Type} [Field F] [AddCommGroup Sh] [Inhabited C] {V : Z → Type} {N : ℕ}
    (c : Cipher Key F Sh) (dig le cutA cut) (first : ℕ) (hidden : X → Prop) (b : Bool) (t : Desk X Key S F C N) (a : ¬ t.dead) :
    let f := server (P := P) (Sd := Sd) (V := V) c dig le cutA cut first hidden b
    (∀ (new : Bool) x x' com e, x = x' ∨ first ≤ t.gen ∧ hidden x ∧ hidden x' → ¬ (x ∈ t.names false ↔ new) → ¬ (x' ∈ t.names true ↔ new) →
      Leaves (fun r => r.1.isSome ∨ r.2.dead) (f (.put new x x' com e) t)) ∧
    ∀ e, t.gen.val + 1 < N → Leaves (fun r => r.1.isSome ∨ r.2.dead) (f (.rotate e) t) := by
  refine ⟨fun new x x' com e h u v => ?_, fun e h => ?_⟩ <;> simp only [server]
  · rw [if_neg (by tauto)]
    split
    · refine Hop.leaves_bind (Hop.leaves_true _) fun _ _ => Hop.leaves_bind (Hop.leaves_true _) fun _ _ => ?_
      split
      exacts [.inr rfl, Hop.leaves_bind (Hop.leaves_true _) fun _ _ => .inl rfl]
    · split
      exacts [.inr rfl, Hop.leaves_bind (Hop.leaves_true _) fun _ _ => .inl rfl]
  · rw [dif_pos ⟨a, h⟩]
    iterate 3 refine Hop.leaves_bind (Hop.leaves_true _) fun _ _ => ?_
    split
    · exact .inr rfl
    · unfold Anchored.carry
      iterate 7 refine Hop.leaves_bind (Hop.leaves_true _) fun _ _ => ?_
      exact .inl rfl
/-- The figure for digests at its ends. -/
theorem quantum_ends : (2 : ℝ) ^ 117 / 2 ^ 129 + Select.chainBound (2 ^ 117) (3 / 2 ^ 128) (2 ^ 256) (1058 + 4) ≤ 1 / 2 ∧
    (2 : ℝ) ^ 100 / 2 ^ 129 + Select.chainBound (2 ^ 100) (3 / 2 ^ 128) (2 ^ 256) (1058 + 4) ≤ 1 / 2 ^ 26 :=
  ⟨(quantumFigure _ 1058 (by positivity) le_rfl).1 le_rfl, ((quantumFigure _ 1058 (by positivity) le_rfl).2 le_rfl).trans (by norm_num)⟩
/-- One root gives one answer, for lookups of 3 labels and any number of proofs. -/
theorem twice_total (G X S Pk D N : Type) [Fintype S] [Nonempty S] (R : G → Type) (H : Env G R) (c t ν q p : ℕ) (o) :
    (∀ long e pub (T : Merkle.Tree Pk F320 D N),
      let J := (asconRotation (padded 8 9 106 c t).G.K S long).jobs (ν := ν) o 3
      let L := Alternating.labelling (S := S) (E (long := long)); let W := rom H (directoryLaw _ e J)
      ∀ B, Law.Calls Sum.isRight B q → Leaves (·.proofs.length ≤ p) B → Agreement.Twice.forks L pub T (directory _ e J) W B ≤
        5 * extErr (padded 8 9 106 c t) (25 * ν + 608) q 0 p + W.Pr ((·.isSome) <$> Agreement.Twice.finder L pub T (directory _ e J) B)) ∧
    ∀ (P : Block.Padding X Block) e pub (T : Merkle.Tree Pk Block D N),
      let J := (aesRotate (padded 14 10 109 c t).G.K S P).jobs (ν := ν) o 3
      let L := Block.labelling (S := S) aesPerm P; let W := rom H (directoryLaw _ e J)
      ∀ B, Law.Calls Sum.isRight B q → Leaves (·.proofs.length ≤ p) B → Agreement.Twice.forks L pub T (directory _ e J) W B ≤
        5 * extErr (padded 14 10 109 c t) (41 * ν + 648) q 0 p + W.Pr ((·.isSome) <$> Agreement.Twice.finder L pub T (directory _ e J) B) :=
  ⟨fun long e pub T B b d => ((auditAscon G S Pk D N R H long c t ν 3 q p o e pub T).1 B b d).trans (by norm_num),
    fun P e pub T B b d => ((auditAes G X S Pk D N R H P c t ν 3 q p o e pub T).1 B b d).trans (by norm_num)⟩
open Anchored in
/-- Theorem 3 for Ascon with the keys extracted before the challenge, in numbers, beside a random oracle. -/
theorem known_total (X S C Sd A N : Type) [Fintype S] [Nonempty S] [Fintype Sd] [Nonempty Sd] (W₀ : Env ℕ fun _ => Bool) (long : Bool)
    (c t ν n q q' p M : ℕ) (o e know) (H : Hash X S F320 C Sd) (T : Merkle.Tree (Pk S F320) F320 F320 N) :
    let J := anchoredJobs (padded 8 9 106 c t).G.K S long (ν := ν) (ν' := ν) o o 1
    let Γ := directory (padded 8 9 106 c t) e J
    let W := rom (Core.beside W₀ (.random fun _ => unif _)) (directoryLaw _ e J)
    ∀ B : Nizk.World (Others _ S F320 C A Sd) _ (Rooted X _ S F320 _ C A _ N n), T.Apart → (cipher long).Sums (2 ^ 40) (1 / 2 ^ 128) →
    Law.Calls Sum.isRight B q → Law.Calls (· matches .inl (.inr _)) B q' → Leaves (·.proofs.length ≤ p) B →
    ν ≤ 20 → q + q' + p + n ≤ M → M ≤ 2 ^ 106 →
    wins Γ W (challenged Rooted.toFork B) (·.1.proofs) (fun r => (∀ i, (r.1.g i).entries.length ≤ 2 ^ 39) ∧
      (∀ i, let x := r.1.closing i; (.direct (H.pub x.1) [], (know x.2.2.2.2).1) ∈ r.1.proofs ∧
        (.direct (H.pub x.2.1) [], (know x.2.2.2.2).2) ∈ r.1.proofs) ∧
      r.1.Passes (cipher long) H T (r.1.proofs.map (·.1)) r.2 ∧ ¬ r.1.Agrees (cipher long) H) ≤ 1.2 * M / 2 ^ 107 +
    W.Pr ((·.isSome) <$> earlyFinder Γ (pok H know) (challenged Rooted.toFork B) (·.1.proofs)
      (fun r w => r.1.suspects (cipher long) H T (keys w)) (Sum.elim (·.Holds (cipher long) H) T.Holds)) := by
  intro J Γ W B a s b b' d v h h'
  refine (Eq.trans_le ?_ (theorem3KnownAscon X S C Sd A _ N _ W₀ long c t ν ν 1 n _ q q' p _ o o e H T know B a (by positivity) s b
    (by convert b' using 2 with x; rcases x with (_ | _) | _ <;> rfl) d)).trans (add_le_add ?_ le_rfl)
  · congr 1; funext r; congr 1
    · exact propext (forall_congr' fun i => by omega)
    · congr 1; simp [Fork.Knows, pok]
  · rw [max_self]; exact (theorem3Figure c t ν q n q' p _ v (by positivity) le_rfl).2.1 M h h'
open Anchored in
/-- Theorem 3 with early extraction covers any number of rotations, and an answer of absence also passes for the whole history. -/
theorem known_plain {X Key S F Sh C Sd A P : Type} [Field F] [Fintype F] [AddCommGroup Sh] [Fintype Sd] [Nonempty Sd]
    (c : Cipher Key F Sh) (H : Hash X S F C Sd) (know : A → P × P) (n : ℕ) (s : Setting F Sh) :
    Bound (n := n) c H know id (fun o shown γ => o.Passes c H shown γ ∧ ¬ o.Agrees c H) (·.suspects c H) (·.Holds c H) ∧
    ∀ (o : Fork X Key S F Sh C A P n) shown γ y, o.a = .absent y → o.Passes c H shown γ → { o with part := false }.Passes c H shown γ :=
  ⟨theorem3_known _ _ _ _ _ _ _ _ _ c H know n s, fun o shown γ y e h => by
    have := current _ _ _ _ _ _ _ _ _ c H n o shown γ h
    split at this
    · exact this
    · simp_all⟩
/-- Lemma 1 in both directions, and an audited rotation that moves labels keeps each entry. -/
theorem lemma1_pin {K F : Type} [Field F] [CharP F 2] (E : K → Equiv.Perm F) (g g' : Gen K F) (h : g.odd ≠ g'.odd) :
    (∀ y y' u, Rotates E g g' y y' → label E g' u = y' → label E g u = y) ∧
    ∀ (V : Type) (old new : F → Option V) (rows : List (F × F)), SameLeaves old new rows → (∀ r ∈ rows, Rotates E g g' r.1 r.2) →
      ∀ u, new (label E g' u) = old (label E g u) :=
  ⟨fun y y' u r => ((lemma1 K F E g g' h).1 y y' r u).2, fun V old new rows s r => presence K F F E g g' id V old new rows s r⟩
/-- The values for an ideal permutation at the page's sizes: binding, few keys, sums, and sums of inverses. -/
theorem ideal_values {F K Sh Q : Type} {A : Q → Type} [Field F] [AddCommGroup K] [AddCommGroup Sh] [Fintype F] [Fintype K]
    (inn out : K →+ F) (cut : F → K) (short : F →+ Sh) :
    (∀ (W : Env Q A) D (q : ℕ), Ideal.Sized 128 inn out → Law.Calls Sum.isLeft D q → q ≤ 2 ^ 128 → Ideal.ideally (fun P => W.Pr
      ((fun r : F × K × K => r.2.1 ≠ r.2.2 ∧ Ideal.keyed inn out P r.2.1 r.1 = Ideal.keyed inn out P r.2.2 r.1) <$> Ideal.fixing P D)) ≤
        (q + 2) ^ 2 / 2 ^ 320) ∧
    (∀ ε, ε = mass (unif (Equiv.Perm F)) {P | ∃ h y, 4 < Set.encard {k | Ideal.keyed inn out P k h = y}} →
      (Ideal.Sized 128 inn out → ε ≤ 1 / 2 ^ 326) ∧ (Ideal.Sized 136 inn out → ε ≤ 1 / 2 ^ 286)) ∧
    (card F = 2 ^ 320 → Nat.card short.ker = 2 ^ 160 →
      mass (unif (Equiv.Perm F)) {P | ¬ (Ideal.cipher inn out cut short P).Sums (2 ^ 40) (1 / 2 ^ 159)} ≤ 1 / 2 ^ 2 ^ 40) ∧
    ∀ (L W : Type) [AddCommGroup L] [Module (ZMod 2) L] [Field W] [Algebra (ZMod 2) W] [Fintype W] [Fintype (L →ₗ[ZMod 2] W)]
      (T : Finset L), T.Nonempty → T.card ≤ 2 ^ 40 → card W = 2 ^ 176 →
      mass (unif ((L →ₗ[ZMod 2] W) × W)) {γ | ∑ l ∈ T, (γ.1 l + γ.2)⁻¹ = 0} < 1 / 2 ^ 134 := by
  refine ⟨fun W D q s a b => ((ideal_binding _ _ _ _ inn out W D q s.inj a (by rw [s.block]; omega)).2 (by omega)).1 s, ?_,
    (ideal_sums _ _ _ inn out cut short).2, fun L W _ _ _ _ _ _ T a b c => (inverse_sums L W T _ a b).2 c le_rfl⟩
  rintro _ rfl
  have e : {P | ∃ h y, 4 < Set.encard {k | Ideal.keyed inn out P k h = y}} = {P | ¬ (Ideal.cipher inn out cut short P).Few 4} := by
    simp [Anchored.Cipher.Few, Ideal.cipher]
  rw [e]
  exact ⟨fun s => (ideal_few _ _ _ inn out cut short s.inj).2.1 s, fun s => (ideal_few _ _ _ inn out cut short s.inj).2.2 s⟩
/-- Under many keys and with planted values, only the calls to `P` are counted, and the values are the page's. -/
theorem many_values {F K Q : Type} {A : Q → Type} [Field F] [AddCommGroup K] [Fintype F] [Fintype K] (inn out : K →+ F) (W : Env Q A)
    (s : Ideal.Sized 128 inn out ∨ Ideal.Sized 136 inn out) (q n : ℕ) (hq : q ≤ 2 ^ 128) :
    (∀ D : Prog _ (Two (fun _ : Bool × F => F) (Two A fun _ : Unit => Fin 4 → F × F)) Prop, Law.Calls Sum.isLeft D q →
      Law.Calls (· matches .inr (.inr _)) D n → n ≤ 2 ^ 88 → |Ideal.ideally fun P => manyWeak W (fun k => Ideal.keyed inn out P k)
        (Ideal.fixing P D)| ≤ 1.001 * q / 2 ^ 128 + (4 * n) ^ 2 / 2 ^ 318) ∧
    (∀ d m (D : Prog _ (Two (fun _ : Bool × F => F) (Two A (Plant.Reply (d := d) m))) Prop), Law.Calls Sum.isLeft D q →
      Law.Calls (· matches .inr (.inr _)) D n → d * n ≤ 2 ^ 56 → (d + m) * n ≤ 2 ^ 126 →
      |Ideal.ideally fun P => planted W (Ideal.keyed inn out P) (Ideal.fixing P D)| ≤ 2.01 * q / 2 ^ 128 + ((d + m) * n) ^ 2 / 2 ^ 318) ∧
    ∀ (f : K → F → F) (D : Prog _ (Two A fun _ : Unit => Fin 4 → F × F) Prop), Law.Calls Sum.isRight D n →
      manyWeak W f D = ∑ i ∈ Finset.range n, weakPrf W f (oneOf f i D) :=
  ⟨fun D a b c => by
      simpa using ((tight_many F K Q A 4 inn out W D q n a (by convert b using 2)).2 s hq).1
        (by omega) (Nat.zero_le _),
    fun d m D a b c e => by
      simpa using ((tight_planted F K Q A d m inn out W D q n a (by convert b using 2)).2 s hq).2.1 e c,
    fun f D => (many_from_one Q K F A 4 W f D).1 n⟩
open Anchored in
/-- What the walk of Lemma 4 says of each step, and the label at which Lemma 3 starts a lookup. -/
theorem lemmas_pin {X Key S F Sh C Sd A : Type} [Field F] [AddCommGroup Sh] (c : Cipher Key F Sh) (H : Hash X S F C Sd)
    (g : Anchored.Gen S F Sh C A) :
    (∀ k a b l z, Leads c H k g a (b :: l) z → b ∈ g.entries ∧ b.2.kind = .update ∧
      b.1 = c.E (c.r k (H.points g.pk a.1 0)) (H.points g.pk a.1 4) ∧ Leads c H k g b l z) ∧
    ∀ (w : Proved c S) stop e x a part, Setting F Sh → H.Audited w.shown g stop → Anchored.Accepts c H part w.shown g e x a →
      (∀ b ∈ suspects c H w.keys (fun _ : Fin 1 => g) (a.rebuilt c H x g.pk), ¬ b.Holds c H) →
      ∃ k, c.opens (H.pub g.pk) k ∧ a.label = c.E k ((H.mask g.pk).1 * H.name x + (H.mask g.pk).2) :=
  ⟨fun _ _ _ _ _ h => ⟨h.1, h.2.1, (congrArg Prod.fst h.2.2.1).symm, h.2.2.2⟩, fun w stop e x a part s u v n =>
    have ⟨⟨k, m, o⟩, r⟩ := lemma3 _ _ _ _ _ _ _ _ c H w g stop e x a part s u v n; ⟨k, o, r k m o⟩⟩
/-- The quantum bounds on a running transcript and on digests. Honest proofs fail only if no counter passes. -/
theorem running_pin (F : Whole) {T R J W Wit G : Type} [Fintype T] [Fintype W] {z : Size} (L : Lists F.G.K (Empty ⊕ T) R J W z)
    (U : L.Use Wit) (e : Lists.Writes F L) {RG : G → Type} (E : Env G RG) (s : Lists.Sized F) (f : Lists.Fit F L) :
    (∀ a B q d h, U.Reads → Quantum.Tabled E a → Qrom.Counted (Sum.elim a Qrom.all) Sum.isRight 1 q d h B →
      (U.running e).sound (rom E Pt.law) B ≤ 3 * work (Lists.wrap F L).S L.rel q d h / 2 ^ 128) ∧
    (∀ a B q d h, U.Reads → Quantum.Tabled E a → Qrom.Counted (Sum.elim a Qrom.all) Sum.isRight 1 q d h B →
      let w := work (Lists.wrap F L).S L.rel q d h
      U.system.sound (rom E Pt.law) B ≤ w / 2 ^ 129 + Select.chainBound w (3 / 2 ^ 128) (2 ^ 256) (z.steps.length + 4)) ∧
    (U.running e).Complete Pt.law (stall F.z (valid F.G F.z (Fits F.G F.tree F.cap))) ∧
    ∀ (Key Pub U Y S I : Type) [Fintype I] (C : Keys F.G.K Key Pub U Y) e (rel : S → Key × Key → Prop) (J : I → Job C rel) q B,
      (∀ i, Nonempty ((J i).live F).St) → Nonempty (S × Key × Key) → Law.Calls Sum.isRight B q → Leaves (fun x => Listed J x.1) B →
      (directory F e J).incomplete (rom E (directoryLaw F e J)) B ≤ card I * stall F.z (valid F.G F.z (Fits F.G F.tree F.cap)) q :=
  ⟨fun a B q d h => theorem1Running F _ _ _ _ _ _ L U e G RG E a B q d h s f,
    fun a B q d h => theorem1Quantum F _ _ _ _ _ _ L U G RG E a B q d h s f, runningComplete F _ _ _ _ _ _ L U e s f,
    fun _ _ _ _ _ _ _ C e rel J q B => completes F _ _ _ _ _ _ C e rel J G RG E q B s⟩
/-- The objects of the instances exist: trees on the 320 or 128 bits of a label, and a padding of 96-bit inputs. -/
theorem objects {Pk D N : Type} (z : N) :
    (∀ h, ∃ T : Merkle.Tree Pk F320 D N, T.hash = h ∧ T.bits.length = 320 ∧ T.Apart) ∧
    (∀ h, ∃ T : Merkle.Tree Pk Block D N, T.hash = h ∧ T.bits.length = 128 ∧ T.Apart) ∧
    Nonempty (Block.Padding (Fin 12 × Fin 8 → ZMod 2) Block) := by
  have bit : ∀ a b : ZMod 2, decide (a = 1) = decide (b = 1) → a = b := by decide
  refine ⟨fun h => ⟨⟨h, z, Finset.univ.toList.map fun (i : Fin 5 × ZMod 64) y => F320.lanes y i.1 i.2 = 1⟩, rfl, by simp,
      fun _ _ e => F320.lanes.injective (funext₂ fun i j => bit _ _ (e _ (List.mem_map.2 ⟨(i, j), by simp, rfl⟩)))⟩,
    fun h => ⟨⟨h, z, Finset.univ.toList.map fun (i : Place) y => y i = 1⟩, rfl, by simp,
      fun _ _ e => funext fun i => bit _ _ (e _ (List.mem_map.2 ⟨i, by simp, rfl⟩))⟩,
    ⟨⟨fun x p => if h : p.1.val < 12 then x (⟨_, h⟩, p.2) else 0, Pi.single (15, 0) 1, Pi.single (15, 1) 1, fun x y e => ?_,
      fun e => by simpa using congrFun e (15, 0), fun x => ⟨fun e => by simpa using congrFun e (15, 0), fun e => by simpa using congrFun e (15, 1)⟩⟩⟩⟩
  funext p; simpa using congrFun e (p.1.castLE (by decide), p.2)
/-- The real servers pass the test of Lemma 2, so it tells them from each simulator. -/
theorem real_pin {Q K Seed X F : Type} {R : Q → Type} (μ : PMF (Theft.Table R)) [Fintype Seed] [Nonempty Seed] [Fintype X]
    [Field F] [Fintype F] (keys : PMF K) (x : Bool → X) (h : x false ≠ x true) (E : K → Equiv.Perm F) :
    (∀ odd, 1 - 1 / (card F : ℝ) ≤ (Theft.realAlternating (Seed := Seed) E keys odd).passes x μ) ∧
    ∀ (pad : X → F) r r', pad.Injective → 1 ≤ (Theft.realBlock (Seed := Seed) E keys pad r r').passes x μ :=
  ⟨fun odd => ((Theft.realPasses Q R μ K Seed X keys x h).1 F E odd).ge,
    fun pad r r' i => ((Theft.realPasses Q R μ K Seed X keys x h).2 F E pad r r' i).ge⟩
end Vrf.Transparency.Witness

namespace Vrf.Transparency.Bytes
open Classical Common Vrf.Math Vrf.Vole Vrf.Nizk
/-- On the crate's hashes, for any names and any cut into shards: Theorem 2 at 12 generations, lookups of 3 labels, 2^40 proofs
and 2^20 counters. -/
theorem two_total (X : Type) (cap : ℕ) (long : Bool) (q : ℕ) (cut : List (F320 × F320) → List (List (F320 × F320))) :
    let L := Alternating.labelling (S := Word 127) (Nets.E (long := long))
    let Γ := (system (cap := cap) builds 3 2 (2 ^ 20)).comap (sizeHom long) id fun _ w => (pick long w).getD (0, 0)
    let W := Alternating.world (X := X) (S := Word 127) (F := F320) (law cap)
    ∀ A : Attacker _ X F320 F320 _ _ _ _ 12, 2 ^ 16 ≤ cap → (∀ l, ∀ s ∈ cut l, s ⊆ l) → (∀ b, (run cut b A).Fits q (2 ^ 40)) →
    |W.Pr (L.real Γ (Prod.fst <$> run cut false A)) - W.Pr (L.real Γ (Prod.fst <$> run cut true A))| ≤
      52 * q / 2 ^ 128 + 0.6 / 2 ^ 61 + 26 * (q + 2 ^ 61) ^ 2 / 2 ^ 256 + ∑ b, ∑ two, ∑ test, ∑ j : Fin 12,
        |weakPrf W (fun k => Nets.E (long := long) k)
          (Alternating.reduction j (L.teller Γ id Says.pubs two test j ((fun r => r.1 ∧ (two → r.2 = some j)) <$> run cut b A)))| := by
  intro L Γ W A a c f
  refine (theorem2 X cap builds long 12 3 2 _ q _ cut A (by omega) two_pos (by norm_num) c f).trans (add_le_add ?_ le_rfl)
  have := (bytesFigure cap q (by omega)).2
  have := (stray_le long).2
  push_cast; linarith
/-- The audit on the crate's hashes, where a root hashes the 56 bytes of a public key. With the
crate's limits, both games are won with at most 4M/2^128 beside the finder, for M up to 2^125. -/
theorem audit_total (G A N : Type) (R : G → Type) (H : Env G R) (cap : ℕ) (long : Bool) (t c q p : ℕ) (T : Merkle.Tree (ℕ × ℕ) F320 A N) :
    let L := Alternating.labelling (S := Word 127) (Nets.E (long := long))
    let Γ := (system (cap := cap) builds (2 ^ 16) t c).comap (sizeHom long) id fun _ w => (pick long w).getD (0, 0)
    let W := rom H (law cap)
    let M : ℝ := q + p * 2 ^ 28
    384 ≤ cap → M ≤ 2 ^ 125 → (∀ B, Law.Calls Sum.isRight B q → Leaves (·.proofs.length ≤ p) B →
      Agreement.Published.twice L T Γ W B ≤ 4 * M / 2 ^ 128 + W.Pr ((·.isSome) <$> Agreement.Published.twiceFinder L T Γ B)) ∧
    ∀ B, T.Apart → Law.Calls Sum.isRight B q → Leaves (·.proofs.length ≤ p) B →
      Agreement.Published.run L T Γ W B ≤ 4 * M / 2 ^ 128 + W.Pr ((·.isSome) <$> Agreement.Published.runFinder L T Γ B) := by
  intro L Γ W M a m
  have h := audit G A N R H cap builds long (2 ^ 16) t c q p T a le_rfl
  have := q.cast_nonneg (α := ℝ); have := p.cast_nonneg (α := ℝ)
  have l : (q + p * most (2 ^ 16) : ℝ) ≤ M := by norm_num [most, M]; nlinarith
  have s := (pow_le_pow_left₀ (by positivity) l 2).trans ((sq _).trans_le (mul_le_mul_of_nonneg_left m (by positivity)))
  have e : (3 * (q + p * most (2 ^ 16)) / 2 ^ 128 + 7 * (q + p * most (2 ^ 16)) ^ 2 / 2 ^ 256 : ℝ) ≤ 4 * M / 2 ^ 128 := by
    have : 0 ≤ M := by positivity
    generalize (q + p * most (2 ^ 16) : ℝ) ^ 2 = y at s ⊢
    generalize (q + p * most (2 ^ 16) : ℝ) = x at l ⊢
    clear_value M; linarith
  exact ⟨fun B x y => (h.1 B x y).trans (add_le_add e le_rfl), fun B w x y => (h.2 B w x y).trans (add_le_add e le_rfl)⟩
/-- For a public key read from bytes, the crate's verifier accepts each proof of knowledge that the crate's prover returns, and
different statements count as different. -/
theorem crate_runs (cap : ℕ) (long : Bool) (g b) (k : Key long) (π) : ∀ p ∈ Vole.val g (readPub (cap := cap) b),
    (Nets.E k p.h = p.c → Live (long, .key p) → some π ∈ (fixed g (do
      proveKey (k, p) (read (← sample (unif (Fin 2048 → Word 128)))))).support → Vole.val g (verifyKey long p π) = true) ∧
    ∀ a, ¬ (system (cap := cap) builds 1 1 1).same (long, .key p) (long, .labels p [a]) := by
  intro p hp
  obtain ⟨v, -, -, r, m, -⟩ := isCrate cap builds 1 long
  refine ⟨fun o l s => ?_, fun a s => ?_⟩
  · have := complete cap builds (2 ^ 16) 1 (2 ^ 32) g (long, .key p) ⟨long, k, k⟩ π le_rfl ((rel_pin long p p [] k k).1.2 ⟨o, rfl⟩)
      (by simpa [Claim.says, Says.pubs] using r g b p hp) (by rw [m g p (k, k) l]; exact s)
    rw [v, val_bind, val_ite] at this
    split at this
    exacts [this, nomatch this]
  · have := (same cap builds 1 1 1 g _ _ (by
      simp only [List.forall_mem_cons]
      exact ⟨⟨trivial, by simpa [Claim.says, Says.pubs] using r g b p hp⟩, ⟨le_rfl, by simpa [Claim.says, Says.pubs] using r g b p hp⟩, nofun⟩)).1 s
    simp [Claim.back] at this
/-- For public keys that hold their hashes, the crate's verifier accepts each proof of a rotation that the crate's prover returns,
and each proof of labels that the crate's verifier accepts is accepted by the system. -/
theorem crate_rotates (cap : ℕ) (long : Bool) (g) (k k' : Key long) (p p' : Pub) (π) (a : Vole.val g (hashed (cap := cap) p) = true) :
    (∀ l, Vole.val g (hashed (cap := cap) p') = true → rel (long, .rotation p p' l) ⟨long, k, k'⟩ → Live (long, .rotation p p' l) →
      l.length = 2 ^ 18 → some π ∈ (fixed g (sample (unif (Fin 2048 → Word 128)) >>= fun a =>
        proveRotation (builds long) (k, p) (k', p') (l.map (·.1)) (l.map (·.2)) (read a))).support →
      Vole.val g (verifyRotation (builds long) p p' (l.map (·.1)) (l.map (·.2)) π) = true) ∧
    (∀ x : Fin 3 → Bytes, ∀ y ∈ Vole.val g (verifyLabels long p x π), Vole.val g ((system (cap := cap) builds (2 ^ 16) 1 (2 ^ 32)).verify
      (long, .labels p (List.ofFn fun i => (Vole.val g (input (x i)), y i))) (π.drop 120)) = true) ∧
    ∀ x : Fin 3 → Bytes, let l := List.ofFn fun i => let u := Vole.val g (input (x i)); (u, (keys long).label k p u)
      Live (long, .labels p l) → fixed g (do proveLabels (k, p) x (read (← sample (unif (Fin 2048 → Word 128))))) =
        fixed g (Option.map ((l.flatMap fun a => le 40 (num320 a.2)) ++ ·) <$>
          (system (cap := cap) builds (2 ^ 16) 1 (2 ^ 32)).prove (long, .labels p l) ⟨long, k, k⟩) := by
  obtain ⟨-, v, w, -, -, m', m⟩ := isCrate cap builds 1 long
  refine ⟨fun l a' r lv n s => ?_, fun x y h => w g p 3 x π y h a, fun x => m' g p (k, k) 3 x (by norm_num)⟩
  have := complete cap builds (2 ^ 16) 1 (2 ^ 32) g _ _ π le_rfl r (by simpa [Claim.says, Says.pubs] using ⟨a, a'⟩) (by
    rw [m g p p' l (k, k') lv ⟨((rel_pin long p p' l k k').2.2.1 r).2.2.1, by rw [n]; decide, by rw [n]; decide⟩]; exact s)
  rw [v, val_bind, val_ite] at this
  split at this
  exacts [this, nomatch this]
end Vrf.Transparency.Bytes
