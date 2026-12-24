import Vrf.Symmetric.AnyKey.Witness.Instances
import Vrf.Symmetric.Ideal.Witness.Met
/-! # Owners with a quantum query meet the efforts, in the worlds of the theorems -/
noncomputable section
namespace Vrf.Symmetric.AnyKey.Witness
open Classical Vrf.Core Vole AsconVrf Fintype _root_.Vrf.Symmetric.Ideal.Witness
open Common hiding beside right PK Block
variable {Q α : Type} {R : Q → Type}

/-- One query on the calls c, and then a or b by its result. -/
def picks (c : Fin 2 → Q) (φ : ∀ i, R (c i) → F2) (a b : α) : Unit → Prog Q R α := fun _ => sums c φ >>= fun p => pure (if p then a else b)
/-- The same query below the message that fixes the key of a, and then the proof of a or none. -/
def fixes (S : Verifier Q R) (c : Fin 2 → Q) (φ : ∀ i, R (c i) → F2) (a : S.Claim) : S.Owner 1 Unit := fun _ =>
  sums (fun i => .inl (c i)) φ >>= fun p => .ask (.inr (fun _ => a.1, ())) fun _ => .ret fun _ => if p then some a.2.2 else none
/-- Owners for the four games of AnyKey fit one query in one layer. -/
def Owners (S : Verifier Q R) (c : Fin 2 → Q) (φ : ∀ i, R (c i) → F2) (a b : S.Claim) : Prop := let e := Effort.quantum 1 1 0
  (e.Fits Qrom.all (picks c φ [a] [b] ()) ∧ Short 1 (picks c φ [a] [b])) ∧ e.Fits Qrom.all (picks c φ (a, b.2.2) (b, a.2.2) ()) ∧
    e.Fits Qrom.all (picks c φ a b ()) ∧ e.Fits Sum.isLeft (fixes S c φ a ())
theorem owners (S : Verifier Q R) (c φ a b) : Owners S c φ a b :=
  ⟨⟨counted_after (fun _ => rfl) fun _ => trivial, Hop.leaves_bind (Hop.leaves_true _) fun p _ =>
      show (if p then [a] else [b]).length ≤ 1 by split <;> rfl⟩, counted_after (fun _ => rfl) fun _ => trivial,
    counted_after (fun _ => rfl) fun _ => trivial, counted_after (fun _ => rfl) fun _ => ⟨le_rfl, fun _ => trivial⟩⟩

abbrev bytes : In32 → Bytes := Coded.str
def key₀ : {x : Bytes // x.length = 56} := ⟨List.replicate 56 0, by simp⟩
abbrev L := lean In32 (Crt.even 9 112) 136 (Real.sizes (2 ^ 48 / 9) 64) (.derived ()) 0
abbrev Scripts32 := Script (S := S₀) (rel In32 (Math.Gf 128)) Real.Long
instance : Finite (St In32) := .of_injective (fun s => (s.pk, s.x, s.y, s.d, s.h)) (by rintro ⟨⟩ ⟨⟩ ⟨⟩; rfl)
instance : Finite Scripts32 := inferInstanceAs (Finite ((St In32 × Real.Long × S₀.First × Unit) ×
  Option ((Fin 4 → Math.Gf 128) × (Fin 4 → Math.Gf 128) × Unit) × (Fin 1 → Option Unit) × Option ((Fin 8 → Math.Gf 128) × Math.Gf 128)))
def script32 (σ : Real.Long) : Scripts32 := ((⟨0, 0, 0, 0, 0, ()⟩, σ, (0, 0, 0), ()), none, fun _ => none, none)
instance : Fintype Scripts32 := .ofFinite _
instance : Nonempty Scripts32 := ⟨script32 0⟩
abbrev zr : Sizes := ⟨Real.Long, Unit, Scripts32, Unit, 2 ^ 32, 2 ^ 48 / 9, 2 ^ 64, false, false⟩
/-- The premises of HashedAnyKey on inputs of 32 bytes, with digests of 256 bits, and with whole transcripts as digests. -/
def TreesMeet : Prop := (L.toForm.Page 112 ∧ L.toForm.Ground 112 ∧ (∃ y ∈ Count.sets, L.Shaped y) ∧ 2 ^ 256 ≤ card L.z.Salt) ∧
  let L := lean In32 (Crt.even 9 112) 136 zr (.derived ()) 0
  L.toForm.Page 112 ∧ L.toForm.Ground 112 ∧ (∃ y ∈ Count.sets, L.Shaped y) ∧ Nonempty (Script (S := L.S) L.R L.z.Salt ↪ L.z.D)
theorem treesMeet : TreesMeet :=
  ⟨⟨Real.page (by decide) _ rfl rfl (Real.card_bits 256).ge, grinds _ _ (by norm_num) rfl rfl,
    ⟨(9, 112, 17), by decide +kernel, rfl, Real.card_bits _, by decide⟩, (Real.card_bits 256).ge⟩,
  Real.page (by decide) _ rfl rfl ((Real.card_bits 256).ge.trans (card_le_of_injective script32 fun _ _ e => congrArg (·.1.2.1) e)),
    grinds _ _ (by norm_num) rfl rfl, ⟨(9, 112, 17), by decide +kernel, rfl, Real.card_bits _, by decide⟩, ⟨.refl _⟩⟩
def proof₀ : Proof (naming (S := L.S) (lean In32 (Crt.even 9 112) 136 L.z (.derived ()) 0).ops Stmt.name) :=
  { sent := (), fix := 0, garbled := 0, opening := fun _ _ => 0, hidden := 0
    later := { m0 := (), α := 0, m1 := (), msgs := fun _ => (), a := 0, c := 0, ctr := ⟨0, by decide⟩ } }
/-- On inputs of 32 bytes, with the query on two points of the outer hash: the crate, the crate on bytes, the verifier of all sets,
and hashed trees at 9 trees and 112 bits. -/
def OwnersMeet : Prop := bytes.Injective ∧ (∀ s : Coded.Size, let u := Coded.setting s; let π := Coded.parse s In32 []
  u.Crate ∧ u.Wired ∧ Owners (AsconVrf.crate In32 u).toVerifier (fun i => .inr ((0, 0), fun _ _ => i)) (fun _ y => y 0) ((0 : PK), (0 : In32), π) ((0 : PK), (1 : In32), π) ∧
    Owners (Coded.scheme s bytes).toVerifier (fun i => .inl (.inl (.output, [i.castLE (by decide)]))) (fun _ y => y 0) (key₀, 0, []) (key₀, 1, [])) ∧
  Owners (Coded.anySet bytes) (fun i => .inl (.inl (.output, [i.castLE (by decide)]))) (fun _ y => y 0) (key₀, 0, .fast, []) (key₀, 0, .slow, []) ∧
  Owners (hashedBy In32 L.G 136 L.z (.derived ()) Stmt.name).toVerifier (fun i => .inr ((0, 0), fun _ _ => i)) (fun _ y => y 0)
    ((0 : PK), (0 : In32), (0 : Block), proof₀) ((0 : PK), (0 : In32), (1 : Block), proof₀)
theorem ownersMeet : OwnersMeet :=
  ⟨Coded.str_injective, fun s => ⟨Coded.setting_crate s, Coded.setting_wired s, owners .., owners ..⟩, owners .., owners ..⟩
abbrev runs := scripted In32 (Crt.even 9 112) 136 zr (.derived ()) (.refl _)
def proof₁ : runs.Proof := ((0 : Block),
  { sent := (), fix := 0, garbled := 0, opening := fun _ _ => 0, hidden := 0
    later := { m0 := (), α := 0, m1 := (), msgs := fun _ => (), a := 0, c := 0, ctr := ⟨0, by decide⟩ } })
/-- The same owners for a running transcript, and the premises of Unique at the frame of the crate. -/
def MoreMeet : Prop := Owners runs.toVerifier (fun i => .inr ((0, 0), fun _ _ => i)) (fun _ y => y 0) ((0 : PK), (0 : In32), proof₁) ((1 : PK), (0 : In32), proof₁) ∧
  ∀ s : Coded.Size, let P := Coded.P s In32; let F := aesFrame In32 P; let Γ := aesSystem P Stmt.name 0
    Math.Steady (aesWorld In32 (Coded.setting s)) ∧ F.Forces (Vole.Outer.fixed P.R ((), fun _ _ => ())).rel ∧ (∀ t π, NoDraw (Γ.verify t π)) ∧
      Nonempty (F.core Γ).Claim
attribute [local irreducible] NoDraw in
theorem moreMeet : MoreMeet := ⟨owners .., fun s => ⟨Math.steady_of_whole (whole_aes _), (framed In32 _ _ _ _ _ _ _ _ _ s.G _ _).1,
  fun t π => (congrArg NoDraw (Coded.verify_eq s t π)).mpr (brief_cipher (P := Coded.P s In32) Stmt.name t π).1, ⟨(0, 0, Coded.parse s _ [])⟩⟩⟩
/-- A user's opponent that asks for a proof at x and names x', for each scheme, and one that also asks for a challenge. -/
def seeker (S : Scheme Q R) (x x' : S.In) (a : S.Aux) : (S.system (S.lasting 1)).Player (Fin (S.lasting 1).n × S.In × S.Aux) := fun _ =>
  .ask (.inr (.act (.prove 0 x a))) fun _ => .ret ((0 : Fin 1), x', a)
def challenger (S : Scheme Q R) (z : Q) (x x' : S.In) (a : S.Aux) : (S.system (S.lasting 1 false true)).Tester := fun _ =>
  .ask (.inl z) fun _ => .ask (.inr (.inl (.act (.prove 0 x a)))) fun _ => .ask (.inr (.inr (0, x'))) fun y => .ret y.isSome
/-- The first, at the recommended set, typed and on bytes, and with hashed trees. -/
def seekerTyped := seeker (AsconVrf.crate In32 (Coded.setting .recommended)) (0 : In32) (1 : In32) ()
def seekerWritten := seeker (Coded.writing .recommended bytes).scheme (0 : In32) (1 : In32) ()
def seekerHashed := seeker (hashedBy In32 L.G 136 L.z (.derived ()) Stmt.name) (0 : In32) (1 : In32) ()
/-- On bytes they make one request, and the second one call of an oracle. The first also makes one request in the typed schemes. -/
def Users : Prop := (∀ s : Coded.Size, let S := Coded.scheme s bytes; let A := challenger S (.inl (.inl (.output, []))) 0 1 ()
  (∀ k, Law.Calls Sum.isRight (seeker S 0 1 () k) 1) ∧ (∀ k, Law.Calls Sum.isLeft (A k) 1) ∧ (∀ k, Law.Calls onRequest (A k) 1) ∧
  ∀ k, Law.Calls Sum.isRight (seeker (AsconVrf.crate In32 (Coded.setting s)) (0 : In32) (1 : In32) () k) 1) ∧
  L.G.Exact ∧ ∀ k, Law.Calls Sum.isRight (seeker (hashedBy In32 L.G 136 L.z (.derived ()) Stmt.name) (0 : In32) (1 : In32) () k) 1
theorem users : Users :=
  ⟨fun _ => ⟨fun _ => ⟨le_rfl, fun _ => trivial⟩, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩,
    fun _ => ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩,
    (Crt.exact_sets (9, 112) (by decide)).1, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
/-- A single output has the share 2^-256, as bits and as bytes, and so has each input in a uniform draw of one. -/
def Shares : Prop := mass (unif Cipher.Dg) {0} ≤ 1 / 2 ^ 256 ∧ mass ((unif Cipher.Dg).map Coded.str) {Coded.str (0 : Cipher.Dg)} ≤ 1 / 2 ^ 256 ∧
  ∀ x, mass (unif (Fin 1 → In32)) {xs | ∃ i, xs i = x} ≤ 1 / 2 ^ 256
theorem shares : Shares := by
  have a : mass (unif Cipher.Dg) {0} ≤ 1 / 2 ^ 256 := by simp [mass, unif]; norm_num
  refine ⟨a, le_trans (le_of_eq ?_) a, fun x => ?_⟩
  · rw [mass, PMF.toOuterMeasure_map_apply, mass]; congr 2; ext y; exact Coded.str_injective.eq_iff
  · rw [show {xs : Fin 1 → In32 | ∃ i, xs i = x} = {fun _ => x} by ext xs; simp [funext_iff]]
    simp [mass, unif]; norm_num
/-- The crate on bytes, on inputs of 32 bytes, meets the premises of Written. -/
def WrittenMeets : Prop := ∀ s : Coded.Size, let S := AsconVrf.crate In32 (Coded.setting s); let C := Coded.writing s bytes; let back := Coded.back s bytes
  let E := Coded.typedWorld s (In := In32); let T := (aesFrame In32 (Coded.P s In32)).truth.hashed Cipher.Dg
  C.Faithful back E (Coded.world s) (Coded.Hashes.law s) ∧ Quantum.Tabled E Qrom.all ∧ Quantum.Tabled (Coded.world s) Qrom.all ∧
  Nonempty S.Proof ∧ (∀ pk x π, NoDraw (S.verify pk x π)) ∧ (∀ pk x, C.Undoes back (T.at' pk x)) ∧
  AnyKey S.toVerifier E T (unif Cipher.Dg) (crateErr (Coded.P s In32)) ∧ Correct S E (1 / 2 ^ 1044)
attribute [local irreducible] NoDraw Writing.Undoes in
theorem writtenMeets : WrittenMeets := fun s => by
  intro S C back E T
  have hb : bytes.Injective := Coded.str_injective
  have a := Frame.noDraw_hashed (Y := Cipher.Dg) (aesFrame In32 (Coded.P s In32)) fun t π =>
    (congrArg NoDraw (Coded.verify_eq s t π)).mpr (brief_cipher (P := Coded.P s In32) Stmt.name t π).1
  have b := (Coded.parts s hb).truth
  have c := crate In32 _ (Coded.setting_crate s) (Coded.setting_wired s)
  have d := correct.1 In32 _ (Coded.setting_crate s) (Coded.setting_wired s)
  refine ⟨Coded.faithful s hb, Coded.tabled_typed s, Coded.tabled_world s, ⟨Coded.parse s _ []⟩, ?_, ?_, ?_, ?_⟩
  · exact a
  · exact b
  · exact c
  · exact d
/-! The theorems apply to these owners and players. -/
theorem games {S : Verifier Q R} {E T μ b c φ x y} (h : AnyKey S E T μ b) (o : Owners S c φ x y) {z ε} (s : mass μ {z} ≤ ε) (e : 0 ≤ ε)
    {χ : PMF (Fin 1 → S.In)} (t : ∀ x, mass χ {xs | ∃ i, xs i = x} ≤ ε) : True := by
  have := h.wrong _ _ _ o.1.1 o.1.2
  have := h.forks _ _ o.2.1
  have := h.hits _ (fun _ _ => {z}) _ _ o.2.2.1 e fun _ _ => s
  have := fun want => h.steers _ _ _ χ want _ _ o.2.2.2 e t
  trivial
example : True := let ⟨⟨a, b, c, d⟩, _⟩ := treesMeet
  games ((hashed In32 _ 136 112 _ _ a b c).1 d _ (.inl rfl)) ownersMeet.2.2.2 shares.1 (by norm_num) shares.2.2
example : True := let ⟨_, a, b, c, _⟩ := treesMeet
  games ((hashed In32 _ 136 112 _ _ a b c).2 (.refl _)) moreMeet.1 shares.1 (by norm_num) shares.2.2
example (s : Coded.Size) : True := let ⟨a, b, c, _⟩ := ownersMeet.2.1 s; games (crate In32 _ a b) c shares.1 (by norm_num) shares.2.2
example (s : Coded.Size) : True := games (onBytes s _ _ ownersMeet.1).2.2.1 (ownersMeet.2.1 s).2.2.2 shares.2.1 (by norm_num) shares.2.2
example : True := by
  obtain ⟨hb, -, w, -⟩ := ownersMeet
  obtain ⟨T, -, u, v⟩ := allSets _ _ hb
  have := And.intro (u _ _ _ w.1.1 w.1.2) (v _ _ w.2.1)
  trivial
attribute [local irreducible] Law.Calls in
example (s : Coded.Size) : True := by
  have := secretOnBytes s _ _ 2 ownersMeet.1 two_pos _ _ _ (users.1 s).2.1 (users.1 s).2.2.1
  trivial
attribute [local irreducible] NoDraw in
example (s : Coded.Size) : True := by
  obtain ⟨a, b, c, ⟨c₀⟩⟩ := moreMeet.2 s
  have := unique _ _ _ _ _ _ _ _ _ _ _ a b c c₀
  trivial
attribute [local irreducible] NoDraw Writing.Undoes in
example (s : Coded.Size) : True := by
  obtain ⟨f, t, t', n, p, r, y, z⟩ := writtenMeets s
  have := written _ _ _ _ _ _ _ _ _ _ _ _ f t t'
  have := And.intro (this.1 _ _ _ n p r y) (this.2.1 _ z)
  trivial
end Vrf.Symmetric.AnyKey.Witness
