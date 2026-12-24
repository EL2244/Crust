import Vrf.Transparency.Statement.Changed
/-! # Histories under the changed carry check (Lemma 4 and Theorem 3 with marks, for any test on the rows) -/
noncomputable section
namespace Vrf.Transparency.Anchored.Changed
open Classical Common Vrf.Nizk Vrf.Core Alternating
variable {X Key S F Sh Ch C Sd A P N O Br : Type} [Field F] [AddCommGroup Sh] {n : ℕ}
  (c : Cipher Key F Sh) (t : Test Ch F Sh) (H : Hash X S F C Sd) (ρ : Rule F C A)

/-- The link that an entry gives. A marked anchor gives its own digest. -/
def gives (k : Key) (a : Placed S F C) : Link F :=
  c.given k ⟨0, a.2.2.t, a.2.2.c, a.2.2.e, H.digest a, H.points a.1 a.2.1, 0, 0, 0, true, true, ρ.Record a.2.2⟩
/-- The links of each row of a rotation under the keys `k` and `k'`, read from what the challenge hashes. -/
def rows (k k' : Key) (x : Closing S F C A) : List (List (Link F)) :=
  (ρ.kept x.2.2.1 x.2.2.2.2).map (fun a => gives c H ρ k (x.1, a) :: if a.2.kind = .update then [takes c H k a.1 (x.1, a)] else []) ++
    x.2.2.2.1.map fun a => [takes c H k' a.2.2 (x.2.1, a.1, a.2.1)]
/-- The challenge is bad under some keys that open the two public keys. -/
def Cancels (x : Closing S F C A) (γ : Ch) : Prop :=
  ∃ k k', c.opens (H.pub x.1) k ∧ c.opens (H.pub x.2.1) k' ∧ t.Fooled (rows c H ρ k k' x) γ
/-- As in Theorem 3: the pointers lead from `a` through the updates `l` of `g` to an entry that gives the link `z`. -/
def Leads (k : Key) (g : Gen S F Sh C A) : F × Entry F C → List (F × Entry F C) → Link F → Prop
  | a, [], z => gives c H ρ k (g.pk, a) = z
  | a, b :: l, z => b ∈ g.entries ∧ b.2.kind = .update ∧ gives c H ρ k (g.pk, a) = takes c H k b.1 (g.pk, b) ∧ Leads k g b l z
/-- Statements with witnesses, as an extractor gives them. -/
abbrev Proved (S : Type) := List {x : Says S F Sh Ch × Key × Key // rel c t x.1 x.2}
def Proved.shown (w : Proved c t S) : List (Says S F Sh Ch) := w.map (·.1.1)
def Proved.keys (w : Proved c t S) : List Key := Transparency.keys (w.map (·.1.2))

/-- **Lemma 4.** An accepted rotation pairs the old anchors with the new, by walks through updates that were left in. -/
def Lemma4 : Prop := ∀ (X Key S F Sh Ch C Sd A : Type) [Field F] [AddCommGroup Sh] (c : Cipher Key F Sh) (t : Test Ch F Sh)
    (H : Hash X S F C Sd) (ρ : Rule F C A) (w : Proved c t S) (g g' : Gen S F Sh C A) (stop stop' : ℕ) (γ : Ch × Sd) (k k' : Key),
  Setting F Sh → H.Audited (w.shown.map (·.plain)) g stop → H.Audited (w.shown.map (·.plain)) g' stop' →
  Carried H ρ w.shown g g' γ → ¬ Cancels c t H ρ (closing g g') γ.1 → (∀ b ∈ suspects c H w.keys ![g, g'] [], ¬ b.Holds c H) →
  k ∈ w.keys → c.opens (H.pub g.pk) k → k' ∈ w.keys → c.opens (H.pub g'.pk) k' →
  ∃ σ : {a // a ∈ g.anchors} ≃ {a // a ∈ g'.carried},
    ∀ a, ∃ l, Leads c H ρ k (ρ.left g g') a.1 l (takes c H k' (g'.closing (σ a).1.1) (g'.pk, (σ a).1))

/-- `m` is a well-formed successor of `a`: an update with the right `t` that takes the link which `a` gives. -/
def Succeeds (k : Key) (p : Pk S F) (a m : F × Entry F C) : Prop := m.2.kind = .update ∧
  c.E (c.r k (H.points p m.1 0)) (H.points p m.1 1) = m.2.t ∧ gives c H ρ k (p, a) = takes c H k m.1 (p, m)
/-- **A malformed update is confined to its name.** Whatever updates the old tree holds, if its pointers are distinct, then a server
with both keys has new anchors and a choice that pass for every challenge. It marks an anchor only if the link that it takes comes
from an entry whose pointer holds something other than a well-formed successor. -/
def Confines : Prop := ∀ (X Key S F Sh Ch C Sd A : Type) [Field F] [AddCommGroup Sh] (c : Cipher Key F Sh) (G : Ch → Link F → Sh)
    (H : Hash X S F C Sd) (ρ : Rule F C A) (g : Gen S F Sh C A) (p' : Pk S F) (k k' : Key) (start : ℕ),
  Setting F Sh → ρ.mark.Surjective → (∀ l : List F, ∃ r, ∀ y, ρ.out r y ↔ y ∈ l) →
  c.opens (H.pub g.pk) k → c.opens (H.pub p') k' → p'.odd = false → (g.entries.map (·.1)).Nodup →
  (∀ a ∈ g.anchors, c.anchorOk (H.pub g.pk) k (H.anchorRow g.pk a)) → (g.entries.map fun a => (gives c H ρ k (g.pk, a)).1).Nodup →
  ∃ g' : Gen S F Sh C A, g'.pk = p' ∧ g'.start = start ∧
    (∀ γ, ∃ share, ∃ w : Proved c (.ofSum G) S,
      H.Audited (w.shown.map (·.plain)) { g' with share } (start + 1) ∧ Carried H ρ w.shown g { g' with share } γ) ∧
    ∀ b ∈ g'.carried, ρ.Marked b.2 → ∃ a ∈ (ρ.left g g').entries, ∃ m ∈ g.entries,
      gives c H ρ k (g.pk, a) = takes c H k' m.1 (p', b) ∧ ¬ Succeeds c H ρ k g.pk a m

/-- A server's output, as in Theorem 3. -/
structure Fork (X Key S F Sh Ch C A P : Type) [Field F] (n : ℕ) where
  (g : Fin (n + 1) → Gen S F Sh C A) (top : ℕ) (proofs : List (Says S F Sh Ch × P))
  (x : X) (j j' : Fin (n + 1)) (e e' : ℕ) (a a' : Answer Key S F C) (part : Bool)
namespace Fork
variable (o : Fork X Key S F Sh Ch C A P n)
def Passes (shown : List (Says S F Sh Ch)) (γ : Fin n → Ch × Sd) : Prop :=
  Changed.Passes H ρ shown o.g γ o.top ∧ o.e ≤ o.e' ∧ o.e' ≤ o.top ∧ During o.g o.j o.e ∧ During o.g o.j' o.e' ∧
  Accepts c H ρ o.part shown (o.g o.j) o.e o.x o.a ∧ Accepts c H ρ false shown (o.g o.j') o.e' o.x o.a'
/-- What holds of the earlier history `h` and the later history `h'`. -/
structure Keeps (h h' : List (Placed S F C)) : Prop where
  /-- With no mark after epoch `e`, Theorem 3 stands. -/
  grows : (∀ r ∈ h', ρ.Marked r.2.2 → r.2.2.epoch ≤ o.e) →
    if o.part then h <:+ h'.filter (·.2.2.epoch ≤ o.e) else h = h'.filter (·.2.2.epoch ≤ o.e)
  /-- In any case marks stay, and so do the registration and all records of earlier generations. -/
  stays : ∀ r ∈ h, r.2.2.kind ≠ .update ∨ r.2.2.epoch < (o.g o.j).start → r ∈ h'
  /-- If the first lookup is at the last epoch before the second's generation, and none of the updates that it shows in its
  generation is left out, then the name gets no mark, whatever else was left out. -/
  spared : o.e + 1 = (o.g o.j').start → (∀ r ∈ h, r.2.2.kind = .update → (o.g o.j).start ≤ r.2.2.epoch → ¬ ρ.out (o.g o.j').rest r.2.1) →
    ∀ r ∈ h', ρ.Marked r.2.2 → r.2.2.epoch ≤ o.e
def Agrees : Prop := o.Keeps ρ (history c H ρ o.x (o.g o.j).pk o.a) (history c H ρ o.x (o.g o.j').pk o.a')
def suspects (ks : List Key) : List (Break Key S F C) :=
  Anchored.suspects c H ks o.g (rebuilt c H ρ o.x (o.g o.j).pk o.a ++ rebuilt c H ρ o.x (o.g o.j').pk o.a')
def closing (i : Fin n) : Closing S F C A := Anchored.closing (o.g i.castSucc) (o.g i.succ)
/-- The entries of a rotation give and take at most `m` links. -/
def Small (m : ℕ) : Prop := ∀ i, 2 * (o.g i).entries.length ≤ m
end Fork
/-- **Theorem 3 with marks,** given the extracted keys. The owner also learns of every mark: each marked anchor at the name's label,
up to the generation of the second lookup, is in the second history. -/
def Grows : Prop := ∀ (X Key S F Sh Ch C Sd A P : Type) [Field F] [AddCommGroup Sh] (c : Cipher Key F Sh) (t : Test Ch F Sh)
    (H : Hash X S F C Sd) (ρ : Rule F C A) (n : ℕ) (o : Fork X Key S F Sh Ch C A P n) (w : Proved c t S) (γ : Fin n → Ch × Sd),
  Setting F Sh → o.Passes c H ρ w.shown γ → (∀ i, ¬ Cancels c t H ρ (o.closing i) (γ i).1) →
  (∀ b ∈ o.suspects c H ρ w.keys, ¬ b.Holds c H) →
  o.Agrees c H ρ ∧ ∀ i ≤ o.j', ∀ b ∈ (o.g i).entries, ρ.Marked b.2 → ∀ k ∈ w.keys, c.opens (H.pub (o.g i).pk) k →
    b.1 = c.E k ((H.mask (o.g i).pk).1 * H.name o.x + (H.mask (o.g i).pk).2) → ((o.g i).pk, b) ∈ history c H ρ o.x (o.g o.j').pk o.a'

/-- A fork for clients that see only roots and paths. -/
structure Rooted (X Key S F Sh Ch C A P N : Type) [Field F] (n : ℕ) extends Fork X Key S F Sh Ch C A P n where
  (root : ℕ → N) (pk pk' : Pk S F) (paths paths' : List (Merkle.Path F F N))
namespace Rooted
variable (T : Merkle.Tree (Pk S F) F F N) (o : Rooted X Key S F Sh Ch C A P N n)
def Passes (shown : List (Says S F Sh Ch)) (γ : Fin n → Ch × Sd) : Prop :=
  Changed.Passes H ρ shown o.g γ o.top ∧ (∀ i e, During o.g i e → e ≤ o.top → o.root e = T.root (o.g i).pk ((o.g i).leaves H e)) ∧
  o.e ≤ o.e' ∧ o.e' ≤ o.top ∧ During o.g o.j o.e ∧ During o.g o.j' o.e' ∧
  Reads c H ρ o.part shown o.pk (T.Shows (o.root o.e) o.pk o.paths) o.x o.a ∧
  Reads c H ρ false shown o.pk' (T.Shows (o.root o.e') o.pk' o.paths') o.x o.a'
def Agrees : Prop := o.Keeps ρ (history c H ρ o.x o.pk o.a) (history c H ρ o.x o.pk' o.a')
def suspects (ks : List Key) : List (Break Key S F C ⊕ Merkle.Break (Pk S F) F F N) := (o.toFork.suspects c H ρ ks).map .inl ++
  (T.against (o.g o.j).pk ((o.g o.j).leaves H o.e) o.pk o.paths ++
    T.against (o.g o.j').pk ((o.g o.j').leaves H o.e') o.pk' o.paths').map .inr
end Rooted

/-! ## The game -/
variable {K Z G : Type} {V : Z → Type} {R : G → Type} (know : A → P × P)
/-- The oracles beside those of the proofs: any, and the hash that gives the challenge. It reads the choice of updates left out. -/
abbrev Others (R : G → Type) (S F Ch C A Sd : Type) : G ⊕ Closing S F C A → Type := Two R fun _ => Ch × Sd
def challenged (f : O → Fork X Key S F Sh Ch C A P n) (B : World (Others R S F Ch C A Sd) V O) :
    World (Others R S F Ch C A Sd) V (O × (Fin n → Ch × Sd)) := do
  let o ← B
  (o, ·) <$> each n fun i => call (Sum.inl (Sum.inr ((f o).closing i)))
/-- The two proofs of knowledge in what the challenge hashes, which are among the proofs that are verified. -/
def pok (x : Closing S F C A) : List (Says S F Sh Ch × P) :=
  [(.direct (H.pub x.1) [], (know x.2.2.2.2).1), (.direct (H.pub x.2.1) [], (know x.2.2.2.2).2)]
def Fork.Knows (o : Fork X Key S F Sh Ch C A P n) : Prop := ∀ i, pok H know (o.closing i) ⊆ o.proofs
/-- With `q'` queries for challenges and at most `links` links a rotation, the server wins with at most the error of extraction, `ε`
for each challenge, and the chance of a finder of breaks, whose calls are counted. -/
def Bound [Fintype Ch] [Nonempty Ch] [Fintype Sd] [Nonempty Sd] (links : ℕ) (ε : ℝ) (f : O → Fork X Key S F Sh Ch C A P n)
    (win : O → List (Says S F Sh Ch) → (Fin n → Ch × Sd) → Prop) (suspects : O → List Key → List Br) (holds : Br → Prop) : Prop :=
  ∀ (K Z G : Type) (V : Z → Type) (R : G → Type) (Γ : System (rel (S := S) c t) V P K) (E : Env G R) (ν : (z : Z) → PMF (V z))
    (q' : ℕ) (B : World (Others R S F Ch C A Sd) V O), Law.Calls (· matches .inl (.inr _)) B q' →
  let W := rom (beside E (.random fun _ => unif _)) ν
  let X : Trier _ V _ _ P K _ := earlyExtractor (pok H know) (challenged f B) fun r => (f r.1).proofs
  let finder := earlyFinder Γ (pok H know) (challenged f B) (fun r => (f r.1).proofs) (fun r w => suspects r.1 (keys w)) holds
  ((∀ z, Γ.set Γ.start z = none) → (∀ s π, NoDraw (Γ.verify s π)) →
    wins Γ W (challenged f B) (fun r => (f r.1).proofs) (fun r => (f r.1).Small links ∧ (f r.1).Knows H know ∧
      win r.1 ((f r.1).proofs.map (·.1)) r.2) ≤ Γ.simExt W X + (q' + n) * ε + W.Pr ((·.isSome) <$> finder)) ∧
  FinderCosts Γ B (fun o => (f o).proofs.length) (2 * (q' + n)) X finder n
/-- The bound for clients that read the trees, and for clients that see only roots and paths. -/
def Bounds [Fintype Ch] [Nonempty Ch] [Fintype Sd] [Nonempty Sd] (links : ℕ) (ε : ℝ) : Prop := ∀ (P : Type) (know : A → P × P) (n : ℕ),
  Bound (n := n) c t H know links ε id (fun o shown γ => o.Passes c H ρ shown γ ∧ ¬ o.Agrees c H ρ) (·.suspects c H ρ) (·.Holds c H) ∧
  ∀ (N : Type) (T : Merkle.Tree (Pk S F) F F N), T.Apart → Bound (n := n) c t H know links ε Rooted.toFork
    (fun o shown γ => o.Passes c H ρ T shown γ ∧ ¬ o.Agrees c H ρ) (·.suspects c H ρ T) (Sum.elim (·.Holds c H) T.Holds)
/-- **Theorem 3 with marks,** for any sound test. -/
def Theorem3 : Prop := ∀ (X Key S F Sh Ch C Sd A : Type) [Field F] [AddCommGroup Sh] [Fintype Ch] [Nonempty Ch] [Fintype Sd] [Nonempty Sd]
    (c : Cipher Key F Sh) (t : Test Ch F Sh) (H : Hash X S F C Sd) (ρ : Rule F C A) (links : ℕ) (ε : ℝ),
  Setting F Sh → 0 ≤ ε → t.Sound links ε → Bounds c t H ρ links ε

/-! ## The tests -/
/-- For any function `G` of the challenge, the assumption on sums makes the test by sums sound. -/
def SumsServe : Prop := ∀ (F Sh Ch : Type) [AddCommGroup Sh] [Fintype Ch] [Nonempty Ch] (G : Ch → Link F → Sh) (n : ℕ) (ε : ℝ),
  (∀ s : Sh, s + s = 0) → 0 ≤ ε → (∀ T : Finset (Link F), T.Nonempty → T.card ≤ n → mass (unif Ch) {γ | ∑ l ∈ T, G γ l = 0} ≤ ε) →
  (Test.ofSum G).Sound n ε
/-- The challenge is an affine map over F_2 from links to a field `W`. For images `a` and `b` a row checks `s·ab = a + b`, and for one
image `s·a = 1`. If both images are zero, every share passes. -/
def inverse (F W : Type) [AddCommGroup F] [Module (ZMod 2) F] [Field W] [Algebra (ZMod 2) W] :
    Test ((Link F →ₗ[ZMod 2] W) × W) F W
  | γ, [l], s => s * (γ.1 l + γ.2) = 1
  | γ, [l, l'], s => s * ((γ.1 l + γ.2) * (γ.1 l' + γ.2)) = (γ.1 l + γ.2) + (γ.1 l' + γ.2)
  | _, _, _ => False
/-- **No assumption on sums.** A row with no zero image accepts exactly the sum of the inverses. Zero images add `n/2` to the count
of `InverseSums`, and the figure stands inside Theorem 3. -/
def Inverse : Prop := ∀ (F W : Type) [Field F] [Module (ZMod 2) F] [Field W] [Algebra (ZMod 2) W] [Fintype W]
    [Fintype (Link F →ₗ[ZMod 2] W)],
  (∀ γ l s, l.length = 1 ∨ l.length = 2 → (∀ z ∈ l, γ.1 z + γ.2 ≠ 0) →
    (inverse F W γ l s ↔ Test.ofSum (fun γ z => (γ.1 z + γ.2)⁻¹) γ l s)) ∧
  (∀ n, 0 < n → (inverse F W).Sound n ((3 * n - 2 + n / 2) / Fintype.card W)) ∧
  (Fintype.card W = 2 ^ 176 → CharP F 2 → ∀ (X Key S C Sd A : Type) [Fintype Sd] [Nonempty Sd] (c : Cipher Key F W)
    (H : Hash X S F C Sd) (ρ : Rule F C A), Bounds c (inverse F W) H ρ (2 ^ 40) (1 / 2 ^ 134))
end Vrf.Transparency.Anchored.Changed
