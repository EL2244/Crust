import Vrf.Transparency.Statement.Agreement
/-! # The directory can be extracted from its root (section 2)

The hash of names and the hash of the tree are random oracles, and the extractor reads the queries made to them before the root
was published. It rebuilds the leaves from the root, takes the key from the proof of knowledge, and inverts each label. -/
noncomputable section
namespace Vrf.Transparency.Extract
open Classical Common Vrf.Nizk Vrf.Core Merkle
variable {G₀ G X U Y Key Pub Pk D N Z P K σ α : Type} {R₀ : G₀ → Type} {R : G → Type} {V : Z → Type}

/-- Any oracles `R`, the hash of names and the hash of the tree. -/
abbrev Hashes (R : G → Type) (X U Pk Y D N : Type) : G ⊕ X ⊕ Point Pk Y D N → Type := Two R (Two (fun _ => U) fun _ => N)
/-- The queries to the two hashes, with their answers. -/
structure Seen (X U Pk Y D N : Type) where (names : List (X × U)) (points : List (Point Pk Y D N × N))
def watch : (c : (G ⊕ X ⊕ Point Pk Y D N) ⊕ Z) → Seen X U Pk Y D N →
    World (Hashes R X U Pk Y D N) V (Two (Hashes R X U Pk Y D N) V c × Seen X U Pk Y D N)
  | .inl (.inr (.inl x)), s => (fun u => (u, { s with names := (x, u) :: s.names })) <$> call (Sum.inl (Sum.inr (Sum.inl x)))
  | .inl (.inr (.inr a)), s => (fun v => (v, { s with points := (a, v) :: s.points })) <$> call (Sum.inl (Sum.inr (Sum.inr a)))
  | c, s => (·, s) <$> call c

/-! ## The extractor -/
section Extractor
variable (l : List (Point Pk Y D N × N))
/-- A listed point with the hash `v`. -/
def pre (v : N) : Option (Point Pk Y D N) := (l.find? (·.2 = v)).map (·.1)
def leafAt (y : Y) (v : N) : Option D := match pre l v with
  | some (.leaf y' w) => if y' = y then match pre l w with | some (.wrap d) => some d | _ => none else none
  | _ => none
/-- The leaf at the label `y` below the value `v`, along the bits of `y`. -/
def below (y : Y) : List (Y → Bool) → N → Option D
  | [], v => leafAt l y v
  | b :: bs, v => match pre l v with | some (.node s s') => below y bs (if b y then s' else s) | _ => leafAt l y v
/-- The leaves under a root: each label that was hashed as a leaf is looked up. -/
def leaves (bits : List (Y → Bool)) (root : N) : List (Y × D) := match pre l root with
  | some (.root _ h) => l.filterMap fun | (.leaf y _, _) => (below l y bits h).map (y, ·) | _ => none
  | _ => []
end Extractor
/-- Each label is inverted, and the result `u` is looked up among the inputs `known u` that need no query and among the queries. -/
def directory (inv : Y → U) (known : U → List X) (bits : List (Y → Bool)) (s : Seen X U Pk Y D N) (root : N) : List (X × D) :=
  (leaves s.points bits root).flatMap fun a => (known (inv a.1) ++ (s.names.filter (·.2 = inv a.1)).map (·.1)).map (·, a.2)

/-! ## The client -/
section Client
variable (zero : N) (π : Path Y D N)
/-- `Tree.climb` and `Tree.Accepts`, with calls for the hash. -/
def climb : List ((Y → Bool) × N) → Prog (Point Pk Y D N) (fun _ => N) N
  | [] => match π.leaf, π.other with
    | some d, _ => call (Point.wrap d) >>= fun w => call (Point.leaf π.y w)
    | none, some o => call (Point.leaf o.1 o.2)
    | none, none => pure zero
  | (b, s) :: l => climb l >>= fun r => call (if b π.y then Point.node s r else Point.node r s)
def accepts (bits : List (Y → Bool)) (root : N) (pk : Pk) : Prog (Point Pk Y D N) (fun _ => N) Prop := do
  let v ← climb zero π (bits.zip π.sibs) >>= fun h => call (Point.root pk h)
  pure (π.sibs.length ≤ bits.length ∧ (π.leaf = none → ∀ o ∈ π.other, o.1 ≠ π.y) ∧ v = root)
end Client
/-- On a fixed hash this is the client of `Merkle`. -/
def SameClient : Prop := ∀ (Pk Y D N : Type) (T : Tree Pk Y D N) (root : N) (pk : Pk) (π : Path Y D N),
  fixed (fun a => T.hash a) (accepts T.zero π T.bits root pk) = .pure (T.Accepts root pk π)

/-! ## The game -/
/-- What the server publishes: a root, with the public key and its proof of knowledge. And a lookup: the name, the path, and a
direct proof with its rows. -/
structure Published (Pk N P : Type) where (pk : Pk) (root : N) (pok : P)
structure Lookup (X U Y D N P : Type) where (x : X) (path : Path Y D N) (rows : List (U × Y)) (proof : P)
/-- The labelling with the inverse of its labels, the hashes of a public key, the inputs that are found with no query, and the
shape of the tree. -/
structure Setup (R₀ : G₀ → Type) (X U Y Key Pub Pk N : Type) where
  (L : Labelling R₀ U Y Key Pub) (inv : Key → Pub → Y → U) (pub : Pk → Pub) (known : U → List X) (zero : N) (bits : List (Y → Bool))
variable (s : Setup R₀ X U Y Key Pub Pk N) (B : World (Hashes R X U Pk Y D N) V (Published Pk N P × σ))
  (B' : σ → List (X × D) → World (Hashes R X U Pk Y D N) V (Lookup X U Y D N P))
/-- The server publishes, the directory is extracted, and the server, which is shown it, answers a lookup. A check returns the
verifier's verdict and the extracted keys. The result says whether an accepted lookup differs from the directory, and gives the
public key with the keys from the two proofs. -/
def game : Trier (Hashes R X U Pk Y D N) V (Says U Y Pub) (Key × Key) P K (Prop × Pk × List Key) := do
  let ((a, t), seen) ← System.plain (B.serve watch ⟨[], []⟩)
  let r ← call (Try.check (.direct (s.pub a.pk) []) a.pok)
  let dir := r.2.elim [] fun w => directory (s.inv w.1 (s.pub a.pk)) s.known s.bits seen a.root
  let b ← System.plain (B' t dir)
  let u : U ← call (Try.other (Sum.inr (Sum.inl b.x)))
  let ok ← (accepts s.zero b.path s.bits a.root a.pk).via fun c => call (Try.other (Sum.inr (Sum.inr c)))
  let r' ← call (Try.check (.direct (s.pub a.pk) b.rows) b.proof)
  pure (r.1 ∧ r'.1 ∧ (u, b.path.y) ∈ b.rows ∧ ok ∧ b.path.leaf ≠ find dir b.x, a.pk, keys (r.2.toList ++ r'.2.toList))
/-- The finder prints two keys that open the public key. -/
def finder (Γ : System s.L.rel V P K) : World (Hashes R X U Pk Y D N) V (Option (Pk × Key × Key)) :=
  (fun r => ((r.1.2.2 ×ˢ r.1.2.2).find? fun k => k.1 ≠ k.2 ∧ s.L.opens (s.pub r.1.2.1) k.1 ∧ s.L.opens (s.pub r.1.2.1) k.2).map
    (r.1.2.1, ·)) <$> Γ.ideal true (game s B B')
/-- With `q` queries to the two hashes before the root and `q'` after it, the server wins with at most the error of extraction from
two proofs, the finder's chance, `δ` for each pair of a later name and a leaf, and the chance of a collision in the tree or of a
late preimage. `μ x` is the law of the hash of `x`. -/
def Bound [Fintype N] [Nonempty N] (μ : X → PMF U) (δ : ℝ) : Prop :=
  ∀ (G D Z P K σ : Type) (R : G → Type) (V : Z → Type) (Γ : System s.L.rel V P K) (E : Env G R) (ν : (z : Z) → PMF (V z))
    (B : World (Hashes R X U Pk Y D N) V (Published Pk N P × σ))
    (B' : σ → List (X × D) → World (Hashes R X U Pk Y D N) V (Lookup X U Y D N P)),
  let W := rom (beside E (.random (R := Two (fun _ => U) fun _ => N) fun | .inl x => μ x | .inr _ => unif N)) ν
  let Q (o : (G ⊕ X ⊕ Point Pk Y D N) ⊕ Z → Bool) (q q' : ℕ) := Law.Calls o B q ∧ ∀ t d, Law.Calls o (B' t d) q'
  (∀ q q', Q (· matches .inl (.inr _)) q q' → W.Pr ((·.1.1) <$> Γ.ideal true (game s B B')) ≤ Γ.simExt W (game s B B') +
    W.Pr ((·.isSome) <$> finder s B B' Γ) + (q' + 1) * q * δ + (q ^ 2 + (q' + s.bits.length + 3) * (2 * q + 1)) / Fintype.card N) ∧
  (∀ q q', Q Sum.isRight q q' → (game (K := K) s B B').Fits (q + q') 0 2 ∧ Law.Calls (· matches .guesses) (game (K := K) s B B') 0 ∧
    ∀ g np nv ns, Γ.Lawful g np nv ns → Law.Calls Sum.isRight (finder s B B' Γ) (q + q' + nv * 2)) ∧
  ∀ o q q', Q (Sum.elim o fun _ => false) q q' →
    Law.Calls (Sum.elim o fun _ => false) (finder s B B' Γ) (q + q' + (s.bits.length + 4))
/-- **Extraction,** for any labelling with an inverse. An input is known from its hash, or its hash has no value likelier than `δ`. -/
def Extracts : Prop := ∀ (G₀ X U Y Key Pub Pk N : Type) (R₀ : G₀ → Type) [Fintype N] [Nonempty N]
    (s : Setup R₀ X U Y Key Pub Pk N) (μ : X → PMF U) (δ : ℝ), (∀ k p y u, s.inv k p y = u ↔ s.L.label k p u = y) →
  (∀ u, ∀ x ∈ s.known u, μ x = .pure u) → (∀ x, (∃ u, x ∈ s.known u) ∨ Spread (μ x) δ) → 0 ≤ δ → Bound s μ δ
/-- **The alternating VRF.** Inputs are found among the hash queries. -/
def Alternating : Prop := ∀ (X Key S F Pk N : Type) [Field F] [Fintype F] [Fintype Key] [Nonempty Key] [Fintype S] [Nonempty S]
    [Fintype N] [Nonempty N] (E : Key → Equiv.Perm F) (pub : Pk → Alternating.Pub S F) (zero : N) (bits : List (F → Bool)),
  Bound (X := X) ⟨Alternating.labelling E, fun k p y => ((if p.odd then E k y else (E k).symm y) - p.β) / p.α, pub, fun _ => [], zero, bits⟩
    (fun _ => unif F) (1 / Fintype.card F)
/-- **The AES form.** Inputs are found by removing the padding, and the term for names is zero. -/
def Block : Prop := ∀ (X Key S B Pk N : Type) [AddCommGroup B] [Fintype B] [Fintype Key] [Nonempty Key] [Fintype S] [Nonempty S]
    [Fintype N] [Nonempty N] (E : Key → Equiv.Perm B) (d : Block.Padding X B) (pub : Pk → Block.Pub S B) (zero : N)
    (bits : List (B → Bool)),
  Bound ⟨Block.labelling E d, fun k p y => (E k).symm y - p.β, pub, fun u => (Function.partialInv d.pad u).toList, zero, bits⟩
    (fun x => .pure (d.pad x)) 0
end Vrf.Transparency.Extract
