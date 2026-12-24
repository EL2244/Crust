import Vrf.Vole.Count.Statement.Tree
import Vrf.Qrom.Statement.Plant
/-! # The points that a first message fixes, and ambiguous commitments

Lemmas 1 and 2 of designs/d-symmetric/proofs.md, section 6, for the proof system, and the chance of opening a leaf
that has a second seed, for classical and quantum queries (section 2, "Ambiguous commitments", rows b and e). g is a table of all hashes. -/
noncomputable section
namespace Vrf.Vole.Count
open Classical Common Gadget Shape Qrom
open scoped ENNReal
variable {Ω Z α ι : Type} {V : Z → Type}

section Any
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} (O : Ops R Z V) (g : Table V) (σ : O.Salt)
/-- The commitment of a seed at a leaf. -/
def com (i) (j : Idx (S.n i)) (s : S.Seed) : S.Com := (val g (O.leaf σ i j s)).1
/-- The pairs of a challenge and tags that openings give for the first message F. -/
def pointSet (F : S.First) : Set (S.Chal × S.Tags) :=
  {x | ∃ π : Proof O, π.later.c = x.1 ∧ val g (O.recover σ π) = some (F, x.2)}
/-- The tags from F and seeds for the leaves. The seeds of the hidden leaves are not read. -/
def tagsOf (F : S.First) (c : S.Chal) (s : S.Leaves S.Seed) : S.Tags :=
  let r := corrected (rows s (fun i j => val g (O.leaf σ i j (s i j))) c) F.2.1 c
  tags r fun e => val g (O.hash σ F.1 e (label r e)) + form e c • F.2.2 e
/-- A seed for each commitment that has one. -/
def chosen (F : S.First) : S.Leaves S.Seed := fun i j => if h : ∃ s, com O g σ i j s = F.1 i j then h.choose else default
/-- The proof opens a leaf whose commitment a second seed gives. -/
def OpensAmbiguous (π : Proof O) : Prop := ∃ s, val g (O.T.regrow σ π.later.c π.opening) = some s ∧
  ∃ i j, j ≠ part π.later.c i ∧ ∃ s', s' ≠ s i j ∧ com O g σ i j s' = com O g σ i j (s i j)
end Any
/-- On any trees, the first message fixes one point for each challenge, unless an opened leaf is ambiguous. -/
def OnePoint : Prop := ∀ (Z : Type) (V : Z → Type) (S : Shape) (R : Rel S.K S.Wit S.Pad) (O : Ops R Z V) g σ π F q,
  val g (O.recover σ π) = some (F, q) → OpensAmbiguous O g σ π ∨ q = tagsOf O g σ F π.later.c (chosen O g σ F)
/-- On correlated trees, with hashes of any kind: if no tree is heavy and no twig of F is ambiguous, F fixes at most the
product of the bounds of Lemma 2. -/
def Points : Prop := ∀ (Z : Type) (V : Z → Type) (G : Gadget) (Head Tail Pad Com : Type) [Fintype Head] [Fintype Tail]
  [Fintype Pad] [Fintype Com] [Inhabited Com] dm ln R (O : Ops (S := G.lean Head Tail Pad Com dm ln) R Z V) T,
  O.T = leanTrees G T → ∀ g σ F (x : Fin G.τ → ℝ), let N i : Nodes Head := fun n p s => val g (T σ i n p s)
  (∀ i, ¬ Heavy (N i) (x i) (com O g σ i)) → (∀ i, ¬ Ambiguous (N i) (com O g σ i) (F.1 i)) →
  ((pointSet O g σ F).ncard : ℝ) ≤ ∏ i, (2 ^ (G.n i + 1) + 2 * x i)

/-! ## Plantings -/
/-- Writes the listed answers. -/
def putAll (put : Ω → (z : Z) → V z → Ω) (w : Ω) (l : List (Σ z, V z)) : Ω := l.foldl (fun w e => put w e.1 e.2) w
/-- Triple i writes the answers l i, where ok holds, with κ times their chance as its weight. -/
def writes (tab : Ω → Table V) (put : Ω → (z : Z) → V z → Ω) (ν : (z : Z) → PMF (V z)) (κ : ℝ≥0∞) (l : ι → List (Σ z, V z))
    (ok : Table V → ι → Prop) (out : Table V → ι → α → Prop) : Planting Ω α :=
  ⟨ι, fun w i => κ * ((l i).map fun e => ν e.1 e.2).prod * ind (ok (tab w) i), fun w i => putAll put w (l i),
    fun w => out (tab w)⟩
/-- The planting covers the game, loads the points that m marks alone, by at most ε, and has heaps of at most ε'. -/
def Serves (P : Planting Ω α) (τ : PMF Ω) (tab : Ω → Table V) (win : Ω → α → Prop) (m : Z → Bool) (ε ε' : ℝ) : Prop :=
  P.Covers τ win ∧ (∀ w z, ¬ m z → P.load tab w z = 0) ∧ (∀ w z, P.load tab w z ≤ .ofReal ε) ∧ ∀ w y, P.heap w y ≤ .ofReal ε'

section Hashed
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)}
abbrev Tab (R : Rel S.K S.Wit S.Pad) (X : Space (S := S)) := Table (Pt.Ans (R := R) (X := X))
def isLeaf : Pt R X → Bool := (· matches .leaf ..)
def isNode : Pt R X → Bool := (· matches .node ..)
def leafCom (g : Tab R X) (σ : X.Salt) (i) (j : Idx (S.n i)) (s : S.Seed) : S.Com := (g (.leaf σ i j s)).1
/-- A position with a seed. -/
abbrev Spot (X : Space (S := S)) := X.Salt × (Σ i, Idx (S.n i)) × S.Seed
/-- The seeds s at the leaves that c does not hide. -/
def openedBy (σ : X.Salt) (c : S.Chal) (s : S.Leaves S.Seed) : Finset (Spot X) :=
  (Finset.univ.filter fun x : Σ i, Idx (S.n i) => x.2 ≠ part c x.1).image fun x => (σ, x, s x.1 x.2)
variable (tab : Ω → Tab R X) (put : Ω → (z : Pt R X) → z.Ans → Ω)
/-- Some opened seed shares its commitment with a second seed. -/
def Shared (g : Tab R X) (opened : Finset (Spot X)) : Prop :=
  ∃ x ∈ opened, ∃ s', s' ≠ x.2.2 ∧ leafCom g x.1 x.2.1.1 x.2.1.2 s' = leafCom g x.1 x.2.1.1 x.2.1.2 x.2.2
/-- For seeds k ≠ k' at a position, a new answer at k with the commitment of k'. -/
def leafPlanting (opened : α → Finset (Spot X)) : Planting Ω α :=
  writes (ι := Σ x : Spot X, S.Seed × S.Tape x.2.1.1) tab put Pt.law 2⁻¹ (fun c => [⟨.leaf c.1.1 _ c.1.2.1.2 c.1.2.2, c.2.2⟩])
    (fun g c => c.2.1 ≠ c.1.2.2 ∧ c.2.2.1 = leafCom g c.1.1 _ c.1.2.1.2 c.2.1)
    fun _ c y => c.1 ∈ opened y ∨ (c.1.1, c.1.2.1, c.2.1) ∈ opened y
/-- New answers at all leaves under one salt, which make it bad. -/
def saltPlanting (bad : Tab R X → X.Salt → S.Leaves (S.Seed → S.Com) → Prop) (salt : α → X.Salt) : Planting Ω α :=
  writes (ι := X.Salt × ((x : (Σ i, Idx (S.n i)) × S.Seed) → S.Tape x.1.1)) tab put Pt.law 1
    (fun c => (Finset.univ.toList (α := (Σ i, Idx (S.n i)) × S.Seed)).map fun x => ⟨.leaf c.1 _ x.1.2 x.2, c.2 x⟩)
    (fun g c => bad g c.1 fun i j s => (c.2 (⟨i, j⟩, s)).1) fun _ c y => salt y = c.1
end Hashed
/-- In a hashed form, the exception of OnePoint is the event Shared at the opened seeds. -/
def Bridge : Prop := ∀ (S : Shape) (R : Rel S.K S.Wit S.Pad) (X : Space (S := S)) T e C sa co (g : Tab R X) σ π s,
  val g (T.regrow σ π.later.c π.opening) = some s → (openedBy σ π.later.c s).card ≤ ∑ i, 2 ^ (S.n i + 1) ∧
    (OpensAmbiguous (hashed T e C sa co) g σ π ↔ Shared g (openedBy σ π.later.c s))
/-- **Shared leaves**, on any trees: ε = |seeds| / (2 |commitments|), which is 2^-129 for 128-bit seeds and 256 bits. The
output names at most n opened seeds. -/
def Leaves5b : Prop := ∀ (Ω α : Type) (S : Shape) (R : Rel S.K S.Wit S.Pad) (X : Space (S := S)) (τ : PMF Ω) (tab : Ω → Tab R X)
  put o (opened : α → Finset (Spot X)) (n : ℕ), Fresh τ tab put Pt.law o → (∀ z, isLeaf z → o z) → (∀ y, (opened y).card ≤ n) →
  let ε : ℝ := Fintype.card S.Seed / (2 * Fintype.card S.Com)
  Serves (leafPlanting tab put opened) τ tab (fun w y => Shared (tab w) (opened y)) isLeaf ε (2 * n * ε) ∧
  (∀ p j q d h, Counted Qrom.all o j q d h p →
    wins τ tab p (fun w y => Shared (tab w) (opened y)) ≤ Core.work (j * q) d (h + (2 * n : ℕ)) * ε) ∧
  (Fintype.card S.Seed = 2 ^ 128 → Fintype.card S.Com = 2 ^ 256 → ε = 1 / (2 * 2 ^ 128))

section LeanForm
variable {G : Gadget} {Head Tail Pad Com : Type} [Fintype Head] [Fintype Tail] [Fintype Pad] [Fintype Com] [Inhabited Com]
  {dm ln : ℕ} {z : Sizes} {R : Rel G.K (Head ⊕ Tail) Pad}
/-- The hashes of the inner nodes, as leanOps calls them. -/
def nodes (g : Tab R (leanSpace G Head Tail Pad Com dm ln z)) (σ : z.Salt) (i : Fin G.τ) : Nodes Head :=
  fun n p s => if h : n < G.n i then g (.node σ ⟨i, ⟨n, h⟩, p⟩ s) else 0
/-- A twig of the commitments c is ambiguous. -/
def Twinned (g : Tab R (leanSpace G Head Tail Pad Com dm ln z)) (y : z.Salt × G.Leaves Com) : Prop := ∃ i, Ambiguous (nodes g y.1 i) (leafCom g y.1 i) (y.2 i)
/-- A tree is heavy, or a position is not even. -/
def BadSalt (x : Fin G.τ → ℝ) (k : ℕ) (t : ℝ) (g : Tab R (leanSpace G Head Tail Pad Com dm ln z)) (σ : z.Salt) (h : G.Leaves (Bits Head → Com)) : Prop :=
  ∃ i, Heavy (nodes g σ i) (x i) (h i) ∨ ∃ j, ¬ Even k t (h i j)
/-- A twig of tree i. -/
abbrev Twig (G : Gadget) := Σ i : Fin G.τ, Σ t : {t // t + 1 = G.n i}, Idx t
variable (tab : Ω → Tab R (leanSpace G Head Tail Pad Com dm ln z))
  (put : Ω → (u : Pt R (leanSpace G Head Tail Pad Com dm ln z)) → u.Ans → Ω)
/-- For seeds s ≠ s' at a twig whose leaves are even positions, new answers a and a' at both seeds that give equal commitments. -/
def twigPlanting (k : ℕ) (t : ℝ) (see : α → z.Salt × G.Leaves Com) : Planting Ω α :=
  let at' (σ : z.Salt) (v : Twig G) (s : Bits Head) : Pt R (leanSpace G Head Tail Pad Com dm ln z) := .node σ ⟨v.1, ⟨v.2.1, by have := v.2.1.2; omega⟩, v.2.2⟩ s
  let h (g : Tab R (leanSpace G Head Tail Pad Com dm ln z)) (σ : z.Salt) (v : Twig G) (b : F2) := leafCom g σ v.1 (child v.2.1.2 v.2.2 b)
  writes (ι := z.Salt × Twig G × (Bits Head × Bits Head) × Bits Head × Bits Head) tab put Pt.law 2⁻¹
    (fun (σ, v, (s, a), s', a') => [⟨at' σ v s, a⟩, ⟨at' σ v s', a'⟩])
    (fun g (σ, v, (s, a), s', a') => s ≠ s' ∧ ∀ b, Even k t (h g σ v b) ∧ h g σ v b (a + b • s) = h g σ v b (a' + b • s'))
    fun g (σ, v, (s, a), _) y => (see y).1 = σ ∧ ∀ b, (see y).2 v.1 (child v.2.1.2 v.2.2 b) = h g σ v b (a + b • s)
/-- The output has a bad salt or an ambiguous twig. -/
def Spoilt (x : Fin G.τ → ℝ) (k : ℕ) (t : ℝ) (g : Tab R (leanSpace G Head Tail Pad Com dm ln z)) (y : z.Salt × G.Leaves Com) : Prop :=
  BadSalt x k t g y.1 (leafCom g y.1) ∨ Twinned g y
def leanPlanting (x : Fin G.τ → ℝ) (k : ℕ) (t : ℝ) (see : α → z.Salt × G.Leaves Com) : Planting Ω α :=
  (saltPlanting tab put (BadSalt x k t) fun y => (see y).1).join (twigPlanting tab put k t see)
end LeanForm
/-- The share of bad salts, for N seeds. -/
def saltShare (G : Gadget) (N ρ : ℝ) (μ x : Fin G.τ → ℝ) (k t : ℝ) : ℝ :=
  ∑ i, 2 ^ (G.n i + 1) * (2 * N * chernoff (μ i) (x i) + uneven N ρ k t)
/-- Bad salts and ambiguous twigs, with free parameters. The two plantings load different oracles. -/
def Twigs : Prop := ∀ (Ω α : Type) (G : Gadget) (Head Tail Pad Com : Type) [Fintype Head] [Fintype Tail] [Fintype Pad]
  [Fintype Com] [Inhabited Com] dm ln z R (τ : PMF Ω) (tab : Ω → Tab R (leanSpace G Head Tail Pad Com dm ln z)) put o
  (see : α → z.Salt × G.Leaves Com) (μ x : Fin G.τ → ℝ) (k : ℕ) (ρ t : ℝ), Fresh τ tab put Pt.law o →
  (∀ u, isLeaf u ∨ isNode u → o u) → let N : ℝ := 2 ^ Fintype.card Head
  N / Fintype.card Com ≤ ρ → ρ < k → Real.exp (3 * ρ) ≤ 1 + t → (∀ i, 2 ^ G.n i * N / Fintype.card Com ≤ μ i ∧ μ i < x i) →
  Serves (leanPlanting tab put x k t see) τ tab (fun w y => Spoilt x k t (tab w) (see y)) (fun u => isLeaf u || isNode u)
    (max (saltShare G N ρ μ x k t) (t / N)) (saltShare G N ρ μ x k t + (∑ i, 2 ^ G.n i) * k ^ 4 / (2 * N ^ 2))
/-- **Lemma 1**, with the bad salts of Lemma 2: 128-bit seeds, commitments of 136 bits or more, at most 32 trees of at most
2^64 leaves. Loads and heaps are at most 2^-134, so an attacker of work W names a bad salt or an ambiguous twig with
chance at most W/2^134. A classical one with h calls has (h + 1)/2^134. -/
def Lemma1 : Prop := ∀ (Ω α : Type) (G : Gadget) (Head Tail Pad Com : Type) [Fintype Head] [Fintype Tail] [Fintype Pad]
  [Fintype Com] [Inhabited Com] dm ln z R (τ : PMF Ω) (tab : Ω → Tab R (leanSpace G Head Tail Pad Com dm ln z)) put o
  (see : α → z.Salt × G.Leaves Com) (x : Fin G.τ → ℝ), Fresh τ tab put Pt.law o → (∀ u, isLeaf u ∨ isNode u → o u) →
  Fintype.card Head = 128 → 2 ^ 136 ≤ Fintype.card Com → G.τ ≤ 32 →
  (∀ i, G.n i < 64 ∧ Cap (2 ^ (G.n i + 1)) (Fintype.card Com) (x i)) → let win w y := Spoilt x 64 (2 ^ (-6 : ℤ)) (tab w) (see y)
  Serves (leanPlanting tab put x 64 (2 ^ (-6 : ℤ)) see) τ tab win (fun u => isLeaf u || isNode u) (2 ^ (-134 : ℤ)) (2 ^ (-134 : ℤ)) ∧
  (∀ p j q d h, Counted Qrom.all o j q d h p → wins τ tab p win ≤ Core.work (j * q) d (h + (1 : ℕ)) * 2 ^ (-134 : ℤ)) ∧
  ∀ p h, Law.Calls o p h → wins τ tab p win ≤ (h + 1) / 2 ^ 134
/-- The same on random oracles with any domain. check is any test that passes only on spoilt outputs, and its calls are
free. A classical program may also call a side world E. -/
def InRom : Prop := ∀ (α : Type) (G : Gadget) (Head Tail Pad Com : Type) [Fintype Head] [Fintype Tail] [Fintype Pad]
  [Fintype Com] [Inhabited Com] dm ln z R (see : α → z.Salt × G.Leaves Com) (x : Fin G.τ → ℝ)
  (check : α → Run (leanSpace G Head Tail Pad Com dm ln z) R Prop), Fintype.card Head = 128 → 2 ^ 136 ≤ Fintype.card Com →
  G.τ ≤ 32 → (∀ i, G.n i < 64 ∧ Cap (2 ^ (G.n i + 1)) (Fintype.card Com) (x i)) →
  (∀ g y, True ∈ (fixed g (check y)).support → Spoilt x 64 (2 ^ (-6 : ℤ)) g (see y)) → let o u := isLeaf u || isNode u
  (∀ p j q d h, Counted Qrom.all o j q d h p →
    (Env.random Pt.law).Pr (p >>= check) ≤ Core.work (j * q) d (h + (1 : ℕ)) * 2 ^ (-134 : ℤ)) ∧
  ∀ (I : Type) (RI : I → Type) (E : Env I RI) (p : Nizk.World RI _ α) h, Law.Calls (Sum.elim (fun _ => false) o) p h →
    (Nizk.rom E Pt.law).Pr (p >>= fun y => Nizk.own (check y)) ≤ (h + 1) / 2 ^ 134
/-- The output names up to m salts with commitments. The second clause is **Lemma 1** alone, with no x. -/
def InRomMany : Prop := ∀ (α : Type) (G : Gadget) (Head Tail Pad Com : Type) [Fintype Head] [Fintype Tail] [Fintype Pad]
  [Fintype Com] [Inhabited Com] dm ln z R (see : α → List (z.Salt × G.Leaves Com)) (m : ℕ)
  (check : α → Run (leanSpace G Head Tail Pad Com dm ln z) R Prop), Fintype.card Head = 128 → 2 ^ 136 ≤ Fintype.card Com →
  G.τ ≤ 32 → (∀ i, G.n i < 64) → (∀ y, (see y).length ≤ m) →
  (∃ x, (∀ i, Cap (2 ^ (G.n i + 1)) (Fintype.card Com) (x i)) ∧
      ∀ g y, True ∈ (fixed g (check y)).support → ∃ v ∈ see y, Spoilt x 64 (2 ^ (-6 : ℤ)) g v) ∨
    (∀ g y, True ∈ (fixed g (check y)).support → ∃ v ∈ see y, Twinned g v) → let o u := isLeaf u || isNode u
  (∀ p j q d h, Counted Qrom.all o j q d h p →
    (Env.random Pt.law).Pr (p >>= check) ≤ Core.work (j * q) d (h + m) * 2 ^ (-134 : ℤ)) ∧
  ∀ (I : Type) (RI : I → Type) (E : Env I RI) (p : Nizk.World RI _ α) h, Law.Calls (Sum.elim (fun _ => false) o) p h →
    (Nizk.rom E Pt.law).Pr (p >>= fun y => Nizk.own (check y)) ≤ (h + m) / 2 ^ 134
/-- Leaves5b on random oracles with any domain. The program names the seeds, and its calls at inner nodes are free. -/
def LeavesInRom : Prop := ∀ (α : Type) (S : Shape) (R : Rel S.K S.Wit S.Pad) (X : Space (S := S)) (opened : α → Finset (Spot X))
  (n : ℕ) (check : α → Run X R Prop), (∀ y, (opened y).card ≤ n) →
  (∀ g y, True ∈ (fixed g (check y)).support → Shared g (opened y)) →
  let ε : ℝ := Fintype.card S.Seed / (2 * Fintype.card S.Com)
  (∀ p j q d h, Counted Qrom.all isLeaf j q d h p →
    (Env.random Pt.law).Pr (p >>= check) ≤ Core.work (j * q) d (h + (2 * n : ℕ)) * ε) ∧
  ∀ (I : Type) (RI : I → Type) (E : Env I RI) (p : Nizk.World RI _ α) h, Law.Calls (Sum.elim (fun _ => false) isLeaf) p h →
    (Nizk.rom E Pt.law).Pr (p >>= fun y => Nizk.own (check y)) ≤ (h + 2 * n) * ε
/-- What soundness uses: under leanOps, a first message with an unspoilt salt and commitments fixes few points. -/
def FewPoints : Prop := ∀ (G : Gadget) (Head Tail Pad Com : Type) [Fintype Head] [Fintype Tail] [Fintype Pad] [Fintype Com]
  [Inhabited Com] dm ln z R C sa co (g : Tab R (leanSpace G Head Tail Pad Com dm ln z)) (σ : z.Salt) F x k t,
  ¬ Spoilt x k t g (σ, F.1) → ((pointSet (leanOps G z C sa co) g σ F).ncard : ℝ) ≤ ∏ i, (2 ^ (G.n i + 1) + 2 * x i)
/-- At a listed set the premises of Lemma1 hold for x = least, and the points are at most 2^B. -/
def AtSets : Prop := ∀ y ∈ sets, ∀ (G : Gadget) (Head Tail Pad Com : Type) [Fintype Head] [Fintype Tail] [Fintype Pad]
  [Fintype Com] [Inhabited Com], G.τ = y.1 → Fintype.card Com = 2 ^ (8 * y.2.2) →
  (∀ i, G.n i + 1 = y.2.1 / y.1 + if i.val < y.2.1 % y.1 then 1 else 0) → let x i : ℝ := least (G.n i + 1) y.2.2
  2 ^ 136 ≤ Fintype.card Com ∧ G.τ ≤ 32 ∧ (∀ i, G.n i < 64 ∧ Cap (2 ^ (G.n i + 1)) (Fintype.card Com) (x i)) ∧
  ∀ dm ln z R C sa co (g : Tab R (leanSpace G Head Tail Pad Com dm ln z)) (σ : z.Salt) F k t, ¬ Spoilt x k t g (σ, F.1) →
    (pointSet (leanOps G z C sa co) g σ F).ncard ≤ points y.1 y.2.1 y.2.2
end Vrf.Vole.Count
