import Vrf.Vole.Count.Main
import Vrf.Vole.Count.Proof.Numbers
/-! # Pins: claims, and terms that they name, written out -/
noncomputable section
namespace Vrf.Vole.Count

section
open Classical Common Gadget Shape Qrom
open scoped ENNReal
/-- Lemma 2, even positions and the sets. -/
theorem heads_tree :
  (∀ (H C : Type) [Fintype H] (T : Nodes H) n (com : Idx n → Bits H → C) c (x : ℝ), ¬ Heavy T x com →
  ¬ Ambiguous T com c → ((openings T com c).ncard : ℝ) ≤ 2 ^ (n + 1) + 2 * x) ∧
  (∀ (H C : Type) [Fintype H] [Fintype C] [Nonempty C] (T : Nodes H) n (μ x : ℝ),
  2 ^ n * 2 ^ Fintype.card H / Fintype.card C ≤ μ → μ < x → mean (unif (Idx n → Bits H → C)) (fun com => ind (Heavy T x com)) ≤
    .ofReal (2 * 2 ^ (n + 1) * 2 ^ Fintype.card H * chernoff μ x)) ∧
  (∀ n c x, Cap (2 ^ (n + 1)) (2 ^ c) x → ∀ T : Nodes (Fin 128),
  mean (unif (Idx n → Bits (Fin 128) → Bits (Fin c))) (fun com =>
    ind (∃ c, ¬ Ambiguous T com c ∧ 2 ^ (n + 1) + 2 * x < ((openings T com c).ncard : ℝ))) ≤ .ofReal (2 ^ (-140 : ℤ))) ∧
  (∀ (S C : Type) [Fintype S] [Fintype C] [Nonempty S] [Nonempty C] (k : ℕ) (ρ t : ℝ),
  Fintype.card S / Fintype.card C ≤ ρ → ρ < k → Real.exp (3 * ρ) ≤ 1 + t →
  mean (unif (S → C)) (fun h => ind (¬ Even k t h)) ≤ .ofReal (uneven (Fintype.card S) ρ k t)) ∧
  ((∀ z ∈ sets, z.1 ≤ 32 ∧ (∀ i, let d := depth z.1 z.2.1 i; Cap (2 ^ d) (2 ^ (8 * z.2.2)) (least d z.2.2)) ∧
    (points z.1 z.2.1 z.2.2 : ℝ) ^ 3 * 2 ^ (-512 : ℤ) / 6 ≤ 2 ^ (-128 : ℤ)) ∧
  (points 9 112 17 : ℝ) ≤ 2 ^ (112.6 : ℝ) ∧ (points 14 117 17 : ℝ) ≤ 2 ^ (123.1 : ℝ)) ∧
  (sets.Nodup ∧ sets.length = 274 ∧ (∀ z ∈ sets, 7 * z.1 ≤ z.2.1 ∧ z.2.1 ≤ 22 * z.1 ∧ 104 ≤ z.2.1 ∧ z.2.1 < 128) ∧
  [(9, 112, 17), (8, 110, 17), (7, 110, 17), (7, 109, 17), (14, 117, 17), (14, 117, 19),
    (17, 121, 18), (11, 113, 17), (5, 104, 17)] ⊆ sets) ∧
  (∀ (L C x : ℝ), Cap L C x ↔
  (L * 2 ^ 127 / C < x ∧ chernoff (L * 2 ^ 127 / C) x ≤ 2 ^ (-268 : ℤ) / (2 * L))) ∧
  (∀ (μ x : ℝ), chernoff μ x =
  (Real.exp (-μ) * (Real.exp 1 * μ / x) ^ x : ℝ)) ∧
  (∀ (N ρ k t : ℝ), uneven N ρ k t =
  (N * chernoff ρ k + Real.exp (-(2 * (1 + t - Real.exp (3 * ρ)) ^ 2 * N / (9 * k ^ 4))) : ℝ)) :=
  ⟨secondLemma.1,
    secondLemma.2.1,
    secondLemma.2.2,
    twigPlants.1,
    numbers,
    listed,
    by intros; rfl,
    by intros; rfl,
    by intros; rfl⟩
/-- The points of a first message. -/
theorem heads_points :
  (∀ (Z : Type) (V : Z → Type) (S : Shape) (R : Rel S.K S.Wit S.Pad) (O : Ops R Z V) g σ π F q,
  val g (O.recover σ π) = some (F, q) → OpensAmbiguous O g σ π ∨ q = tagsOf O g σ F π.later.c (chosen O g σ F)) ∧
  (∀ (S : Shape) (R : Rel S.K S.Wit S.Pad) (X : Space (S := S)) T e C sa co (g : Tab R X) σ π s,
  val g (T.regrow σ π.later.c π.opening) = some s → (openedBy σ π.later.c s).card ≤ ∑ i, 2 ^ (S.n i + 1) ∧
    (OpensAmbiguous (hashed T e C sa co) g σ π ↔ Shared g (openedBy σ π.later.c s))) ∧
  (∀ (Z : Type) (V : Z → Type) (G : Gadget) (Head Tail Pad Com : Type) [Fintype Head] [Fintype Tail]
  [Fintype Pad] [Fintype Com] [Inhabited Com] dm ln R (O : Ops (S := G.lean Head Tail Pad Com dm ln) R Z V) T,
  O.T = leanTrees G T → ∀ g σ F (x : Fin G.τ → ℝ), let N i : Nodes Head := fun n p s => val g (T σ i n p s)
  (∀ i, ¬ Heavy (N i) (x i) (com O g σ i)) → (∀ i, ¬ Ambiguous (N i) (com O g σ i) (F.1 i)) →
  ((pointSet O g σ F).ncard : ℝ) ≤ ∏ i, (2 ^ (G.n i + 1) + 2 * x i)) ∧
  (∀ (G : Gadget) (Head Tail Pad Com : Type) [Fintype Head] [Fintype Tail] [Fintype Pad] [Fintype Com]
  [Inhabited Com] dm ln z R C sa co (g : Tab R (leanSpace G Head Tail Pad Com dm ln z)) (σ : z.Salt) F x k t,
  ¬ Spoilt x k t g (σ, F.1) → ((pointSet (leanOps G z C sa co) g σ F).ncard : ℝ) ≤ ∏ i, (2 ^ (G.n i + 1) + 2 * x i)) ∧
  (∀ y ∈ sets, ∀ (G : Gadget) (Head Tail Pad Com : Type) [Fintype Head] [Fintype Tail] [Fintype Pad]
  [Fintype Com] [Inhabited Com], G.τ = y.1 → Fintype.card Com = 2 ^ (8 * y.2.2) →
  (∀ i, G.n i + 1 = y.2.1 / y.1 + if i.val < y.2.1 % y.1 then 1 else 0) → let x i : ℝ := least (G.n i + 1) y.2.2
  2 ^ 136 ≤ Fintype.card Com ∧ G.τ ≤ 32 ∧ (∀ i, G.n i < 64 ∧ Cap (2 ^ (G.n i + 1)) (Fintype.card Com) (x i)) ∧
  ∀ dm ln z R C sa co (g : Tab R (leanSpace G Head Tail Pad Com dm ln z)) (σ : z.Salt) F k t, ¬ Spoilt x k t g (σ, F.1) →
    (pointSet (leanOps G z C sa co) g σ F).ncard ≤ points y.1 y.2.1 y.2.2) :=
  ⟨pointCounts.1,
    pointCounts.2.1,
    pointCounts.2.2.1,
    pointCounts.2.2.2.1,
    pointCounts.2.2.2.2⟩
/-- Lemma 1, and the bound on opened leaves with a second seed. -/
theorem heads_plants :
  (∀ (Ω α : Type) (G : Gadget) (Head Tail Pad Com : Type) [Fintype Head] [Fintype Tail] [Fintype Pad]
  [Fintype Com] [Inhabited Com] dm ln z R (τ : PMF Ω) (tab : Ω → Tab R (leanSpace G Head Tail Pad Com dm ln z)) put o
  (see : α → z.Salt × G.Leaves Com) (μ x : Fin G.τ → ℝ) (k : ℕ) (ρ t : ℝ), Fresh τ tab put Pt.law o →
  (∀ u, isLeaf u ∨ isNode u → o u) → let N : ℝ := 2 ^ Fintype.card Head
  N / Fintype.card Com ≤ ρ → ρ < k → Real.exp (3 * ρ) ≤ 1 + t → (∀ i, 2 ^ G.n i * N / Fintype.card Com ≤ μ i ∧ μ i < x i) →
  Serves (leanPlanting tab put x k t see) τ tab (fun w y => Spoilt x k t (tab w) (see y)) (fun u => isLeaf u || isNode u)
    (max (saltShare G N ρ μ x k t) (t / N)) (saltShare G N ρ μ x k t + (∑ i, 2 ^ G.n i) * k ^ 4 / (2 * N ^ 2))) ∧
  (∀ (Ω α : Type) (G : Gadget) (Head Tail Pad Com : Type) [Fintype Head] [Fintype Tail] [Fintype Pad]
  [Fintype Com] [Inhabited Com] dm ln z R (τ : PMF Ω) (tab : Ω → Tab R (leanSpace G Head Tail Pad Com dm ln z)) put o
  (see : α → z.Salt × G.Leaves Com) (x : Fin G.τ → ℝ), Fresh τ tab put Pt.law o → (∀ u, isLeaf u ∨ isNode u → o u) →
  Fintype.card Head = 128 → 2 ^ 136 ≤ Fintype.card Com → G.τ ≤ 32 →
  (∀ i, G.n i < 64 ∧ Cap (2 ^ (G.n i + 1)) (Fintype.card Com) (x i)) → let win w y := Spoilt x 64 (2 ^ (-6 : ℤ)) (tab w) (see y)
  Serves (leanPlanting tab put x 64 (2 ^ (-6 : ℤ)) see) τ tab win (fun u => isLeaf u || isNode u) (2 ^ (-134 : ℤ)) (2 ^ (-134 : ℤ)) ∧
  (∀ p j q d h, Counted Qrom.all o j q d h p → wins τ tab p win ≤ Core.work (j * q) d (h + (1 : ℕ)) * 2 ^ (-134 : ℤ)) ∧
  ∀ p h, Law.Calls o p h → wins τ tab p win ≤ (h + 1) / 2 ^ 134) ∧
  (∀ (α : Type) (G : Gadget) (Head Tail Pad Com : Type) [Fintype Head] [Fintype Tail] [Fintype Pad]
  [Fintype Com] [Inhabited Com] dm ln z R (see : α → z.Salt × G.Leaves Com) (x : Fin G.τ → ℝ)
  (check : α → Run (leanSpace G Head Tail Pad Com dm ln z) R Prop), Fintype.card Head = 128 → 2 ^ 136 ≤ Fintype.card Com →
  G.τ ≤ 32 → (∀ i, G.n i < 64 ∧ Cap (2 ^ (G.n i + 1)) (Fintype.card Com) (x i)) →
  (∀ g y, True ∈ (fixed g (check y)).support → Spoilt x 64 (2 ^ (-6 : ℤ)) g (see y)) → let o u := isLeaf u || isNode u
  (∀ p j q d h, Counted Qrom.all o j q d h p →
    (Env.random Pt.law).Pr (p >>= check) ≤ Core.work (j * q) d (h + (1 : ℕ)) * 2 ^ (-134 : ℤ)) ∧
  ∀ (I : Type) (RI : I → Type) (E : Env I RI) (p : Nizk.World RI _ α) h, Law.Calls (Sum.elim (fun _ => false) o) p h →
    (Nizk.rom E Pt.law).Pr (p >>= fun y => Nizk.own (check y)) ≤ (h + 1) / 2 ^ 134) ∧
  (∀ (α : Type) (G : Gadget) (Head Tail Pad Com : Type) [Fintype Head] [Fintype Tail] [Fintype Pad]
  [Fintype Com] [Inhabited Com] dm ln z R (see : α → List (z.Salt × G.Leaves Com)) (m : ℕ)
  (check : α → Run (leanSpace G Head Tail Pad Com dm ln z) R Prop), Fintype.card Head = 128 → 2 ^ 136 ≤ Fintype.card Com →
  G.τ ≤ 32 → (∀ i, G.n i < 64) → (∀ y, (see y).length ≤ m) →
  (∃ x, (∀ i, Cap (2 ^ (G.n i + 1)) (Fintype.card Com) (x i)) ∧
      ∀ g y, True ∈ (fixed g (check y)).support → ∃ v ∈ see y, Spoilt x 64 (2 ^ (-6 : ℤ)) g v) ∨
    (∀ g y, True ∈ (fixed g (check y)).support → ∃ v ∈ see y, Twinned g v) → let o u := isLeaf u || isNode u
  (∀ p j q d h, Counted Qrom.all o j q d h p →
    (Env.random Pt.law).Pr (p >>= check) ≤ Core.work (j * q) d (h + m) * 2 ^ (-134 : ℤ)) ∧
  ∀ (I : Type) (RI : I → Type) (E : Env I RI) (p : Nizk.World RI _ α) h, Law.Calls (Sum.elim (fun _ => false) o) p h →
    (Nizk.rom E Pt.law).Pr (p >>= fun y => Nizk.own (check y)) ≤ (h + m) / 2 ^ 134) ∧
  (∀ (Ω α : Type) (S : Shape) (R : Rel S.K S.Wit S.Pad) (X : Space (S := S)) (τ : PMF Ω) (tab : Ω → Tab R X)
  put o (opened : α → Finset (Spot X)) (n : ℕ), Fresh τ tab put Pt.law o → (∀ z, isLeaf z → o z) → (∀ y, (opened y).card ≤ n) →
  let ε : ℝ := Fintype.card S.Seed / (2 * Fintype.card S.Com)
  Serves (leafPlanting tab put opened) τ tab (fun w y => Shared (tab w) (opened y)) isLeaf ε (2 * n * ε) ∧
  (∀ p j q d h, Counted Qrom.all o j q d h p →
    wins τ tab p (fun w y => Shared (tab w) (opened y)) ≤ Core.work (j * q) d (h + (2 * n : ℕ)) * ε) ∧
  (Fintype.card S.Seed = 2 ^ 128 → Fintype.card S.Com = 2 ^ 256 → ε = 1 / (2 * 2 ^ 128))) ∧
  (∀ (α : Type) (S : Shape) (R : Rel S.K S.Wit S.Pad) (X : Space (S := S)) (opened : α → Finset (Spot X))
  (n : ℕ) (check : α → Run X R Prop), (∀ y, (opened y).card ≤ n) →
  (∀ g y, True ∈ (fixed g (check y)).support → Shared g (opened y)) →
  let ε : ℝ := Fintype.card S.Seed / (2 * Fintype.card S.Com)
  (∀ p j q d h, Counted Qrom.all isLeaf j q d h p →
    (Env.random Pt.law).Pr (p >>= check) ≤ Core.work (j * q) d (h + (2 * n : ℕ)) * ε) ∧
  ∀ (I : Type) (RI : I → Type) (E : Env I RI) (p : Nizk.World RI _ α) h, Law.Calls (Sum.elim (fun _ => false) isLeaf) p h →
    (Nizk.rom E Pt.law).Pr (p >>= fun y => Nizk.own (check y)) ≤ (h + 2 * n) * ε) ∧
  (∀ (G : Gadget) (N ρ : ℝ) (μ x : Fin G.τ → ℝ) (k t : ℝ), saltShare G N ρ μ x k t =
  (∑ i, 2 ^ (G.n i + 1) * (2 * N * chernoff (μ i) (x i) + uneven N ρ k t) : ℝ)) :=
  ⟨twigPlants.2,
    firstLemma,
    inRom,
    inRomMany,
    sharedLeaves.1,
    sharedLeaves.2,
    by intros; rfl⟩
end
end Vrf.Vole.Count
