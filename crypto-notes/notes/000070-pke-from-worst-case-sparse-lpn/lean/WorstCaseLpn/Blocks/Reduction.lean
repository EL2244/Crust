import WorstCaseLpn.Blocks.Basic
import WorstCaseLpn.Blocks.Checking
import WorstCaseLpn.Blocks.Coordinates
import WorstCaseLpn.HardMatrix.Basic
import Shared.Complexity.PolyTime.Circuit.Netlist
import Shared.Cryptography.Noise.Local
import Shared.Cryptography.Spaces

/-! # Arranging the equations in blocks (Step 5 of Section 8.3)

The reduction finds the bases in the matrix that it is given, and hands each block the right sides of its rows. In a slot without
a row the true right side is zero, so fresh noise will do. The spare rows are kept for checking. -/

noncomputable section
namespace WorstCaseLpn
open Complexity Cryptography Matrix

variable {ι : Type} {k N m B c S size : ℕ} {β ε : ℝ}

/-- Entries that are copied from distinct places of `y`, or else from a fresh string, are independent. -/
private theorem copies_independent {P C Z : Type} [Finite ι] [Finite P] [Finite C] {I : P → Option ι} {J : C → ι}
    (disjoint : NoRepeats (Sum.elim I fun t => some (J t))) (μ ν : Law F2) (f : (P → F2) → (C → F2) → Z) :
    ((μ.iid P).bind fun fresh => (ν.iid ι).map fun y => f (fun p => (I p).elim (fresh p) y) fun t => y (J t)) =
      (Law.pi fun p => (I p).elim μ fun _ => ν).bind fun y => (ν.iid C).map (f y) := by
  let source : P ⊕ C → P ⊕ ι := Sum.elim (fun p => (I p).elim (.inl p) .inr) fun t => .inr (J t)
  have read {X : Type} (fresh : P → X) (y : ι → X) (p : P) : Sum.elim fresh y (source (.inl p)) = (I p).elim (fresh p) y := by
    cases row : I p <;> simp [source, row]
  have origin (q : P ⊕ C) : Sum.elim (q = .inl ·) (Sum.elim I (fun t => some (J t)) q = some ·) (source q) := by
    rcases q with p | t
    · cases row : I p <;> simp [source, row]
    · rfl
  have distinct : Function.Injective source := fun q q' same => by
    have first := origin q
    have second := origin q'
    rw [same] at first
    rcases place : source q' with p | a <;> rw [place] at first second
    exacts [first.trans second.symm, disjoint q q' a first second]
  have copied := congrArg (Law.map · fun z => f (fun p => z (.inl p)) fun t => z (.inr t))
    (Law.pi_map_comp (Sum.elim (fun _ : P => μ) fun _ : ι => ν) distinct)
  simp only [Law.pi_sumElim (ι := P), Law.bind_map, Law.map_map, read] at copied
  exact copied

/-- One bit for each equation of each block. -/
abbrev BlockBits (N B : ℕ) : Type := Option (Fin B) × Fin N → F2

section
variable (v : ι → Str N) (I : Option (Fin B) × Fin N → Option ι) (J : Fin c → ι) (R : Blocks N B)

/-- The blocks with the right sides `y`, and the check rows with the right sides `y'`. The spare block gives the coordinates. -/
def arranged (y : BlockBits N B) (y' : Str c) : ((Blocks N B × BlockBits N B) × (Fin c → Str N)) × Str c :=
  (((fun g => newBlock I R none g, y), fun t => newRow R none (v (J t))), y')

/-- What the reduction makes of the right sides `y`. -/
def arrange (fresh : BlockBits N B) (y : ι → F2) := arranged v I J R (fun p => (I p).elim (fresh p) y) fun t => y (J t)

variable {v I J R} [Finite ι]

/-- Noisy right sides under `x` become noisy right sides under `ξ`. -/
theorem ManyBases.arrange_noisy (bases : ManyBases v I J R) (β : ℝ) (x : Str N) :
    ((noise _ β).bind fun fresh => (noise ι β).map fun e => arrange v I J R fresh fun a => v a ⬝ᵥ x + e a) =
      (noise _ β).bind fun e => (noise (Fin c) β).map fun e' => arranged v I J R
        (fun p => (newBlock I R none p.1 *ᵥ newSecret I R none x) p.2 + e p)
        (fun t => newRow R none (v (J t)) ⬝ᵥ newSecret I R none x + e' t) := by
  have same (μ : Law F2) (p) : ((I p).elim μ fun _ => μ) = μ := by cases I p <;> rfl
  have sum (b : F2) (e : ι → F2) (p) : ((I p).elim b fun a => v a ⬝ᵥ x + e a) = (I p).elim 0 v ⬝ᵥ x + (I p).elim b e := by
    cases I p <;> simp
  have independent := copies_independent bases.disjoint (bernoulliBit ((1 - β) / 2)) (bernoulliBit ((1 - β) / 2)) fun e e' =>
    arranged v I J R (fun p => (I p).elim 0 v ⬝ᵥ x + e p) fun t => v (J t) ⬝ᵥ x + e' t
  simp only [same] at independent
  simp only [arrange, sum, bases.newBlock_mulVec, bases.newRow_dotProduct]
  exact independent

/-- From uniform bits, the check rows get bits that are independent of everything else. -/
theorem ManyBases.arrange_uniform (bases : ManyBases v I J R) (β : ℝ) :
    ∃ rest : Law _, ((noise _ β).bind fun fresh => (unif (ι → F2)).map (arrange v I J R fresh)) = rest.prod (unif (Str c)) := by
  rw [unif_fun ι, unif_fun (Fin c)]
  exact ⟨.map _ fun y => (arranged v I J R y 0).1, copies_independent bases.disjoint _ _ (arranged v I J R)⟩

end

/-- The rows of a sparse matrix, as vectors. -/
def rowVectors (A : Tuples N m k) : Fin m → Str N := fun a i => ∑ j, if A a j = i then 1 else 0

theorem parities_eq_dotProduct (A : Tuples N m k) (x : Str N) : parities A x = fun a => rowVectors A a ⬝ᵥ x :=
  (incidence_mulVec A x).symm

/-- One circuit of the given size arranges every matrix of `m` rows in `B + 1` blocks and `c` check rows. -/
def Arranges (k N m B c size : ℕ) : Prop :=
  ∃ (I : Tuples N m k → _) (J : Tuples N m k → Fin c → Fin m) (R : Tuples N m k → Blocks N B),
    (∀ A, ManyBases (rowVectors A) (I A) (J A) (R A)) ∧
    HasCirc (fun ((fresh, A, y) : BlockBits N B × Tuples N m k × Str m) => arrange (rowVectors A) (I A) (J A) (R A) fresh y) size

/-- By Lemma 7.1 this takes polynomial time, so it has circuits of polynomial size. -/
theorem exists_arranges (k : ℕ) {N m B c : ℕ → ℕ} (hN : PTime enc N) (hm : PTime enc m) (hB : PTime enc B) (hc : PTime enc c)
    (enough : ∀ T, (B T + 1) * N T + c T ≤ m T) : ∃ d, ∀ T, Arranges k (N T) (m T) (B T) (c T) (T ^ d + d) := by
  obtain ⟨I, J, R, hI, hJ, hR, bases⟩ := many_bases (e := Complexity.ext enc fun T => Tuples (N T) (m T) k)
    (G := fun a => Option (Fin (B a.1))) (c := fun a => c a.1) (v := fun a => rowVectors a.2)
    (by polytime) (by polytime) (by polytime) (by polytime) fun a => by simpa using enough a.1
  obtain ⟨size, small, circuit⟩ := PTime.hasCirc (e := enc)
    (f := fun T (p : BlockBits (N T) (B T) × Tuples (N T) (m T) k × Str (m T)) =>
      arrange (B := B T) (c := c T) (rowVectors p.2.1) (I ⟨T, p.2.1⟩) (J ⟨T, p.2.1⟩) (R ⟨T, p.2.1⟩) p.1 p.2.2)
    (by polytime) (by ptime) (by ptime)
  obtain ⟨d, -, le⟩ := small.exists_le_poly (t := fun T => T) 0
  exact ⟨d, fun T => ⟨fun A => I ⟨T, A⟩, fun A => J ⟨T, A⟩, fun A => R ⟨T, A⟩, fun A => bases ⟨T, A⟩, (circuit T).mono (le T)⟩⟩

/-- **The secret of the blocks is hard to find.** Otherwise a test could arrange its equations, find the secret and check it, and
so tell right sides from uniform bits. -/
theorem HardMatrix.blocks (hard : HardMatrix k N (Fin m) β (S + checkSize N c + size) ε) (arranges : Arranges k N m B c size)
    (β0 : 0 ≤ β) (β1 : β ≤ 1) : HardBlocks N B β S (ε + 2 * checkError β c) := by
  obtain ⟨𝒜, hard⟩ := hard
  obtain ⟨I, J, R, bases, circuit⟩ := arranges
  let M (A : Tuples N m k) := newBlock (I A) (R A) none
  let ξ (A : Tuples N m k) := newSecret (I A) (R A) none
  refine ⟨(𝒜.prod (unif (Str N))).map fun p => (M p.1, ξ p.1 p.2), fun d mem => ?_, ?_⟩
  · obtain ⟨⟨A, x⟩, -, rfl⟩ := Law.mem_support_map.1 mem
    exact ⟨(bases A).newBlock_self none, (bases A).isUnit_newBlock none⟩
  choose rest uniform using fun A => (bases A).arrange_uniform β
  have still_hard := Indist.bind (noise _ β) fun fresh =>
    Indist.map hard (circuit.comp_proj ((IsProj.const fresh).prodMk IsProj.id)) le_rfl
  refine unpredictable_of_checks ((𝒜.prod (unif (Str N))).prod (noise (Option (Fin B) × Fin N) β))
    (view := fun ((A, x), e) => (M A, fun p => (M A p.1 *ᵥ ξ A x) p.2 + e p))
    (check := fun ((A, _), _) t => newRow (R A) none (rowVectors A (J A t)))
    (ξ := fun ((A, x), _) => ξ A x) (𝒜.bind rest) β0 β1 ((congrArg₂ (Indist _ ε) ?noisy ?uniform).mp still_hard)
  case noisy =>
    simp only [Law.bind_map, Law.map_map, Law.prod_bind, parities_eq_dotProduct]
    exact (Law.bind_comm ..).trans <| Law.bind_congr _ fun A =>
      (Law.bind_comm ..).trans (Law.bind_congr _ ((bases A).arrange_noisy β))
  case uniform =>
    rw [← Law.bind_prod_left]
    exact (Law.bind_comm _ 𝒜 fun fresh A => (unif _).map (arrange (rowVectors A) (I A) (J A) (R A) fresh)).trans
      (Law.bind_congr _ uniform)

end WorstCaseLpn
