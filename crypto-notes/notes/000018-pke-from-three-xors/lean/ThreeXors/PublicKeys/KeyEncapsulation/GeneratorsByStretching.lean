import ThreeXors.Background.Circuits.StretchingInPolynomialTime
import ThreeXors.PublicKeys.Encryption.OneBitScheme
import ThreeXors.PublicKeys.KeyEncapsulation.RunningTimeOfChain
import ThreeXors.PublicKeys.PathHiding.PseudorandomnessOfPuncturedKeys
import Foundations.PolyTime.Circuit.RichAdvice

/-! # The generators of the chain

The key encapsulation needs three pseudorandom generators. All of them are obtained by iterating the generator with one
bit of stretch that Section 14.4 assumes. This takes polynomial time and loses a polynomial factor in security
(`Generators.exists_computed`). -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 4096

namespace Pke.Path

open Unif

/-! ## Program sizes -/

section Programs
variable {St Out : Type} [Bits St] [Bits Out]

/-- A tree program of depth `d` has size `T`: this bounds its lengths and depth together, and the circuits of both its
maps. -/
structure Program.Sized (P : Program St Out) (d T : ℕ) : Prop where
  lens : len St + len Out + d ≤ T
  next : HasCirc P.next T
  out : HasCirc P.out T

theorem Program.Sized.mono {P : Program St Out} {d T T' : ℕ} (h : P.Sized d T) (le : T ≤ T') : P.Sized d T' :=
  ⟨h.lens.trans le, h.next.mono le, h.out.mono le⟩

end Programs

/-- A polynomial-time tree program has polynomial size. -/
private theorem Program.Computed.exists_sized {α : Type} {e : α → Unif.Tree} {St Out : α → Type} [∀ a, Bits (St a)]
    [∀ a, Coded (St a)] [∀ a, Coded (Idx (St a))] [∀ a, Bits (Out a)] [∀ a, Coded (Out a)] [∀ a, Coded (Idx (Out a))]
    {P : ∀ a, Program (St a) (Out a)} {d : α → ℕ} (h : Program.Computed e P) (hSt : PSpace e St) (hOut : PSpace e Out)
    (hd : PTime e d) : ∃ T, PBound e T ∧ ∀ a, (P a).Sized (d a) (T a) := by
  have step := h.next
  obtain ⟨T₁, h₁, next⟩ := PTime.hasCirc (e := e) (f := fun a => (P a).next)
    (.lam (.const F2) (by ptime)) hSt (by ptime)
  obtain ⟨T₂, h₂, out⟩ := h.out.hasCirc (f := fun a => (P a).out) hSt hOut
  exact ⟨_, ((((PTime.len hSt.idx).pbound.add (PTime.len hOut.idx).pbound).add hd.pbound).add h₁).add h₂,
    fun a => ⟨by omega, (next a).mono (by omega), (out a).mono (by omega)⟩⟩

/-! ## The generators: size and security -/

namespace Generators

section One
variable {n ρ s T T' σ : ℕ} {ε : ℝ} {Ks : Type} [Bits Ks] [AddCommGroup Ks] {H : Generators n ρ s Ks}

/-- `T` bounds the sizes of the generators and of the punctured forms of Start and Step. -/
structure Sized (H : Generators n ρ s Ks) (T : ℕ) : Prop where
  tree : H.tree.Sized ((ρ + 1) * s) T
  long : HasCirc H.long T
  head : (H.head.punctured ((ρ + 1) * s)).Sized ((ρ + 1) * s) T
  link : (H.link.punctured (ρ * s)).Sized (ρ * s) T

theorem Sized.mono (h : H.Sized T) (le : T ≤ T') : H.Sized T' :=
  ⟨h.tree.mono le, h.long.mono le, h.head.mono le, h.link.mono le⟩

variable [Finite Ks]

/-- What the chain needs of its generators. In both trees, a co-path and the value at its leaf are jointly pseudorandom.
So is the mask of the hidden string. -/
structure Secure (H : Generators n ρ s Ks) (σ : ℕ) (ε : ℝ) : Prop where
  tree : ∀ z : V ((ρ + 1) * s), Pseudorandom σ ε fun k => (H.tree.leaving k z, H.tree.value k z)
  seeds : ∀ z : V ((ρ + 1) * s), Pseudorandom σ ε fun k => (H.seeds.leaving k z, H.seeds.value k z)
  long : Pseudorandom σ ε H.long

/-- If the three generators are pseudorandom, then so are the co-paths, by one hybrid for each level of the tree. -/
private theorem Sized.secure (h : H.Sized T) (double : Pseudorandom (σ + (ρ + 1) * s * T) ε H.double)
    (leaf : Pseudorandom (σ + (ρ + 1) * s * T) ε H.leaf) (long : Pseudorandom (σ + (ρ + 1) * s * T) ε H.long) :
    H.Secure σ (((ρ + 1) * s + 1 : ℕ) * ε) := by
  have pos : 0 ≤ ε := long.nonneg
  rw [Nat.cast_succ, add_one_mul]
  exact ⟨Program.pseudorandom_leaving double leaf h.tree.next h.tree.out le_rfl,
    Program.pseudorandom_leaving (P := H.seeds) double (Pseudorandom.id.mono le_rfl pos) h.tree.next
      IsProj.id.hasCirc le_rfl, long.mono (σ.le_add_right _) (le_add_of_nonneg_left (by positivity))⟩

end One

/-- Polynomial-time generators, and the programs that are made from them, have polynomial size. -/
private theorem Computed.exists_sized {α : Type} {e : α → Unif.Tree} {n ρ s : α → ℕ} {Ks : α → Type} [∀ a, Bits (Ks a)]
    [∀ a, Coded (Ks a)] [∀ a, Coded (Idx (Ks a))] [∀ a, AddCommGroup (Ks a)] [∀ a, LinearBits (Ks a)]
    {H : ∀ a, Generators (n a) (ρ a) (s a) (Ks a)} (h : Computed e H) : ∃ T, PBound e T ∧ ∀ a, (H a).Sized (T a) := by
  have ⟨_, _, _, session, _, _, _⟩ := h
  have := session.pAdd
  obtain ⟨T₁, h₁, tree⟩ := h.tree.exists_sized (d := fun a => (ρ a + 1) * s a) (by ptime) (by ptime) (by ptime)
  obtain ⟨T₂, h₂, long⟩ := h.long.hasCirc (f := fun a => (H a).long) (by ptime) (by ptime)
  obtain ⟨T₃, h₃, head⟩ := (h.head.punctured (d := fun a => (ρ a + 1) * s a) (by ptime) (by ptime)
    (by ptime)).exists_sized (d := fun a => (ρ a + 1) * s a) (by ptime) (by ptime) (by ptime)
  obtain ⟨T₄, h₄, link⟩ := (h.link.punctured (d := fun a => ρ a * s a) (by ptime) (by ptime) (by ptime)).exists_sized
    (d := fun a => ρ a * s a) (by ptime) (by ptime) (by ptime)
  exact ⟨_, ((h₁.add h₂).add h₃).add h₄, fun a =>
    ⟨(tree a).mono (by omega), (long a).mono (by omega), (head a).mono (by omega), (link a).mono (by omega)⟩⟩

end Generators

/-- A polynomial-time generator `G` with one bit of stretch gives the three generators of the chain. One polynomial `T`
bounds their sizes and the loss in security. -/
theorem Generators.exists_computed {α : Type} {e : α → Unif.Tree} {n ρ s : α → ℕ} {Ks : α → Type} [∀ a, Bits (Ks a)]
    [∀ a, Coded (Ks a)] [∀ a, Coded (Idx (Ks a))] [∀ a, AddCommGroup (Ks a)] [∀ a, LinearBits (Ks a)]
    [∀ a, Finite (Ks a)] (seed : PTime e n) (rounds : PTime e ρ) (width : PTime e s) (session : PSpace e Ks)
    {G : ∀ a, V (n a) → V (n a) × F2} (time : PTime (ext e fun a => V (n a)) fun p => G p.1 p.2) :
    ∃ H : ∀ a, Generators (n a) (ρ a) (s a) (Ks a), Computed e H ∧ ∃ T, PBound e T ∧ ∀ a,
      (H a).Sized (T a) ∧ ∀ σ ε, Pseudorandom (σ + T a) ε (G a) → (H a).Secure σ (T a * ε) := by
  -- Stretch `G` to each of the three lengths.
  obtain ⟨double, hdouble, T₁, h₁, double_secure⟩ :=
    Generator.exists_stretched_generator (Y := fun a => F2 → V (n a)) (.cube seed) (by ptime) time
  obtain ⟨leaf, hleaf, T₂, h₂, leaf_secure⟩ :=
    Generator.exists_stretched_generator (Y := fun a => Tag (ρ a) (s a) (Ks a) × V (s a)) (.cube seed) (by ptime) time
  obtain ⟨long, hlong, T₃, h₃, long_secure⟩ :=
    Generator.exists_stretched_generator (Y := fun a => Hidden (n a) (ρ a) (s a) (Ks a)) (.cube seed) (by ptime) time
  let H (a : α) : Generators (n a) (ρ a) (s a) (Ks a) := ⟨double a, leaf a, long a⟩
  have computed : Computed e H := ⟨seed, rounds, width, session, hdouble, hleaf, hlong⟩
  obtain ⟨T₄, h₄, sized⟩ := computed.exists_sized
  -- The loss is that of stretching, once for each level of a tree.
  refine ⟨H, computed, fun a => ((ρ a + 1) * s a + 1) * (T₁ a + T₂ a + T₃ a + T₄ a), by ptime, fun a =>
    ⟨(sized a).mono (by simp only [add_mul, mul_add]; omega), fun σ ε h => ?_⟩⟩
  have pos : 0 ≤ ε := h.nonneg
  have stretch {Y : Type} [Bits Y] [Finite Y] [Nonempty Y] {pad : V (n a) → Y} {T : ℕ} (le : T ≤ T₁ a + T₂ a + T₃ a)
      (secure : ∀ s ε, Pseudorandom (s + T) ε (G a) → Pseudorandom s (T * ε) pad) :
      Pseudorandom (σ + (ρ a + 1) * s a * T₄ a) ((T₁ a + T₂ a + T₃ a + T₄ a : ℕ) * ε) pad :=
    (secure _ ε (h.mono (by simp only [add_mul, mul_add]; omega) le_rfl)).mono le_rfl (by gcongr; omega)
  rw [Nat.cast_mul, mul_assoc]
  exact (sized a).secure (stretch (by omega) (double_secure a)) (stretch (by omega) (leaf_secure a))
    (stretch (by omega) (long_secure a))

end Pke.Path

namespace Pke.Keys

open Pke.Path Unif

/-- The three generators for the parameters of the scheme: seeds of `n` bits, `3n + 1` steps and blocks of `n + 1`
bits. -/
abbrev Gens (n : ℕ) : Type := Generators n (3 * n) (n + 1) (Session n)

end Pke.Keys
