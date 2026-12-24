import OilAndVinegar.Definitions.Encryption
import Shared.Complexity.PolyTime
import Shared.Cryptography.Basic

/-!
# Drawing with field elements as coins

The shared library has a calculus of polynomial time, in which `PTime e f` says that `f a` can be computed from the code
`e a` of a parameter `a`. This file adds two notions to it, with rules that let the tactic `polytime` prove them:
`PStrings` for types that consist of field elements, and `PDraw` for distributions.
-/

noncomputable section
namespace OilAndVinegar
open Complexity Cryptography

/-- The finitely many positions of the bits of a field element are given names. -/
instance (priority := low) {F : Type} [Field F] [Bits F] : Coded (Idx F) := .ofFinite _

variable {α α' : Type} {e : α → Tree} {e' : α' → Tree} {X Y ι κ : α → Type} [∀ a, Coded (X a)] [∀ a, Coded (Y a)]
  [∀ a, Coded (ι a)] [∀ a, Coded (κ a)] {F : Type} [Coded F]

/-! ## Types that consist of field elements -/

/-- The elements of `X a` correspond to all tables `I a → F`, and both directions take polynomial time. -/
structure Tabulation (e : α → Tree) (X I : α → Type) [∀ a, Coded (X a)] [∀ a, Coded (I a)] [∀ a, Finite (I a)]
    (F : Type) [Coded F] where
  write : ∀ a, X a → I a → F
  read : ∀ a, (I a → F) → X a
  read_write : ∀ a x, read a (write a x) = x
  write_read : ∀ a s, write a (read a s) = s
  listed : Listed e I
  ptime_write : PTime (ext e X) fun p => write p.1 p.2
  ptime_read : PTime (ext e fun a => I a → F) fun p => read p.1 p.2

theorem Tabulation.read_bijective [∀ a, Finite (ι a)] (T : Tabulation e X ι F) (a : α) :
    Function.Bijective (T.read a) :=
  Function.bijective_iff_has_inverse.2 ⟨T.write a, T.write_read a, T.read_write a⟩

/-- Up to a rearrangement in polynomial time, `X a` is the set of all strings over `F` of some length. -/
def PStrings (e : α → Tree) (X : α → Type) [∀ a, Coded (X a)] (F : Type) [Coded F] : Prop :=
  ∃ length : α → ℕ, Nonempty (Tabulation e X (fun a => Fin (length a)) F)

/-- The entries of a table can be put in a row. -/
theorem Tabulation.strings [∀ a, Finite (ι a)] (T : Tabulation e X ι F) : PStrings e X F := by
  obtain ⟨write, read, read_write, write_read, listed, _, _⟩ := T
  have := fun a => Fintype.ofFinite (ι a)
  obtain ⟨number, to_number, of_number⟩ := listed.exists_equivFin
  have := to_number.unlam
  have := of_number.unlam
  exact ⟨fun a => Fintype.card (ι a),
    ⟨fun a x j => write a x ((number a).symm j), fun a s => read a fun i => s (number a i),
      by simp [read_write], by simp [write_read], by ptime, by ptime, by ptime⟩⟩

namespace PStrings

theorem pull (h : PStrings e X F) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : PStrings e' (fun a => X (φ a)) F :=
  let ⟨length, ⟨T⟩⟩ := h
  ⟨fun a => length (φ a), ⟨fun a => T.write (φ a), fun a => T.read (φ a), fun a => T.read_write (φ a),
    fun a => T.write_read (φ a), T.listed.pull φ hφ, T.ptime_write.pull _ (hφ.ext_map X),
    T.ptime_read.pull _ (hφ.ext_map fun a => Fin (length a) → F)⟩⟩

@[ptime] theorem letter : PStrings e (fun _ => F) F :=
  Tabulation.strings (ι := fun _ => Unit)
    ⟨fun _ x _ => x, fun _ s => s (), fun _ _ => rfl, fun _ _ => rfl, by ptime, by ptime, by ptime⟩

@[ptime] theorem prod (hX : PStrings e X F) (hY : PStrings e Y F) : PStrings e (fun a => X a × Y a) F := by
  obtain ⟨m, write, read, read_write, write_read, _, _, _⟩ := hX
  obtain ⟨n, write', read', read_write', write_read', _, _, _⟩ := hY
  exact Tabulation.strings (ι := fun a => Fin (m a) ⊕ Fin (n a))
    ⟨fun a p => Sum.elim (write a p.1) (write' a p.2),
      fun a s => (read a fun i => s (.inl i), read' a fun j => s (.inr j)),
      by simp [read_write, read_write'], fun a s => by ext (i | j) <;> simp [write_read, write_read'],
      by ptime, by ptime, by ptime⟩

@[ptime] theorem arrow [∀ a, Finite (ι a)] (hι : Listed e ι) (hX : PStrings e X F) :
    PStrings e (fun a => ι a → X a) F := by
  obtain ⟨n, write, read, read_write, write_read, _, _, _⟩ := hX
  exact Tabulation.strings (ι := fun a => ι a × Fin (n a))
    ⟨fun a f p => write a (f p.1) p.2, fun a s i => read a fun j => s (i, j), by simp [read_write], by simp [write_read],
      by ptime, by ptime, by ptime⟩

@[ptime] theorem matrix [∀ a, Finite (ι a)] [∀ a, Finite (κ a)] (rows : Listed e ι) (columns : Listed e κ) :
    PStrings e (fun a => Matrix (ι a) (κ a) F) F :=
  arrow rows (arrow columns letter)

end PStrings

/-! ## Distributions -/

/-- From the code `e a` one can draw exactly from `μ a` in polynomial time, with uniform elements of `F` as coins. -/
def PDraw (e : α → Tree) {Y : α → Type} [∀ a, Coded (Y a)] (μ : ∀ a, Law (Y a)) (F : Type) [Coded F] [Finite F]
    [Nonempty F] : Prop :=
  ∃ (coins : α → ℕ) (draw : ∀ a, (Fin (coins a) → F) → Y a),
    PTime e coins ∧ PTime (ext e fun a => Fin (coins a) → F) (fun p => draw p.1 p.2) ∧ ∀ a, μ a = law (draw a)

theorem samplableOver_iff [Coded α] [Field F] [Fintype F] {μ : ∀ a, Law (Y a)} : SamplableOver F μ ↔ PDraw enc μ F := by
  simp only [SamplableOver, PDraw, efficient_iff, polyTime_iff_ptime]

namespace PDraw
variable [Finite F] [Nonempty F] {μ : ∀ a, Law (X a)} {ν ν' : ∀ a, Law (Y a)}

theorem congr (h : PDraw e ν F) (eq : ∀ a, ν' a = ν a) : PDraw e ν' F := (funext eq : ν' = ν) ▸ h

theorem pull (h : PDraw e ν F) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : PDraw e' (fun a => ν (φ a)) F :=
  let ⟨coins, draw, h_coins, h_draw, eq⟩ := h
  ⟨fun a => coins (φ a), fun a => draw (φ a), h_coins.pull φ hφ, h_draw.pull _ (hφ.ext_map fun a => Fin (coins a) → F),
    fun a => eq (φ a)⟩

@[ptime] protected theorem pure {y : ∀ a, Y a} (h : PTime e y) : PDraw e (fun a => Law.pure (y a)) F :=
  ⟨fun _ => 0, fun a _ => y a, .const 0, h.weaken, fun _ => (law_const _).symm⟩

@[ptime] theorem map {f : ∀ a, X a → Y a} (h : PDraw e μ F) (hf : PTime (ext e X) fun p => f p.1 p.2) :
    PDraw e (fun a => (μ a).map (f a)) F :=
  let ⟨coins, draw, h_coins, h_draw, eq⟩ := h
  ⟨coins, fun a ρ => f a (draw a ρ), h_coins, hf.substAlong _ ptree_ext h_draw, fun a => congrArg (·.map (f a)) (eq a)⟩

@[ptime] protected theorem unif [∀ a, Finite (X a)] [∀ a, Nonempty (X a)] (h : PStrings e X F) :
    PDraw e (fun a => unif (X a)) F :=
  let ⟨length, ⟨T⟩⟩ := h
  ⟨length, T.read, .of_listed_fin T.listed, T.ptime_read, fun a => (law_bijective (T.read_bijective a)).symm⟩

@[ptime] protected theorem law [∀ a, Finite (X a)] [∀ a, Nonempty (X a)] {f : ∀ a, X a → Y a} (h : PStrings e X F)
    (hf : PTime (ext e X) fun p => f p.1 p.2) : PDraw e (fun a => law (f a)) F :=
  (PDraw.unif h).map hf

/-- Over inputs of polynomial length, the number of coins need not depend on the input. -/
theorem common {f : ∀ a, X a → Law (Y a)} (h : PDraw (ext e X) (fun p => f p.1 p.2) F) (short : Bounded e X) :
    ∃ (coins : α → ℕ) (draw : ∀ a, X a → (Fin (coins a) → F) → Y a), PTime e coins ∧
      PTime (ext (ext e X) fun p => Fin (coins p.1) → F) (fun q => draw q.1.1 q.1.2 q.2) ∧
      ∀ a x, f a x = law (draw a x) := by
  obtain ⟨coins, draw, h_coins, h_draw, eq⟩ := h
  obtain ⟨bound, h_bound, le_bound⟩ := h_coins.pbound.exists_forall_le short
  obtain ⟨N, hN, bound_le⟩ := h_bound.exists_ptime
  have fits (p : Σ a, X a) : coins p ≤ N p.1 := (le_bound p).trans (bound_le _)
  have cut : PTime (ext (ext e X) fun p => Fin (N p.1) → F) fun q i => q.2 (Fin.castLE (fits q.1) i) := by ptime
  exact ⟨N, fun a x ρ => draw ⟨a, x⟩ fun i => ρ (Fin.castLE (fits ⟨a, x⟩) i), hN,
    h_draw.pull (fun q : Σ p : Σ a, X a, Fin (N p.1) → F => ⟨q.1, fun i => q.2 (Fin.castLE (fits q.1) i)⟩)
      (ptree_ext.node cut),
    fun a x => (eq ⟨a, x⟩).trans (law_comp (law_coordinates (Fin.castLE_injective _)) _).symm⟩

@[ptime] protected theorem bind {f : ∀ a, X a → Law (Y a)} (h : PDraw e μ F)
    (hf : PDraw (ext e X) (fun p => f p.1 p.2) F) : PDraw e (fun a => (μ a).bind (f a)) F := by
  obtain ⟨coins, first, _, h_first, eq⟩ := h
  obtain ⟨coins', second, _, _, eq'⟩ :=
    common (e := e) (X := fun a => Fin (coins a) → F) (f := fun a ρ => f a (first a ρ))
      (hf.pull (fun p : Σ a, Fin (coins a) → F => ⟨p.1, first p.1 p.2⟩) (ptree_ext.node h_first)) (by ptime)
  refine (PDraw.law (e := e) (f := fun a (ρ : (Fin (coins a) → F) × (Fin (coins' a) → F)) => second a ρ.1 ρ.2)
    (by ptime) (by ptime)).congr fun a => ?_
  simp only [eq, law_bind, eq', law_prod]

@[ptime] theorem prod (h : PDraw e μ F) (h' : PDraw e ν F) : PDraw e (fun a => (μ a).prod (ν a)) F := by
  unfold Law.prod
  ptime

@[ptime] theorem iid [∀ a, Finite (ι a)] (h : PDraw e ν F) (hι : Listed e ι) : PDraw e (fun a => (ν a).iid (ι a)) F := by
  obtain ⟨coins, draw, _, _, eq⟩ := h
  refine (PDraw.law (e := e) (f := fun a (ρ : ι a → Fin (coins a) → F) i => draw a (ρ i)) (by ptime) (by ptime)).congr
    fun a => ?_
  rw [law_pi_eq_pi fun _ => draw a, eq]

/-! The same rules for experiments in `do` notation. -/

@[ptime] theorem do_pure {y : ∀ a, Y a} (h : PTime e y) : PDraw e (fun a => (pure (y a) : Law (Y a))) F := .pure h

@[ptime] theorem do_bind {f : ∀ a, X a → Law (Y a)} (h : PDraw e μ F) (hf : PDraw (ext e X) (fun p => f p.1 p.2) F) :
    PDraw e (fun a => μ a >>= f a) F := h.bind hf

end PDraw
end OilAndVinegar
