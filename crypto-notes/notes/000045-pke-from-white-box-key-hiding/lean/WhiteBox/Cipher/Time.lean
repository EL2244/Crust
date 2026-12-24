import Shared.Complexity.PolyTime
import WhiteBox.Background.Settings
import WhiteBox.Cipher.Basic
import WhiteBox.Definitions.Generators

/-!
# Running a table cipher and its generator

With a hypothesis `PParams` or `PGenerator` at hand, the tactics `ptime` and `relative` know the maps of the cipher and of
the generator.
-/

noncomputable section
namespace WhiteBox
open Complexity Cryptography

variable {α α' : Type} {e : α → Tree} {e' : α' → Tree} {p : α → Params} {π π' : Power}

/-! ## Parameters and lookups -/

/-- `Params.IsEfficient`, in the form that the calculus uses. -/
structure PParams (e : α → Tree) (p : α → Params) : Prop where
  n : PTime e fun a => (p a).n
  L : PTime e fun a => (p a).L
  tableSize : PTime e fun a => 2 ^ (p a).a
  b : PTime e fun a => (p a).b
  n' : PTime e fun a => (p a).n'
  op : PTime (ext e fun a => Fin (p a).L × Str (p a).b × Str (p a).b) fun x =>
    (((p x.1).op x.2.1).combine x.2.2.1 x.2.2.2, ((p x.1).op x.2.1).undo x.2.2.1 x.2.2.2,
      ((p x.1).op x.2.1).solve x.2.2.1 x.2.2.2)

theorem Params.isEfficient_iff {p : ℕ → Params} : Params.IsEfficient p ↔ PParams enc p := by
  constructor
  · rintro ⟨sizes, op⟩
    have h := sizes.ptime
    exact ⟨h.fst, h.snd.fst, h.snd.snd.fst, h.snd.snd.snd.fst, h.snd.snd.snd.snd, efficient_iff.1 op⟩
  · exact fun h => ⟨(h.n.pair (h.L.pair (h.tableSize.pair (h.b.pair h.n')))).polyTime, efficient_iff.2 h.op⟩

attribute [ptime] PParams.n PParams.L PParams.b PParams.n'

namespace PParams
variable (h : PParams e p) {ℓ : ∀ a, Fin (p a).L} {y z : ∀ a, Str (p a).b} {x : ∀ a, Block (p a)} {T : ∀ a, Tables (p a)}
include h

theorem pull (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : PParams e' fun a => p (φ a) :=
  ⟨h.n.pull φ hφ, h.L.pull φ hφ, h.tableSize.pull φ hφ, h.b.pull φ hφ, h.n'.pull φ hφ,
    h.op.pull _ (hφ.ext_map fun a => Fin (p a).L × Str (p a).b × Str (p a).b)⟩

@[ptime] theorem a : PTime e fun a => (p a).a :=
  have := h.tableSize
  PTime.congr (f := fun a => Nat.log 2 (2 ^ (p a).a)) (by ptime) fun _ => (Nat.log_pow one_lt_two _).symm

@[ptime] theorem small : PBound e fun a => 2 ^ (p a).a := h.tableSize.pbound

@[ptime] theorem card : PBound e fun a => Nat.card (Fin (p a).a → F2) := h.small.of_le fun a => by simp

@[ptime] theorem keyLength : PTime e fun a => (p a).keyLength := by unfold Params.keyLength; ptime

theorem operation (hℓ : PTime e ℓ) (hy : PTime e y) (hz : PTime e z) : PTime e fun a =>
    (((p a).op (ℓ a)).combine (y a) (z a), ((p a).op (ℓ a)).undo (y a) (z a), ((p a).op (ℓ a)).solve (y a) (z a)) :=
  h.op.pull (fun a => ⟨a, ℓ a, y a, z a⟩) (PTree.self.node (hℓ.pair (hy.pair hz)))

@[ptime] theorem combine (hℓ : PTime e ℓ) (hy : PTime e y) (hz : PTime e z) :
    PTime e fun a => ((p a).op (ℓ a)).combine (y a) (z a) := (h.operation hℓ hy hz).fst

@[ptime] theorem undo (hℓ : PTime e ℓ) (hy : PTime e y) (hz : PTime e z) :
    PTime e fun a => ((p a).op (ℓ a)).undo (y a) (z a) := (h.operation hℓ hy hz).snd.fst

@[ptime] theorem solve (hℓ : PTime e ℓ) (hy : PTime e y) (hz : PTime e z) :
    PTime e fun a => ((p a).op (ℓ a)).solve (y a) (z a) := (h.operation hℓ hy hz).snd.snd

@[ptime] protected theorem entries {c : ∀ a, Addresses (p a)} (hT : PTime e T) (hc : PTime e c) :
    PTime e fun a => entries (T a) (c a) := by unfold entries; ptime

@[ptime] protected theorem constTables {s : ∀ a, Entries (p a)} (hs : PTime e s) : PTime e fun a => constTables (s a) := by
  unfold constTables; ptime

@[ptime] protected theorem addr (hx : PTime e x) : PTime e fun a => addr (x a) := by unfold addr; ptime

@[ptime] protected theorem word (hx : PTime e x) : PTime e fun a => word (x a) := by unfold word; ptime

@[ptime] protected theorem withWord (hx : PTime e x) (hy : PTime e y) : PTime e fun a => withWord (x a) (y a) := by
  unfold withWord; ptime

@[ptime] protected theorem lookup (hT : PTime e T) (hℓ : PTime e ℓ) (hx : PTime e x) :
    PTime e fun a => lookup (T a) (ℓ a) (x a) := by unfold lookup; ptime

@[ptime] protected theorem unlookup (hT : PTime e T) (hℓ : PTime e ℓ) (hx : PTime e x) :
    PTime e fun a => unlookup (T a) (ℓ a) (x a) := by unfold unlookup; ptime

@[ptime] protected theorem whiten {K : ∀ a, Str (p a).n'} (hK : PTime e K) (hx : PTime e x) :
    PTime e fun a => whiten (K a) (x a) := by unfold whiten; ptime

end PParams

/-! ## The rounds -/

/-- A loop over the rounds. -/
theorem Time.finRecurrence {X : α → Type} [∀ a, Coded (X a)] {n : α → ℕ} (σ : ∀ a, Fin (n a + 1) → X a)
    (F : ∀ a, Fin (n a) → X a → X a) {i : ∀ a, Fin (n a + 1)} (pos : ∀ a, 0 < n a)
    (step : ∀ a i, σ a i.succ = F a i (σ a i.castSucc)) (hX : Bounded e X) (hn : PTime e n) (hi : PTime e i)
    (start : Time e (fun a => σ a 0) π) (hF : Time (ext e fun a => Fin (n a) × X a) (fun x => F x.1 x.2.1 x.2.2) π) :
    Time e (fun a => σ a (i a)) π := by
  refine start.andThen ?_
  obtain ⟨c, same⟩ : ∃ c, c = fun a => ext e X ⟨a, σ a 0⟩ := ⟨_, rfl⟩
  have base : PTree c e := same ▸ PTree.self.fst
  have known : PTime c fun a => σ a 0 := same ▸ PTree.self.snd
  have hn : PTime c n := hn.pull id base
  have hF : Time (ext c fun a => Fin (n a) × X a) (fun x => F x.1 x.2.1 x.2.2) π :=
    hF.pull _ (PTree.ext_map (φ := id) base fun a => Fin (n a) × X a)
  rw [← same]
  refine (Time.recurrence (σ := fun a j => σ a ⟨min j (n a), by omega⟩) (fun a j => F a ⟨j % n a, Nat.mod_lt _ (pos a)⟩)
    (n := fun a => i a) (hX.pull id base) (fun a j hj => ?_) (hi.finVal.pull id base) (known.congr fun a => by simp)
    (by relative)).congr fun a => by simp [Nat.le_of_lt_succ (i a).2]
  have lt : j < n a := by have := (i a).2; omega
  simpa [Nat.mod_eq_of_lt lt, lt.le, Nat.succ_le_of_lt lt] using step a ⟨j, lt⟩

theorem PParams.state {P : ∀ a, Rounds (p a)} {T : ∀ a, Tables (p a)} {v : ∀ a, Block (p a)} {ℓ : ∀ a, Fin ((p a).L + 1)}
    (h : PParams e p) (hP : Time (ext e fun a => Fin ((p a).L + 1) × Block (p a)) (fun x => P x.1 x.2.1 x.2.2) π)
    (hT : PTime e T) (hv : PTime e v) (hℓ : PTime e ℓ) : Time e (fun a => WhiteBox.state (P a) (T a) (v a) (ℓ a)) π :=
  .finRecurrence (fun a => WhiteBox.state (P a) (T a) (v a)) (fun a ℓ x => P a ℓ.succ (lookup (T a) ℓ x))
    (fun a => (p a).positive.1) (fun _ _ => rfl) (by ptime) h.L hℓ (by simp only [state_zero]; relative) (by relative)

/-! ## Generators -/

/-- `Generator.IsEfficient`, in the form that the calculus uses. -/
structure PGenerator (e : α → Tree) {p : α → Params} (G : ∀ a, Generator (p a)) (π : Power) : Prop where
  params : PParams e p
  r₀ : PTime e fun a => (G a).r₀
  r₁ : PTime e fun a => (G a).r₁
  length : PTime e fun a => (G a).length
  timeKey : Time (ext e fun a => (G a).Coins) (fun x => (G x.1).key x.2) π
  timePub : Time (ext e fun a => (G a).Coins) (fun x => (G x.1).pub x.2) π
  timeRound : Time (ext e fun a => Str (G a).length × Fin ((p a).L + 1) × Block (p a))
    (fun x => (G x.1).round x.2.1 x.2.2.1 x.2.2.2) π
  timeInverse : Time (ext e fun a => Str (G a).length × Fin ((p a).L + 1) × Block (p a))
    (fun x => (G x.1).inverse x.2.1 x.2.2.1 x.2.2.2) π
  timeProgram : Time (ext e fun a => Str (G a).length × Block (p a)) (fun x => (G x.1).program x.2.1 x.2.2) π

theorem Generator.isEfficient_iff {s : Setting} {p : ℕ → Params} {G : ∀ t, Generator (p t)} :
    IsEfficient s G ↔ PGenerator enc G s.honest := by
  constructor
  · rintro ⟨params, sizes, key, pub, round, inverse, program⟩
    rw [Setting.deterministic_iff] at key pub round inverse program
    exact ⟨Params.isEfficient_iff.1 params, sizes.ptime.fst, sizes.ptime.snd.fst, sizes.ptime.snd.snd, key, pub,
      round, inverse, program⟩
  · intro h
    refine ⟨Params.isEfficient_iff.2 h.params, (h.r₀.pair (h.r₁.pair h.length)).polyTime, ?_, ?_, ?_, ?_, ?_⟩ <;>
      rw [Setting.deterministic_iff]
    exacts [h.timeKey, h.timePub, h.timeRound, h.timeInverse, h.timeProgram]

attribute [ptime] PGenerator.params PGenerator.r₀ PGenerator.r₁ PGenerator.length

namespace PGenerator
variable {G : ∀ a, Generator (p a)} (h : PGenerator e G π) {ρ : ∀ a, (G a).Coins} {W : ∀ a, Str (G a).length}
  {ℓ : ∀ a, Fin ((p a).L + 1)} {x : ∀ a, Block (p a)} {T : ∀ a, Tables (p a)}
include h

theorem pull (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : PGenerator e' (fun a => G (φ a)) π :=
  ⟨h.params.pull φ hφ, h.r₀.pull φ hφ, h.r₁.pull φ hφ, h.length.pull φ hφ,
    h.timeKey.pull _ (hφ.ext_map fun a => (G a).Coins), h.timePub.pull _ (hφ.ext_map fun a => (G a).Coins),
    h.timeRound.pull _ (hφ.ext_map fun a => Str (G a).length × Fin ((p a).L + 1) × Block (p a)),
    h.timeInverse.pull _ (hφ.ext_map fun a => Str (G a).length × Fin ((p a).L + 1) × Block (p a)),
    h.timeProgram.pull _ (hφ.ext_map fun a => Str (G a).length × Block (p a))⟩

theorem mono (le : π ≤ π') : PGenerator e G π' :=
  ⟨h.params, h.r₀, h.r₁, h.length, h.timeKey.mono le, h.timePub.mono le, h.timeRound.mono le, h.timeInverse.mono le,
    h.timeProgram.mono le⟩

@[ptime] theorem key (hρ : PTime e ρ) : Time e (fun a => (G a).key (ρ a)) π :=
  h.timeKey.pull (fun a => ⟨a, ρ a⟩) (PTree.self.node hρ)

@[ptime] theorem pub (hρ : PTime e ρ) : Time e (fun a => (G a).pub (ρ a)) π :=
  h.timePub.pull (fun a => ⟨a, ρ a⟩) (PTree.self.node hρ)

@[ptime] protected theorem round (hW : PTime e W) (hℓ : PTime e ℓ) (hx : PTime e x) :
    Time e (fun a => (G a).round (W a) (ℓ a) (x a)) π :=
  h.timeRound.pull (fun a => ⟨a, W a, ℓ a, x a⟩) (PTree.self.node (hW.pair (hℓ.pair hx)))

@[ptime] theorem inverse (hW : PTime e W) (hℓ : PTime e ℓ) (hx : PTime e x) :
    Time e (fun a => (G a).inverse (W a) (ℓ a) (x a)) π :=
  h.timeInverse.pull (fun a => ⟨a, W a, ℓ a, x a⟩) (PTree.self.node (hW.pair (hℓ.pair hx)))

@[ptime] theorem program (hW : PTime e W) (hx : PTime e x) : Time e (fun a => (G a).program (W a) (x a)) π :=
  h.timeProgram.pull (fun a => ⟨a, W a, x a⟩) (PTree.self.node (hW.pair hx))

@[ptime] protected theorem state (hW : PTime e W) (hT : PTime e T) (hx : PTime e x) (hℓ : PTime e ℓ) :
    Time e (fun a => state ((G a).round (W a)) (T a) (x a) (ℓ a)) π := h.params.state (by relative) hT hx hℓ

@[ptime] protected theorem accessPattern (hW : PTime e W) (hT : PTime e T) (hx : PTime e x) :
    Time e (fun a => accessPattern ((G a).round (W a)) (T a) (x a)) π := by unfold accessPattern; relative

end PGenerator

/-- An adversary can run the generator. -/
theorem Generator.IsEfficient.hostile {s : Setting} {p : ℕ → Params} {G : ∀ t, Generator (p t)} (h : IsEfficient s G) :
    PGenerator enc G s.hostile := (isEfficient_iff.1 h).mono s.honest_le

end WhiteBox
