import Shared.Complexity.Classes.OracleClasses
import Shared.Cryptography.Efficient
import WhiteBox.Definitions.Settings

/-!
# Polynomial time with a choice of oracles

To prove each theorem once for all settings, we describe what an algorithm may use by a `Power`, which is a set of oracles.
For circuits these are the oracles that hold advice. `Time` and `Sample` are the shared library's `PTime` and `PSample` for
an algorithm that has one oracle of the set.
-/

noncomputable section
namespace WhiteBox
open Complexity Cryptography

variable {α α' : Type} {e : α → Tree} {e' : α' → Tree} {X Y ι : α → Type} [∀ a, Coded (X a)] [∀ a, Coded (Y a)]
  [∀ a, Coded (ι a)]

/-- The oracle `O` can be computed in polynomial time with the oracle `O'`. -/
def Oracle.ReducesTo (O O' : Oracle) : Prop := OTime enc O fun _ => O'

theorem Oracle.reducesTo_of_ptime {O O' : Oracle} (φ : BitString → BitString) (hφ : PTime enc φ)
    (same : ∀ z, O z = O' (φ z)) : O.ReducesTo O' := (OTime.ask (O := fun _ => O') hφ).congr same

theorem Oracle.ReducesTo.refl (O : Oracle) : O.ReducesTo O := reducesTo_of_ptime (fun z => z) PTime.self fun _ => rfl

instance : Std.Refl Oracle.ReducesTo := ⟨.refl⟩

theorem Oracle.ReducesTo.oTime {O O' : Oracle} (h : O.ReducesTo O') {f : ∀ a, X a} (hf : OTime e f fun _ => O) :
    OTime e f fun _ => O' :=
  hf.trans (OTime.pull h (fun x : Σ _ : α, BitString => x.2) (PTime.var (ι := fun _ => BitString)))

/-- A set of oracles, any two of which can be computed from a third. -/
structure Power where
  oracles : Set Oracle
  nonempty : oracles.Nonempty
  directed : DirectedOn Oracle.ReducesTo oracles

/-- Access to one oracle. -/
def Power.of (O : Oracle) : Power := ⟨{O}, Set.singleton_nonempty O, directedOn_singleton O⟩

instance : LE Power := ⟨fun π π' => ∀ O ∈ π.oracles, ∃ O' ∈ π'.oracles, O.ReducesTo O'⟩

variable {π π' : Power}

/-! ## Deterministic algorithms -/

/-- Given the code `e a`, the value `f a` is computed in polynomial time with the power `π`. -/
def Time (e : α → Tree) {X : α → Type} [∀ a, Coded (X a)] (f : ∀ a, X a) (π : Power) : Prop :=
  ∃ O ∈ π.oracles, OTime e f fun _ => O

namespace Time
variable {f f' : ∀ a, X a} {g : ∀ a, Y a}

theorem of_ptime (h : PTime e f) : Time e f π := let ⟨O, hO⟩ := π.nonempty; ⟨O, hO, h.oTime⟩

theorem of_iff {O : Oracle} : Time e f (.of O) ↔ OTime e f fun _ => O :=
  ⟨by rintro ⟨_, rfl, h⟩; exact h, fun h => ⟨O, rfl, h⟩⟩

/-- One query. -/
theorem ask (O : Oracle) {z : α → BitString} (h : PTime e z) : Time e (fun a => O (z a)) (.of O) :=
  of_iff.2 (OTime.ask (O := fun _ => O) h)

theorem congr (h : Time e f π) (same : ∀ a, f' a = f a) : Time e f' π := (funext same : f' = f) ▸ h

theorem mono (h : Time e f π) (le : π ≤ π') : Time e f π' :=
  let ⟨O, hO, h⟩ := h
  let ⟨O', hO', reduces⟩ := le O hO
  ⟨O', hO', reduces.oTime h⟩

theorem size (h : Time e f π) : PSize e f := let ⟨_, _, h⟩ := h; h.size

theorem pull (h : Time e f π) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : Time e' (fun a => f (φ a)) π :=
  let ⟨O, hO, h⟩ := h
  ⟨O, hO, h.pull φ hφ⟩

/-- Compute `f a` first, and then `g a` from the parameters together with `f a`. -/
theorem andThen (hf : Time e f π) (hg : Time (fun a => ext e X ⟨a, f a⟩) g π) : Time e g π := by
  obtain ⟨O₁, h₁, hf⟩ := hf
  obtain ⟨O₂, h₂, hg⟩ := hg
  obtain ⟨O, hO, r₁, r₂⟩ := π.directed O₁ h₁ O₂ h₂
  exact ⟨O, hO, (r₁.oTime hf).andThen (r₂.oTime hg)⟩

/-- A computed value is given a name. -/
theorem name (x : ∀ a, X a) (F : ∀ a, X a → Y a) (hx : Time e x π) (hF : Time (ext e X) (fun p => F p.1 p.2) π) :
    Time e (fun a => F a (x a)) π := hx.andThen (hF.pull (fun a => ⟨a, x a⟩) .self)

theorem pair (hf : Time e f π) (hg : Time e g π) : Time e (fun a => (f a, g a)) π :=
  name f (fun a x => (x, g a)) hf
    (name (fun p : Σ a, X a => g p.1) (fun p y => (p.2, y)) (hg.pull _ ptree_ext) (of_ptime (by ptime)))

theorem listMap {F : ∀ a, X a → Y a} {l : ∀ a, List (X a)} (hl : PTime e l) (hF : Time (ext e X) (fun p => F p.1 p.2) π) :
    Time e (fun a => (l a).map (F a)) π :=
  let ⟨O, hO, hF⟩ := hF
  ⟨O, hO, OTime.map hl hF⟩

/-- A table is computed entry by entry. -/
theorem lam [∀ a, Finite (ι a)] (F : ∀ a, ι a → X a) (hι : Listed e ι) (hF : Time (ext e ι) (fun p => F p.1 p.2) π) :
    Time e F π := by
  have graph : Time e (fun a => (allOf (ι a)).map fun i => (⟨i, F a i⟩ : Σ _ : ι a, X a)) π :=
    listMap (F := fun a i => (⟨i, F a i⟩ : Σ _ : ι a, X a)) (PTime.allOf hι) ((of_ptime PTime.var).pair hF)
  exact graph

/-- A loop whose state stays short. -/
theorem recurrence {σ : ∀ a, ℕ → X a} (F : ∀ a, ℕ → X a → X a) {n : α → ℕ} (hX : Bounded e X)
    (step : ∀ a, ∀ i < n a, σ a (i + 1) = F a i (σ a i)) (hn : PTime e n) (start : PTime e fun a => σ a 0)
    (hF : Time (ext (ext e fun _ => ℕ) fun p => X p.1) (fun p => F p.1.1 p.1.2 p.2) π) : Time e (fun a => σ a (n a)) π :=
  let ⟨O, hO, hF⟩ := hF
  let ⟨_, hb, small⟩ := hX
  ⟨O, hO, OTime.recurrence_of_small F step hn start hF hb fun a _ _ => small a _⟩

theorem iterate (F : ∀ a, X a → X a) {n : α → ℕ} (hX : Bounded e X) (hF : Time (ext e X) (fun p => F p.1 p.2) π)
    (hn : PTime e n) (hf : PTime e f) : Time e (fun a => (F a)^[n a] (f a)) π :=
  let ⟨O, hO, hF⟩ := hF
  ⟨O, hO, OTime.iterate hX hF hn hf⟩

theorem encode_iff : Time e (fun a => encode (f a)) π ↔ Time e f π :=
  ⟨fun h => h.andThen (of_ptime (.of_encode PTree.self.snd)),
    fun h => name f (fun _ x => encode x) h (of_ptime PTime.var.encode)⟩

end Time

/-! ## Randomized algorithms -/

/-- Given the code `e a`, one can draw exactly from `μ a` in polynomial time with the power `π`. -/
def Sample (e : α → Tree) {X : α → Type} [∀ a, Coded (X a)] (μ : ∀ a, Law (X a)) (π : Power) : Prop :=
  ∃ (r : α → ℕ) (g : ∀ a, Str (r a) → X a),
    PTime e r ∧ Time (ext e fun a => Str (r a)) (fun p => g p.1 p.2) π ∧ ∀ a, μ a = law (g a)

namespace Sample
variable {μ μ' : ∀ a, Law (X a)} {ν : ∀ a, Law (Y a)}

theorem of_psample (h : PSample e μ) : Sample e μ π := let ⟨r, g, hr, hg, same⟩ := h; ⟨r, g, hr, .of_ptime hg, same⟩

theorem congr (h : Sample e μ π) (same : ∀ a, μ' a = μ a) : Sample e μ' π := (funext same : μ' = μ) ▸ h

theorem mono (h : Sample e μ π) (le : π ≤ π') : Sample e μ π' := let ⟨r, g, hr, hg, same⟩ := h; ⟨r, g, hr, hg.mono le, same⟩

theorem pull (h : Sample e μ π) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : Sample e' (fun a => μ (φ a)) π :=
  let ⟨r, g, hr, hg, same⟩ := h
  ⟨fun a => r (φ a), fun a => g (φ a), hr.pull φ hφ, hg.pull _ (hφ.ext_map fun a => Str (r a)), fun a => same (φ a)⟩

@[ptime] protected theorem pure {x : ∀ a, X a} (h : Time e x π) : Sample e (fun a => Law.pure (x a)) π :=
  ⟨fun _ => 0, fun a _ => x a, .const 0, h.pull _ ptree_ext, fun _ => (law_const _).symm⟩

@[ptime] theorem map {f : ∀ a, X a → Y a} (h : Sample e μ π) (hf : Time (ext e X) (fun p => f p.1 p.2) π) :
    Sample e (fun a => (μ a).map (f a)) π :=
  let ⟨r, g, hr, hg, same⟩ := h
  ⟨r, fun a ρ => f a (g a ρ), hr,
    .name (fun p : Σ a, Str (r a) => g p.1 p.2) (fun p => f p.1) hg (hf.pull _ (ptree_ext.ext_map X)),
    fun a => congrArg (·.map (f a)) (same a)⟩

section
variable [∀ a, Bits (X a)] [∀ a, Coded (Idx (X a))] [∀ a, AddCommGroup (X a)] [∀ a, LinearBits (X a)] [∀ a, Finite (X a)]

@[ptime] protected theorem unif (h : PSpace e X) : Sample e (fun a => unif (X a)) π := of_psample (.unif h)

@[ptime] protected theorem law {f : ∀ a, X a → Y a} (h : PSpace e X) (hf : Time (ext e X) (fun p => f p.1 p.2) π) :
    Sample e (fun a => law (f a)) π := (Sample.unif h).map hf

end

/-- Over inputs of polynomial length, the number of coins need not depend on the input. -/
theorem common {f : ∀ a, X a → Law (Y a)} (h : Sample (ext e X) (fun p => f p.1 p.2) π) (hX : Bounded e X) :
    ∃ (r : α → ℕ) (g : ∀ a, X a → Str (r a) → Y a), PTime e r ∧
      Time (ext (ext e X) fun p => Str (r p.1)) (fun q => g q.1.1 q.1.2 q.2) π ∧ ∀ a x, f a x = law (g a x) := by
  obtain ⟨r, g, hr, hg, same⟩ := h
  obtain ⟨b, hb, le⟩ := hr.pbound.exists_forall_le hX
  obtain ⟨N, hN, le'⟩ := hb.exists_ptime
  have fits (p : Σ a, X a) : r p ≤ N p.1 := (le p).trans (le' _)
  refine ⟨N, fun a x ρ => g ⟨a, x⟩ fun i => ρ (Fin.castLE (fits ⟨a, x⟩) i), hN, ?_,
    fun a x => (same ⟨a, x⟩).trans (law_comp (law_coordinates (Fin.castLE_injective _)) _).symm⟩
  have cut : PTime (ext (ext e X) fun p => Str (N p.1)) fun q (i : Fin (r q.1)) => q.2 (Fin.castLE (fits q.1) i) := by ptime
  exact hg.pull (fun q : Σ p : Σ a, X a, Str (N p.1) => ⟨q.1, fun i => q.2 (Fin.castLE (fits q.1) i)⟩) (ptree_ext.node cut)

@[ptime] protected theorem bind {f : ∀ a, X a → Law (Y a)} (h : Sample e μ π)
    (hf : Sample (ext e X) (fun p => f p.1 p.2) π) : Sample e (fun a => (μ a).bind (f a)) π := by
  obtain ⟨r, g, hr, hg, same⟩ := h
  -- The first sample is short, so one number of coins is enough for the second, whatever the oracle answers.
  let Short (a : α) := {x : X a // ∃ ρ, g a ρ = x}
  obtain ⟨b, hb, le⟩ := PBound.exists_forall_le hg.size (by ptime)
  obtain ⟨r', g', hr', hg', same'⟩ := common (e := e) (X := Short) (f := fun a x => f a x.1)
    (hf.pull (fun p : Σ a, Short a => ⟨p.1, p.2.1⟩) .self) ⟨b, hb, by rintro a ⟨_, ρ, rfl⟩; exact le ⟨a, ρ⟩⟩
  let first (p : Σ a, Str (r a) × Str (r' a)) : Short p.1 := ⟨g p.1 p.2.1, _, rfl⟩
  have hfirst : Time (ext e fun a => Str (r a) × Str (r' a)) first π :=
    hg.pull (fun p : Σ a, Str (r a) × Str (r' a) => ⟨p.1, p.2.1⟩) (PTree.self.fst.node PTree.self.snd.fst)
  refine (Sample.law (e := e) (f := fun a (ρ : Str (r a) × Str (r' a)) => g' a (first ⟨a, ρ⟩) ρ.2) (by ptime)
    (.name first (fun p x => g' p.1 x p.2.2) hfirst
      (hg'.pull (fun q : Σ p : Σ a, Str (r a) × Str (r' a), Short p.1 => ⟨⟨q.1.1, q.2⟩, q.1.2.2⟩)
        ((PTree.self.fst.fst.node PTree.self.snd).node PTree.self.fst.snd.snd)))).congr fun a => ?_
  rw [same, law_bind, law_prod]
  exact Law.bind_congr _ fun ρ => same' a ⟨g a ρ, ρ, rfl⟩

/-- A computed value is given a name. -/
theorem name (x : ∀ a, X a) (F : ∀ a, X a → Law (Y a)) (hx : Time e x π) (hF : Sample (ext e X) (fun p => F p.1 p.2) π) :
    Sample e (fun a => F a (x a)) π := (Sample.pure hx).bind hF

@[ptime] theorem prod (h : Sample e μ π) (h' : Sample e ν π) : Sample e (fun a => (μ a).prod (ν a)) π :=
  h.bind (f := fun a x => (ν a).map fun y => (x, y))
    ((h'.pull _ ptree_ext).map (f := fun p y => (p.2, y)) (.of_ptime (PTime.var.weaken.pair .var)))

@[ptime] theorem pi [∀ a, Finite (ι a)] {f : ∀ a, ι a → Law (X a)} (hι : Listed e ι)
    (h : Sample (ext e ι) (fun p => f p.1 p.2) π) : Sample e (fun a => Law.pi (f a)) π := by
  obtain ⟨r, g, hr, hg, same⟩ := h.common hι.bounded
  have coins : PTime (ext (ext e fun a => ι a → Str (r a)) fun p => ι p.1) fun q => q.1.2 q.2 := by ptime
  refine (Sample.law (e := e) (f := fun a (ρ : ι a → Str (r a)) i => g a i (ρ i)) (by ptime)
    (.lam _ (hι.pull _ ptree_ext) (hg.pull (fun q : Σ p : Σ a, ι a → Str (r a), ι p.1 => ⟨⟨q.1.1, q.2⟩, q.1.2 q.2⟩)
      ((PTree.self.fst.fst.node PTree.self.snd).node coins)))).congr fun a => ?_
  rw [law_pi_eq_pi (g a), funext (same a)]

@[ptime] theorem iid [∀ a, Finite (ι a)] (h : Sample e μ π) (hι : Listed e ι) : Sample e (fun a => (μ a).iid (ι a)) π :=
  pi (f := fun a _ => μ a) hι (h.pull _ ptree_ext)

@[ptime] protected theorem ite {c : α → Prop} [∀ a, Decidable (c a)] (hc : PDec e c) (h : Sample e μ π)
    (h' : Sample e μ' π) : Sample e (fun a => if c a then μ a else μ' a) π := by
  refine ((h.prod h').map (f := fun a p => if c a then p.1 else p.2) (.of_ptime (by ptime))).congr fun a => ?_
  split_ifs
  exacts [(Law.prod_map_fst _ _).symm, (Law.prod_map_snd _ _).symm]

end Sample
end WhiteBox
