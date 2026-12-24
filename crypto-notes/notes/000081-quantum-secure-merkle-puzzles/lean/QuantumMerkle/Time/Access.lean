import QuantumMerkle.Time.Quick

/-!
# Large values that are never written down

A table, a family of puzzles or a batch of queries is large, but each of its entries can be computed in polylogarithmic time
from what is in memory. Such a value is called *accessible*. Accessible values can be paired, indexed and collected in
arrays of any length without counting time. Time is spent only when one of them is printed, or sorted.
-/

noncomputable section
namespace QuantumMerkle.Time
open Complexity Complexity.WordRAM

/-- A value is made of numbers, and `probe x path` is the number at the end of a path of indices. -/
class Probe (β : Type) where
  probe : β → List ℕ → ℕ

open Probe

section
variable {β γ ι κ : Type} [Probe β] [Probe γ] [Scalar ι] [Scalar κ]

/-- A value that is looked at through `view`. -/
@[reducible] def Probe.comap {δ : Type} (view : δ → β) : Probe δ := ⟨fun x => probe (view x)⟩

instance : Probe ι := ⟨fun i _ => Scalar.toNat i⟩
instance : Probe (β × γ) := ⟨fun x path => if path.headD 0 = 0 then probe x.1 path.tail else probe x.2 path.tail⟩
instance : Probe (Option β) := ⟨fun o path => o.elim 0 fun x => probe x path + 1⟩
open Classical in
instance : Probe (ι → β) :=
  ⟨fun f path => if h : ∃ i : ι, Scalar.toNat i = path.headD 0 then probe (f h.choose) path.tail else 0⟩
instance : Probe (ι × κ → β) := .comap Function.curry

end

variable {Γ Γ' : Type} [Stored Γ] [Stored Γ'] {β γ δ ι κ : Γ → Type} [∀ a, Probe (β a)] [∀ a, Probe (γ a)]
  [∀ a, Stored (δ a)] [∀ a, Scalar (ι a)] [∀ a, Scalar (κ a)]

/-- Each number in `x a` can be computed from `a` in polylogarithmic time. -/
structure Accessible (x : ∀ a, β a) : Prop where
  probes : Quick fun z : Γ × List ℕ => probe (x z.1) z.2

namespace Accessible
variable {x x' : ∀ a, β a} {y : ∀ a, γ a} {i : ∀ a, ι a} {n : Γ → ℕ}

theorem congr (h : Accessible x) (eq : ∀ a, x' a = x a) : Accessible x' := (funext eq : x' = x) ▸ h

/-- The same numbers, seen as a value of another type. -/
theorem same (h : Accessible x) (eq : ∀ a, probe (y a) = probe (x a) := by exact fun _ => rfl) : Accessible y :=
  ⟨h.probes.congr fun z => congrFun (eq z.1) z.2⟩

private theorem along (h : Accessible x) {φ : Γ' → Γ} (path : Γ' → List ℕ) (hφ : Quick φ) (hpath : Quick path) :
    Quick fun a => probe (x (φ a)) (path a) := quick_comp h.probes (hφ.pair hpath)

theorem comp (h : Accessible x) {φ : Γ' → Γ} (hφ : Quick φ) : Accessible fun a => x (φ a) :=
  ⟨h.along _ (quick_comp hφ Fast.self.fst) Fast.self.snd⟩

theorem weaken (h : Accessible x) : Accessible fun z : Σ a, δ a => x z.1 := h.comp Fast.self.sigmaFst

theorem scalar (h : Quick i) : Accessible i := ⟨quick_comp h.toNat Fast.self.fst⟩

theorem quick (h : Accessible i) : Quick i := (h.along (fun _ => []) Fast.self .nil).ofToNat fun _ => rfl

theorem ite {p : Γ → Prop} [∀ a, Decidable (p a)] (hp : QuickDec p) (h : Accessible x) (h' : Accessible x') :
    Accessible fun a => if p a then x a else x' a :=
  ⟨(Fast.ite (hp.comp Fast.self.fst fun _ => le_rfl) h.probes h'.probes).congr fun z => by split_ifs <;> rfl⟩

/-! ## Pairs -/

theorem pair (h : Accessible x) (h' : Accessible y) : Accessible fun a => (x a, y a) :=
  ⟨Fast.ite (p := fun z : Γ × List ℕ => z.2.headD 0 = 0) (by fast) (h.along _ Fast.self.fst Fast.self.snd.tail)
    (h'.along _ Fast.self.fst Fast.self.snd.tail)⟩

theorem fst {x : ∀ a, β a × γ a} (h : Accessible x) : Accessible fun a => (x a).1 :=
  ⟨h.along (fun z : Γ × List ℕ => 0 :: z.2) Fast.self.fst (by fast)⟩

theorem snd {x : ∀ a, β a × γ a} (h : Accessible x) : Accessible fun a => (x a).2 :=
  ⟨h.along (fun z : Γ × List ℕ => 1 :: z.2) Fast.self.fst (by fast)⟩

/-! ## Options -/

theorem none : Accessible fun a => (Option.none : Option (β a)) := ⟨Fast.const 0⟩

theorem some (h : Accessible x) : Accessible fun a => Option.some (x a) := ⟨h.probes.addNat (.const 1)⟩

theorem eq_none {o : ∀ a, Option (β a)} (h : Accessible o) : QuickDec fun a => o a = Option.none :=
  (FastDec.eq (h.along (fun _ => []) Fast.self .nil) (.const 0)).congr fun a => by cases o a <;> simp [probe]

theorem getD {o : ∀ a, Option (β a)} (h : Accessible o) (hx : Accessible x) : Accessible fun a => (o a).getD (x a) :=
  ⟨(Fast.ite (.eq h.probes (.const 0)) hx.probes (h.probes.subNat (.const 1))).congr fun z => by
    cases o z.1 <;> simp [probe]⟩

theorem ofOption {o : ∀ a, Option (ι a)} (h : Quick o) : Accessible o :=
  ⟨(quick_comp h Fast.self.fst).optionElim (φ := fun _ i => Scalar.toNat i + 1) (.const 0) (by fast)⟩

/-! ## Arrays -/

theorem app {f : ∀ a, ι a → β a} (h : Accessible f) (hi : Quick i) : Accessible fun a => f a (i a) := by
  refine ⟨(h.along _ Fast.self.fst ((quick_comp hi.toNat Fast.self.fst).cons Fast.self.snd)).congr fun z => ?_⟩
  have found : ∃ j : ι z.1, Scalar.toNat j = Scalar.toNat (i z.1) := ⟨_, rfl⟩
  exact ((dite_eq_left found).trans (congrArg (fun j => probe (f z.1 j) z.2) (Scalar.injective found.choose_spec))).symm

/-- An array whose indices are numbered below `n`. -/
theorem lamOf {f : ∀ a, ι a → β a} (hn : Quick n) (range : ∀ a j, (∃ i : ι a, Scalar.toNat i = j) ↔ j < n a)
    (h : Accessible fun z : Σ a, ι a => f z.1 z.2) : Accessible f := by
  classical
  have head : Quick fun z : Γ × List ℕ => z.2.headD 0 := by fast
  refine ⟨Fast.dite ((FastDec.ltNat head (quick_comp hn Fast.self.fst)).congr fun z => range ..) ?_ (.const 0)⟩
  exact h.along (φ := fun z : {z : Γ × List ℕ // ∃ i : ι z.1, Scalar.toNat i = z.2.headD 0} => ⟨z.1.1, z.2.choose⟩) _
    (Fast.self.subtypeVal.fst.sigmaMk (δ := fun _ a => ι a) (head.restrict.ofToNat fun z => z.2.choose_spec))
    Fast.self.subtypeVal.snd.tail

theorem lam {f : ∀ a, Fin (n a) → β a} (hn : Quick n) (h : Accessible fun z : Σ a, Fin (n a) => f z.1 z.2) : Accessible f :=
  lamOf hn (fun _ j => ⟨fun ⟨i, eq⟩ => eq ▸ i.2, fun lt => ⟨⟨j, lt⟩, rfl⟩⟩) h

/-- The entry at the index of the innermost loop. -/
theorem entry {f : ∀ a, ι a → β a} (h : Accessible f) : Accessible fun z : Σ a, ι a => f z.1 z.2 := h.weaken.app Fast.var

theorem app₂ {f : ∀ a, ι a × κ a → β a} {i : ∀ a, ι a × κ a} (h : Accessible f) (hi : Accessible i) :
    Accessible fun a => f a (i a) :=
  ((h.same : Accessible fun a => Function.curry (f a)).app hi.fst.quick).app hi.snd.quick

/-- The index of a loop over pairs. -/
theorem position : Accessible fun z : Σ a, ι a × κ a => z.2 := (scalar quick_var.fst).pair (scalar quick_var.snd)

/-- An array of numbers that is in memory. -/
theorem ofArray {f : ∀ a, Fin (n a) → ι a} (hn : Quick n) (h : Quick f) : Accessible f :=
  lam hn (scalar (.app _ _ h.weaken .var))

/-- Short arrays can be compared. -/
theorem eq {f g : ∀ a, Fin (n a) → ι a} (hn : Few n) (hf : Accessible f) (hg : Accessible g) :
    QuickDec fun a => f a = g a :=
  (hn.any (p := fun a i => f a i ≠ g a i) (.ne hf.entry.quick hg.entry.quick)).not.congr fun _ => by simp [funext_iff]

/-- The rows of a matrix, one after another. -/
theorem flatten {m : Γ → ℕ} {f : ∀ a, Fin (m a) → Fin (n a) → β a} (hm : Quick m) (hn : Quick n) (h : Accessible f) :
    Accessible fun a (i : Fin (m a * n a)) => f a i.divNat i.modNat :=
  lam (hm.mulNat hn) ((h.weaken.app (Fast.var.finVal.divNat hn.weaken).finMk).app (Fast.var.finVal.modNat hn.weaken).finMk)

/-- An array, cut into rows. -/
theorem rows {m : Γ → ℕ} {f : ∀ a, Fin (m a * n a) → β a} (hm : Quick m) (hn : Quick n) (h : Accessible f) :
    Accessible fun a i j => f a (Fin.mkDivMod i j) :=
  lam hm (lam hn.weaken (h.weaken.weaken.app (by unfold Fin.mkDivMod; fast)))

end Accessible
end QuantumMerkle.Time
