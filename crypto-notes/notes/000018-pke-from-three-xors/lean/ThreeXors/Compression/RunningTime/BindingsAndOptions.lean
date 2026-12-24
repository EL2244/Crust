import ThreeXors.Compression.NoiseSpaces.StatesAndMoves
import ThreeXors.ThinTables.RunningTime.ComputingSetSystems
import Foundations.PolyTime.Calculus.Tagged

/-! # Bindings, prestates, options and helper tags as data

The objects of Definitions 24.31, 24.32 and 24.34 are represented as trees. The lemmas are the rules by which the tactic
`ptime` builds them, takes them apart and distinguishes their cases in polynomial time. -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors.Noise

open Pke.Keys Unif

section
variable {C : Codes} {A : Type} [C.IsCoded] [Coded A]

noncomputable instance : Coded (Binding A) :=
  .comap (fun x => (x.h, x.om, x.rest)) fun ⟨_, _, _⟩ ⟨_, _, _⟩ => by simp
noncomputable instance : Coded (Triple A) :=
  .comap (fun x => (x.O, x.F)) fun ⟨_, _⟩ ⟨_, _⟩ => by simp

/-- An option, represented as a tree. -/
noncomputable def Opt.code : Opt C A → Unif.Tree
  | .final φ => tagged 0 (enc φ)
  | .extra K => tagged 1 (enc K)
  | .helper η om lam k => tagged 2 (enc (η, om, lam, k))
noncomputable instance : Coded (Opt C A) :=
  ⟨Opt.code, fun x y => by cases x <;> cases y <;> simp [Opt.code, enc_injective.eq_iff]⟩

/-- A helper tag, represented as a tree. -/
noncomputable def HTag.code : HTag C A → Unif.Tree
  | .none => tagged 0 .nil
  | .final φ => tagged 1 (enc φ)
  | .coarse η lam k => tagged 2 (enc (η, lam, k))
  | .half s k lam k' => tagged 3 (enc (s, k, lam, k'))
noncomputable instance : Coded (HTag C A) :=
  ⟨HTag.code, fun x y => by cases x <;> cases y <;> simp [HTag.code, enc_injective.eq_iff]⟩
noncomputable instance : Coded Form := .ofFinite Form

end

variable {α : Type} {e : α → Unif.Tree} {A β : α → Type} {C : α → Codes} [∀ a, (C a).IsCoded] [∀ a, Coded (A a)]
  [∀ a, Coded (β a)] {F : ∀ a, Binding (A a)} {Y : ∀ a, Triple (A a)}

@[ptime] theorem Binding.ptime_h (h : PTime e F) : PTime e fun a => (F a).h := PTree.fst h
@[ptime] theorem Binding.ptime_om (h : PTime e F) : PTime e fun a => (F a).om := (PTree.snd h).fst
@[ptime] theorem Binding.ptime_rest (h : PTime e F) : PTime e fun a => (F a).rest := (PTree.snd h).snd
@[ptime] theorem Binding.ptime_mk {x0 : α → Helper} {x1 : ∀ a, ZTerm (A a)} {x2 : ∀ a, Finset (A a)} (h0 : PTime e x0)
    (h1 : PTime e x1) (h2 : PTime e x2) :
    PTime e fun a => (⟨x0 a, x1 a, x2 a⟩ : Binding (A a)) := h0.pair (h1.pair h2)
@[ptime] theorem Triple.ptime_O (h : PTime e Y) : PTime e fun a => (Y a).O := PTree.fst h
@[ptime] theorem Triple.ptime_F (h : PTime e Y) : PTime e fun a => (Y a).F := PTree.snd h
@[ptime] theorem Triple.ptime_mk {x0 : ∀ a, ZTerm (A a)} {x1 : ∀ a, Bool → Option (Binding (A a))} (h0 : PTime e x0)
    (h1 : PTime e x1) :
    PTime e fun a => (⟨x0 a, x1 a⟩ : Triple (A a)) := h0.pair h1
@[ptime] theorem Triple.ptime_plain {t : ∀ a, ZTerm (A a)} (h : PTime e t) : PTime e fun a => Triple.plain (t a) := by
  unfold Triple.plain
  ptime
@[ptime] theorem Binding.ptime_cut [∀ a, DecidableEq (A a)] {W : ∀ a, WindowPair (A a)} (hW : PTime e W)
    (h : PTime e F) : PTime e fun a => (F a).cut (W a) := by
  unfold Binding.cut
  ptime

@[ptime] theorem Opt.ptime_final {φ : ∀ a, A a} (h0 : PTime e φ) :
    PTime e fun a => (.final (φ a) : Opt (C a) (A a)) := .tagged 0 h0
@[ptime] theorem Opt.ptime_extra {K : ∀ a, Finset (A a)} (h0 : PTime e K) :
    PTime e fun a => (.extra (K a) : Opt (C a) (A a)) := .tagged 1 h0
@[ptime] theorem Opt.ptime_helper {η : α → Helper} {om : ∀ a, ZTerm (A a)} {lam : ∀ a, Finset (A a)}
    {k : ∀ a, (C a).Chunk} (h0 : PTime e η) (h1 : PTime e om) (h2 : PTime e lam) (h3 : PTime e k) :
    PTime e fun a => (.helper (η a) (om a) (lam a) (k a) : Opt (C a) (A a)) :=
  .tagged 2 (h0.pair (h1.pair (h2.pair h3)))

/-- A function of an option is computed in polynomial time if it is so in each of the three cases. -/
theorem Opt.ptimeCases {y : ∀ a, Opt (C a) (A a)} {f : ∀ a, Opt (C a) (A a) → β a} (hy : PTime e y)
    (h0 : PTime (sub (ext e fun a => A a) fun p => y p.1 = .final p.2) fun p => f p.1.1 (.final p.1.2))
    (h1 : PTime (sub (ext e fun a => Finset (A a)) fun p => y p.1 = .extra p.2) fun p => f p.1.1 (.extra p.1.2))
    (h2 : PTime (sub (ext e fun a => Helper × ZTerm (A a) × Finset (A a) × (C a).Chunk)
      fun p => y p.1 = .helper p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      fun p => f p.1.1 (.helper p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2)) :
    PTime e fun a => f a (y a) :=
  PFrom.all (.step hy h0 (by tags) <| .step hy h1 (by tags) <| .step hy h2 (by tags) <|
    .stop (by tags)) (by tags)

@[ptime] theorem HTag.ptime_none : PTime e fun a => (.none : HTag (C a) (A a)) := PTree.const _
@[ptime] theorem HTag.ptime_final {φ : ∀ a, A a} (h0 : PTime e φ) :
    PTime e fun a => (.final (φ a) : HTag (C a) (A a)) := .tagged 1 h0
@[ptime] theorem HTag.ptime_coarse {η : α → Helper} {lam : ∀ a, Finset (A a)} {k : ∀ a, (C a).Chunk} (h0 : PTime e η)
    (h1 : PTime e lam) (h2 : PTime e k) :
    PTime e fun a => (.coarse (η a) (lam a) (k a) : HTag (C a) (A a)) := .tagged 2 (h0.pair (h1.pair h2))
@[ptime] theorem HTag.ptime_half {s : α → Bool} {k : ∀ a, (C a).Chunk} {lam : ∀ a, Finset (A a)}
    {k' : ∀ a, (C a).Chunk} (h0 : PTime e s) (h1 : PTime e k) (h2 : PTime e lam) (h3 : PTime e k') :
    PTime e fun a => (.half (s a) (k a) (lam a) (k' a) : HTag (C a) (A a)) := .tagged 3 (h0.pair (h1.pair (h2.pair h3)))

/-- A function of a helper tag is computed in polynomial time if it is so in each of the four cases. -/
theorem HTag.ptimeCases {y : ∀ a, HTag (C a) (A a)} {f : ∀ a, HTag (C a) (A a) → β a} (hy : PTime e y)
    (h0 : PTime (sub e fun a => y a = .none) fun p => f p.1 .none)
    (h1 : PTime (sub (ext e fun a => A a) fun p => y p.1 = .final p.2) fun p => f p.1.1 (.final p.1.2))
    (h2 : PTime (sub (ext e fun a => Helper × Finset (A a) × (C a).Chunk)
      fun p => y p.1 = .coarse p.2.1 p.2.2.1 p.2.2.2) fun p => f p.1.1 (.coarse p.1.2.1 p.1.2.2.1 p.1.2.2.2))
    (h3 : PTime (sub (ext e fun a => Bool × (C a).Chunk × Finset (A a) × (C a).Chunk)
      fun p => y p.1 = .half p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      fun p => f p.1.1 (.half p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2)) :
    PTime e fun a => f a (y a) :=
  PFrom.all (.step₀ hy h0 (by tags) <| .step hy h1 (by tags) <| .step hy h2 (by tags) <|
    .step hy h3 (by tags) <| .stop (by tags)) (by tags)
@[ptime] theorem HTag.ptime_form {t : ∀ a, HTag (C a) (A a)} (h : PTime e t) : PTime e fun a => (t a).form :=
  HTag.ptimeCases (f := fun _ => HTag.form) h (.const Form.none) (.const Form.final) (.const Form.coarse)
    (.app (fun _ => Form.half) _ (.const _) (by ptime))

end Pke.IndependentFactors.Noise
