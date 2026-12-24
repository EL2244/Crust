import ThreeXors.PublicKeys.Encryption.RunningTimeFromEncapsulation
import ThreeXors.PublicKeys.KeyEncapsulation.ChainOfPrograms
import ThreeXors.PublicKeys.PathHiding.PolynomialTimeTreePrograms
import Foundations.PolyTime.Bits.Resize

/-! # The running time of the chain

If the generators, encodings and simulators are computable in polynomial time, then so are the programs Start (`head`)
and Step (`link`) and the key encapsulation (`Parts.Computed.kem`). The reductions in its proof of security then have
circuits of polynomial size (`Parts.Computed.exists_small`). -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 4096

namespace Pke.Path

open Unif

universe u

variable {α : Type u} {e : α → Unif.Tree} {n ρ s : α → ℕ} {Ks R₀ E₀ R₁ E₁ : α → Type}

/-! ## Operations on names and tags -/

section Names
variable {β γ : α → Type} [∀ a, Coded (β a)] [∀ a, Coded (γ a)] {r : α → ℕ}

/-- A right fold with values in a bounded type is computable in polynomial time, given that the list,
the initial value and the step function are. -/
@[ptime] theorem ptime_foldr {f : ∀ a, β a → γ a → γ a} {x : ∀ a, γ a} {l : ∀ a, List (β a)}
    (hγ : Bounded e γ) (hl : PTime e l) (hx : PTime e x)
    (hf : PTime (ext (ext e γ) fun p => β p.1) fun p => f p.1.1 p.2 p.1.2) : PTime e fun a => (l a).foldr (f a) (x a) :=
  (PTime.foldl (f := fun a y b => f a b y) hγ hl.reverse hx hf).congr fun _ => List.foldl_reverse.symm

@[ptime] theorem ptime_flat {m : ∀ a, Blocks (r a) (s a)} (hs : PTime e s) (hm : PTime e m) :
    PTime e fun a => flat (m a) :=
  have hr := PTime.of_listed_fin hm.listed
  .linearApply (by ptime) (by ptime) (.blocks_symm hr hs) hm

theorem ptime_blocks {z : ∀ a, V (r a * s a)} (hr : PTime e r) (hs : PTime e s) (hz : PTime e z) :
    PTime e fun a => blocks (r a) (s a) (z a) :=
  .linearApply (by ptime) (by ptime) (.blocks hr hs) hz

@[ptime] theorem ptime_block {b : α → F2} (hs : PTime e s) (hb : PTime e b) :
    PTime e fun a => block (s a) (b a) := by
  unfold block
  ptime

@[ptime] theorem ptime_name {z y : ∀ a, Blocks (r a) (s a)} {i : ∀ a, Fin (r a + 1)} (hz : PTime e z)
    (hy : PTime e y) (hi : PTime e i) : PTime e fun a => name (z a) (y a) (i a) := by
  have := PTime.of_listed_fin hz.listed
  unfold name
  ptime

variable [∀ a, Coded (Ks a)] {y : ∀ a, Blocks (ρ a + 1) (s a)} {t : ∀ a, Tag (ρ a) (s a) (Ks a)}

@[ptime] theorem ptime_pack {v : ∀ a, V (s a)} (hρ : PTime e ρ) (hv : PTime e v) (ht : PTime e t) :
    PTime e fun a => pack (v a) (t a) := by
  unfold pack Fin.init
  ptime

@[ptime] theorem ptime_unpack (hs : PTime e s) (ht : PTime e t) : PTime e fun a => unpack (t a) := by
  unfold unpack
  ptime

variable (hρ : PTime e ρ) (hs : PTime e s)
include hρ hs

@[ptime] theorem ptime_complete
    {φ : ∀ a, Fin (ρ a + 2) → Blocks (ρ a + 1) (s a) → Tag (ρ a) (s a) (Ks a) × V (s a)} {j : α → ℕ}
    {z : ∀ a, Blocks (ρ a + 1) (s a)}
    (hφ : PTime (ext (ext e fun a => Fin (ρ a + 2)) fun p => Blocks (ρ p.1 + 1) (s p.1)) fun p => φ p.1.1 p.1.2 p.2)
    (hj : PTime e j) (hz : PTime e z) (hy : PTime e y) : PTime e fun a => complete (φ a) (j a) (z a) (y a) := by
  unfold complete
  ptime

variable [∀ a, AddCommGroup (Ks a)] (hK : PAdd e Ks)
include hK

/-- Masked strings are computed in polynomial time from two keys and a name, for any polynomial-time keyed function
`f`. -/
theorem ptime_post {f : ∀ a, β a → Blocks (ρ a + 1) (s a) → Tag (ρ a) (s a) (Ks a) × V (s a)}
    (hf : PTime (ext e fun a => β a × Blocks (ρ a + 1) (s a)) fun p => f p.1 p.2.1 p.2.2) :
    PTime (ext e fun a => β a × β a × Blocks (ρ a + 1) (s a)) fun p =>
      post (f p.1 p.2.1) (f p.1 p.2.2.1) p.2.2.2 := by
  unfold post
  ptime

@[ptime] theorem ptime_explain {u : ∀ a, Fin (ρ a + 1) → Tag (ρ a) (s a) (Ks a)} (hu : PTime e u)
    (hy : PTime e y) (ht : PTime e t) : PTime e fun a => explain (u a) (y a) (t a) := by
  have := hK.bounded
  unfold explain
  ptime

end Names

/-! ## Programs -/

variable [∀ a, Bits (Ks a)] [∀ a, Coded (Ks a)] [∀ a, Coded (Idx (Ks a))]
  [∀ a, AddCommGroup (Ks a)] [∀ a, LinearBits (Ks a)]

/-- The lengths and the three generators are computable in polynomial time. -/
structure Generators.Computed (e : α → Unif.Tree) (G : ∀ a, Generators (n a) (ρ a) (s a) (Ks a)) : Prop where
  seed : PTime e n
  rounds : PTime e ρ
  width : PTime e s
  session : PSpace e Ks
  double : PTime (ext e fun a => V (n a)) fun p => (G p.1).double p.2
  leaf : PTime (ext e fun a => V (n a)) fun p => (G p.1).leaf p.2
  long : PTime (ext e fun a => V (n a)) fun p => (G p.1).long p.2

section
variable {G : ∀ a, Generators (n a) (ρ a) (s a) (Ks a)} (h : Generators.Computed e G)
include h

omit [∀ a, AddCommGroup (Ks a)] [∀ a, LinearBits (Ks a)]

/-- Polynomial time is preserved by a change of the index `φ` that takes polynomial time. -/
theorem Generators.Computed.pull {α' : Type u} {e' : α' → Unif.Tree} (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    Generators.Computed e' fun a => G (φ a) :=
  ⟨h.seed.pull φ hφ, h.rounds.pull φ hφ, h.width.pull φ hφ, h.session.pull φ hφ, h.double.pull _ (hφ.ext_map _),
    h.leaf.pull _ (hφ.ext_map _), h.long.pull _ (hφ.ext_map _)⟩

/-- The two maps of the tree of a key take polynomial time. -/
theorem Generators.Computed.tree : Program.Computed e fun a => (G a).tree := by
  cases h
  unfold Generators.tree
  constructor <;> ptime

theorem Generators.Computed.seeds : Program.Computed e fun a => (G a).seeds :=
  ⟨h.tree.next, .var⟩

private theorem Generators.Computed.prf :
    PTime (ext e fun a => V (n a) × Blocks (ρ a + 1) (s a)) fun p => (G p.1).prf p.2.1 p.2.2 := by
  have ⟨_, _, _, _, _, _, _⟩ := h
  have := h.tree.value (d := fun a => (ρ a + 1) * s a) (by ptime) (by ptime)
  unfold Generators.prf
  ptime

private theorem Generators.Computed.linkRoot :
    PTime (ext e fun a => V (n a) × V (n a)) fun p => (G p.1).linkRoot p.2.1 p.2.2 := by
  have := h.tree.node (Bounded.pi (.fin h.seed) (.const F2))
  cases h
  unfold Generators.linkRoot
  ptime

variable [∀ a, AddCommGroup (Ks a)] [∀ a, LinearBits (Ks a)]

private theorem Generators.Computed.pay :
    PTime (ext e fun a => Payload (n a) (ρ a) (s a) (Ks a) × Blocks (ρ a + 1) (s a)) fun p =>
      (G p.1).pay p.2.1 p.2.2 := by
  have := ptime_post (f := fun a => (G a).prf) h.rounds h.width h.session.pAdd h.prf
  have := h.session.pAdd
  cases h
  unfold Generators.pay
  ptime

/-- The two maps of Start take polynomial time. -/
theorem Generators.Computed.head : Program.Computed e fun a => (G a).head := by
  have := h.pay
  have := h.session.pAdd
  cases h
  unfold Generators.head
  constructor <;> ptime [ptime_blocks]

/-- The two maps of Step take polynomial time. -/
theorem Generators.Computed.link : Program.Computed e fun a => (G a).link := by
  have := h.tree.value (Bounded.pi (.fin h.seed) (.const F2)) h.width
  have := h.session.pAdd
  cases h
  unfold Generators.link
  constructor <;> ptime

end

@[ptime] theorem ptime_start {x : ∀ a, V (ρ a + 1)} (hs : PTime e s) (hx : PTime e x) :
    PTime e fun a => Parts.start (s a) (x a) := by
  have := hx.listed
  unfold Parts.start
  ptime

variable [∀ a, Coded (R₀ a)] [∀ a, Coded (E₀ a)] [∀ a, Coded (R₁ a)] [∀ a, Coded (E₁ a)]

/-- The generators, both encodings and their simulators are computable in polynomial time. -/
structure Parts.Computed (e : α → Unif.Tree) (S : ∀ a, Parts (n a) (ρ a) (s a) (Ks a) (R₀ a) (E₀ a) (R₁ a) (E₁ a)) :
    Prop
    extends Generators.Computed e fun a => (S a).toGenerators where
  headBox : Simulated.Computed e fun a => (S a).headBox
  linkBox : Simulated.Computed e fun a => (S a).linkBox

variable {S : ∀ a, Parts (n a) (ρ a) (s a) (Ks a) (R₀ a) (E₀ a) (R₁ a) (E₁ a)} (h : Parts.Computed e S)
include h

/-- The sender runs in polynomial time. -/
theorem Parts.Computed.walk :
    PTime (ext e fun a => Key (ρ a) (E₀ a) (E₁ a) × V (ρ a + 1)) fun p => (S p.1).walk p.2.1 p.2.2 := by
  have := h.headBox.read
  have := h.linkBox.read
  have := h.session.pAdd
  have := h.session.bounded
  obtain ⟨⟨⟩⟩ := h
  unfold Parts.walk
  ptime

/-- Key generation, encapsulation and decapsulation run in polynomial time. -/
theorem Parts.Computed.kem : Cca.Kem.Computed e fun a => (S a).kem := by
  have := h.walk
  have := h.prf
  have := h.linkRoot
  have := h.headBox.enc
  have := h.linkBox.enc
  obtain ⟨⟨⟩⟩ := h
  unfold Parts.kem key
  constructor <;> ptime

/-! ## Reductions -/

/-- The two maps of the tree of a punctured key take polynomial time. -/
private theorem Parts.Computed.punctured :
    Program.Computed e fun a => (S a).tree.punctured ((ρ a + 1) * s a) := by
  have ⟨⟨_, _, _, session, _, _, _⟩, _, _⟩ := h
  have := session.pAdd
  exact h.tree.punctured (by ptime) (by ptime) (by ptime)

private theorem Parts.Computed.cutPrf :
    PTime (ext e fun a => CutKey (n a) (ρ a) (s a) (Ks a) × Blocks (ρ a + 1) (s a)) fun p =>
      (S p.1).cutPrf p.2.1 p.2.2 := by
  have ⟨⟨_, _, _, session, _, _, _⟩, _, _⟩ := h
  have := session.bounded
  have := h.punctured.value (d := fun a => (ρ a + 1) * s a) (by ptime) (by ptime)
  unfold Parts.cutPrf
  ptime

private theorem Parts.Computed.post_cutPrf :
    PTime (ext e fun a => CutKey (n a) (ρ a) (s a) (Ks a) × CutKey (n a) (ρ a) (s a) (Ks a) × Blocks (ρ a + 1) (s a))
      fun p => post ((S p.1).cutPrf p.2.1) ((S p.1).cutPrf p.2.2.1) p.2.2.2 :=
  ptime_post (f := fun a => (S a).cutPrf) h.rounds h.width h.session.pAdd h.cutPrf

/-- The inner nodes of a punctured key are found in polynomial time. -/
private theorem Parts.Computed.inner :
    PTime (ext e fun a => CutKey (n a) (ρ a) (s a) (Ks a) × List F2) fun p => (S p.1).tree.inner p.2.1 p.2.2 := by
  have ⟨⟨_, _, _, session, _, _, _⟩, _, _⟩ := h
  have := session.pAdd
  have := session.bounded
  exact h.tree.inner (P := fun a => (S a).tree) (by ptime) (by ptime) (by ptime) (by ptime) (by ptime)

omit [∀ a, AddCommGroup (Ks a)] [∀ a, LinearBits (Ks a)] in
private theorem Parts.Computed.headSim :
    PTime (ext e fun a => V ((ρ a + 1) * s a) × (Fin ((ρ a + 1) * s a) → V (n a)) × Tag (ρ a) (s a) (Ks a) ×
      (V (n a) × Hash (n a) (ρ a) (s a) × Hidden (n a) (ρ a) (s a) (Ks a)) × R₀ a) fun p =>
      (S p.1).headSim p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 := by
  have ⟨⟨_, _, _, _, _, _, _⟩, head, _⟩ := h
  have := head.sim
  have := h.seeds.leaving (d := fun a => (ρ a + 1) * s a) (by ptime) (by ptime)
  unfold Parts.headSim
  ptime

/-- Simulating one of the programs after the first, given two keys and the end of a name, takes
polynomial time. -/
private theorem Parts.Computed.linkSim :
    PTime (ext e fun a => CutKey (n a) (ρ a) (s a) (Ks a) × CutKey (n a) (ρ a) (s a) (Ks a) × Blocks (ρ a) (s a) × R₁ a)
      fun p => (S p.1).linkBox.sim (flat p.2.2.2.1) (fun l =>
        (fun β => (S p.1).tree.inner p.2.1 (List.ofFn (block (s p.1) β) ++ leave (flat p.2.2.2.1) l),
          (S p.1).tree.inner p.2.2.1 (leave (flat p.2.2.2.1) l)))
        (fun β => post ((S p.1).cutPrf p.2.1) ((S p.1).cutPrf p.2.2.1) (Fin.cons (block (s p.1) β) p.2.2.2.1))
        p.2.2.2.2 := by
  have := h.linkBox.sim
  have := h.inner
  have := h.post_cutPrf
  obtain ⟨⟨⟩⟩ := h
  ptime

/-- The simulated view is computed from its coins in polynomial time. -/
private theorem Parts.Computed.view :
    PTime (ext e fun a => V (ρ a + 1) × Rest (n a) (ρ a) (s a) (Ks a) (R₀ a) (R₁ a) ×
      (Fin (ρ a + 2) → CutKey (n a) (ρ a) (s a) (Ks a)) × Blocks (ρ a + 1) (s a) × Tag (ρ a) (s a) (Ks a)) fun p =>
      (S p.1).view p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 := by
  have := h.session.pAdd
  have := h.headSim
  have := h.linkSim
  have := h.inner
  have := h.post_cutPrf
  obtain ⟨⟨⟩⟩ := h
  unfold Parts.view
  ptime

/-- So is each hybrid. -/
private theorem Parts.Computed.hybrid :
    PTime (ext e fun a => ℕ × V (ρ a + 1) × Rest (n a) (ρ a) (s a) (Ks a) (R₀ a) (R₁ a) ×
      Blocks (ρ a + 1) (s a) × (Fin (ρ a + 2) → CutKey (n a) (ρ a) (s a) (Ks a))) fun p =>
      (S p.1).hybrid p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 := by
  have := h.view
  have := h.cutPrf
  obtain ⟨⟨⟩⟩ := h
  unfold Parts.hybrid
  ptime

variable [∀ a, Bits (R₀ a)] [∀ a, Bits (E₀ a)] [∀ a, Bits (R₁ a)] [∀ a, Bits (E₁ a)] [∀ a, Coded (Idx (R₀ a))]
  [∀ a, Coded (Idx (E₀ a))] [∀ a, Coded (Idx (R₁ a))] [∀ a, Coded (Idx (E₁ a))]

/-- The maps that the reductions apply run in polynomial time, so one polynomial bounds the sizes of their circuits. -/
theorem Parts.Computed.exists_small (hR₀ : PSpace e R₀) (hE₀ : PSpace e E₀) (hR₁ : PSpace e R₁) (hE₁ : PSpace e E₁) :
    ∃ c, PBound e c ∧ ∀ a, (S a).Small (c a) := by
  have ⟨⟨_, _, _, session, _, _, _⟩, _, _⟩ := h
  have := session.pAdd
  have := h.cutPrf
  -- Each of the six maps runs in polynomial time, as a function of all its arguments.
  obtain ⟨c₁, h₁, view⟩ := h.view.hasCirc (f := fun a (p : _ × _ × _ × _ × _) =>
    (S a).view p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) (by ptime) (by ptime)
  obtain ⟨c₂, h₂, hybrid⟩ := PTime.hasCirc (e := ext e fun a => Fin (ρ a + 2)) (f := fun q (p : _ × _ × _ × _) =>
    (S q.1).hybrid q.2 p.1 p.2.1 p.2.2.1 p.2.2.2) (by have := h.hybrid; ptime) (by ptime) (by ptime)
  obtain ⟨c₂', h₂', le⟩ := h₂.exists_forall_le (by ptime)
  obtain ⟨c₃, h₃, long⟩ := PTime.hasCirc (e := e)
    (f := fun a (p : Hidden (n a) (ρ a) (s a) (Ks a) × V (n a) × V (n a)) => p.1 + (S a).long (p.2.1 + p.2.2))
    (by ptime) (by ptime) (by ptime)
  obtain ⟨c₄, h₄, sim⟩ := h.headBox.sim.hasCirc (f := fun a (p : _ × _ × _ × _) =>
    (S a).headBox.sim p.1 p.2.1 p.2.2.1 p.2.2.2) (by ptime) hE₀
  obtain ⟨c₅, h₅, enc⟩ := h.headBox.enc.hasCirc (f := fun a (p : _ × _) => (S a).headBox.enc p.1 p.2) (by ptime) hE₀
  obtain ⟨c₆, h₆, oracle⟩ := PTime.hasCirc (e := e)
    (f := fun a (p : (Blocks (ρ a + 1) (s a) × (Fin ((ρ a + 1) * s a) → V (n a))) × Blocks (ρ a + 1) (s a)) =>
      (if p.2 = p.1.1 then 0 else (1, ((S a).cutPrf (cut (flat p.1.1) p.1.2 0) p.2).1.2) : F2 × Ks a))
    (by ptime) (by ptime) (by ptime)
  -- Take the sum of the sizes, and hardwire the arguments that a reduction fixes.
  refine ⟨_, ((((h₁.add h₂').add h₃).add h₄).add h₅).add h₆, fun a => ⟨fun x ω y t => ?_, fun j x ω y => ?_,
    (long a).mono (by omega), fun z t r => ?_, fun r => ?_, (oracle a).mono (by omega)⟩⟩
  · exact ((view a).comp_proj (f := fun k => (x, ω, k, y, t)) (by fun_prop)).mono (by omega)
  · have : c₂ ⟨a, j⟩ ≤ c₂' a := le ⟨a, j⟩
    exact ((hybrid ⟨a, j⟩).comp_proj (f := fun k => (x, ω, y, k)) (by fun_prop)).mono (by omega)
  · exact ((sim a).comp_proj (f := fun L => (z, L, t, r)) (by fun_prop)).mono (by omega)
  · exact ((enc a).comp_proj (f := fun x => (x, r)) (by fun_prop)).mono (by omega)

end Pke.Path
