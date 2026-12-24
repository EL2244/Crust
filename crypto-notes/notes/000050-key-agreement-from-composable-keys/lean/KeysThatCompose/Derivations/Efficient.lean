import KeysThatCompose.Derivations.Rounds

/-! # Derivations that can be written down in polynomial time -/

noncomputable section
namespace KeysThatCompose.Derivations
open Complexity Cryptography

variable {α α' : Type} {e : α → Tree} {e' : α' → Tree} {V W M G X Slot : α → Type} [∀ a, Coded (V a)] [∀ a, Coded (W a)]
  [∀ a, Coded (M a)] [∀ a, Coded (G a)] [∀ a, Coded (X a)] [∀ a, Coded (Slot a)] [∀ a, Fintype (V a)]
  {c : α → Prop} [∀ a, Decidable (c a)]

structure PLiteral (e : α → Tree) (P : ∀ a, Literal (G a)) : Prop where
  mask : PApprox e fun a => (P a).mask
  side : PTime e fun a => (P a).side

/-- Linear equations that define the scheme can be listed. -/
def PScheme (e : α → Tree) (A : ∀ a, Scheme (V a)) : Prop :=
  ∃ equations : ∀ a, List (F2 × (V a → F2)), PTime e equations ∧
    ∀ a s c, (s, c) ∈ A a ↔ ∀ q ∈ equations a, q.2 ⬝ᵥ c = q.1 * s

structure PLine (e : α → Tree) (A : ∀ a, Line (V a) (G a)) : Prop where
  label : PLiteral (ext e V) fun p => (A p.1).label p.2
  scheme : PScheme e fun a => (A a).scheme

structure PInference (e : α → Tree) (I : ∀ a, Inference (G a) (X a) (Slot a)) : Prop where
  either : PTime e fun a => (I a).either
  slots : PTime e fun a => (I a).slots
  mask : PApprox e fun a => (I a).mask
  pair : PTime (ext e fun a => (F2 → X a) × (F2 → X a) × Slot a × F2) fun p =>
    (I p.1).pair p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
  slot : PTime (ext e fun a => G a × Slot a) fun p => (I p.1).slot p.2.1 p.2.2
  undo : PTime (ext e G) fun p => (I p.1).undo p.2

structure PRound (e : α → Tree) (ρ : ∀ a, Round (V a) (W a) (M a) (G a) (X a) (Slot a)) : Prop where
  inference : PInference (ext e W) fun p => (ρ p.1).inference p.2
  left : PTime (ext e W) fun p => (ρ p.1).left p.2
  right : PTime (ext e W) fun p => (ρ p.1).right p.2
  weight : PTime (ext e fun a => W a × V a) fun p => (ρ p.1).weight p.2.1 p.2.2
  test : PTime (ext e fun a => W a × M a) fun p => (ρ p.1).test p.2.1 p.2.2
  source : PTime (ext e V) fun p => (ρ p.1).source p.2

structure PDerivation (e : α → Tree) (D : ∀ a, Derivation (V a) (W a) (M a) (G a) (X a) (Slot a)) : Prop where
  line : PLine (ext e fun _ => ℕ) fun p => (D p.1).line p.2
  prepare : PTime (ext e fun a => ℕ × Holding (V a) (X a)) fun p => (D p.1).prepare p.2.1 p.2.2
  premise : PLine (ext e fun _ => ℕ) fun p => (D p.1).premise p.2
  round : PRound (ext e fun _ => ℕ) fun p => (D p.1).round p.2
  read : PTime (ext e fun a => Holding (V a) (X a)) fun p => (D p.1).read p.2

/-! ## Literals -/

namespace PLiteral
variable {P Q : ∀ a, Literal (G a)}

theorem pull (h : PLiteral e P) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : PLiteral e' fun a => P (φ a) :=
  ⟨h.mask.pull φ hφ, h.side.pull φ hφ⟩

@[ptime] theorem ite (hc : PDec e c) (hP : PLiteral e P) (hQ : PLiteral e Q) :
    PLiteral e fun a => if c a then P a else Q a :=
  ⟨(PApprox.ite hc hP.mask hQ.mask).congr fun _ => apply_ite ..,
    (PTime.ite hc hP.side hQ.side).congr fun _ => apply_ite ..⟩

@[ptime] theorem papprox_mask (h : PLiteral e P) : PApprox e fun a => (P a).mask := h.mask

@[ptime] theorem ptime_side {b : α → F2} (h : PLiteral e P) (hb : PTime e b) : PTime e fun a => (P a).side (b a) :=
  .app _ b h.side hb

end PLiteral

/-! ## Schemes and lines -/

namespace PScheme
variable {A B : ∀ a, Scheme (V a)}

theorem pull (h : PScheme e A) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : PScheme e' fun a => A (φ a) :=
  let ⟨_, listed, iff⟩ := h
  ⟨_, listed.pull φ hφ, fun a => iff (φ a)⟩

@[ptime] theorem ite (hc : PDec e c) (hA : PScheme e A) (hB : PScheme e B) :
    PScheme e fun a => if c a then A a else B a := by
  obtain ⟨_, listedA, iffA⟩ := hA
  obtain ⟨_, listedB, iffB⟩ := hB
  refine ⟨_, .ite hc listedA listedB, fun a => ?_⟩
  dsimp only
  split_ifs
  exacts [iffA a, iffB a]

/-- It is enough to be able to evaluate linear forms `f a i` whose common zeros are the scheme. -/
theorem of_forms {E : α → Type} [∀ a, Coded (E a)] [∀ a, Finite (E a)] (f : ∀ a, E a → F2 × (V a → F2) → F2)
    (hV : Listed e V) (hE : Listed e E) (hf : PTime (ext e fun a => E a × F2 × (V a → F2)) fun p => f p.1 p.2.1 p.2.2)
    (linear : ∀ a i p q, f a i (p + q) = f a i p + f a i q) (zeros : ∀ a p, p ∈ A a ↔ ∀ i, f a i p = 0) :
    PScheme e A := by
  classical
  refine ⟨fun a => (allOf (E a)).map fun i =>
    (f a i (1, fun _ => 0), fun v => f a i (0, fun u => if u = v then 1 else 0)), by ptime, fun a s c => ?_⟩
  simp only [zeros, List.forall_mem_map, mem_allOf, forall_const]
  refine forall_congr' fun i => ?_
  let φ := AddMonoidHom.mk' (f a i) (linear a i)
  have scale (b : F2) (p) : φ (b • p) = φ p * b := by rcases F2.eq_zero_or_one b with rfl | rfl <;> simp
  have expand : (s, c) = s • (1, fun _ => 0) + ∑ v, c v • ((0 : F2), fun u => if u = v then (1 : F2) else 0) := by
    ext <;> simp [Prod.fst_sum, Prod.snd_sum]
  have cancel : ∀ x y : F2, x + y = 0 ↔ y = x := by decide
  show φ (s, c) = 0 ↔ _
  rw [expand, map_add, map_sum]
  simp only [scale]
  exact cancel ..

end PScheme

namespace PLine
variable {A B : ∀ a, Line (V a) (G a)}

theorem pull (h : PLine e A) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : PLine e' fun a => A (φ a) :=
  ⟨h.label.pull _ (hφ.ext_map V), h.scheme.pull φ hφ⟩

@[ptime] theorem ite (hc : PDec e c) (hA : PLine e A) (hB : PLine e B) : PLine e fun a => if c a then A a else B a := by
  constructor
  · simpa only [apply_ite Line.label, ite_apply] using hA.label.ite hc.weaken hB.label
  · simpa only [apply_ite Line.scheme] using hA.scheme.ite hc hB.scheme

@[ptime] theorem pliteral_label {i : ∀ a, V a} (h : PLine e A) (hi : PTime e i) :
    PLiteral e fun a => (A a).label (i a) :=
  h.label.pull (fun a => ⟨a, i a⟩) hi.ptree_ext

end PLine

/-! ## Inferences and rounds -/

namespace PInference
variable {I J : ∀ a, Inference (G a) (X a) (Slot a)}

theorem pull (h : PInference e I) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : PInference e' fun a => I (φ a) :=
  ⟨h.either.pull φ hφ, h.slots.pull φ hφ, h.mask.pull φ hφ,
    h.pair.pull _ (hφ.ext_map fun a => (F2 → X a) × (F2 → X a) × Slot a × F2),
    h.slot.pull _ (hφ.ext_map fun a => G a × Slot a), h.undo.pull _ (hφ.ext_map G)⟩

@[ptime] theorem ite (hc : PDec e c) (hI : PInference e I) (hJ : PInference e J) :
    PInference e fun a => if c a then I a else J a where
  either := (PTime.ite hc hI.either hJ.either).congr fun _ => apply_ite ..
  slots := (PTime.ite hc hI.slots hJ.slots).congr fun _ => apply_ite ..
  mask := (PApprox.ite hc hI.mask hJ.mask).congr fun _ => apply_ite ..
  pair := (PTime.ite hc.weaken hI.pair hJ.pair).congr fun _ => by split_ifs <;> rfl
  slot := (PTime.ite hc.weaken hI.slot hJ.slot).congr fun _ => by split_ifs <;> rfl
  undo := (PTime.ite hc.weaken hI.undo hJ.undo).congr fun _ => by split_ifs <;> rfl

attribute [ptime] either slots mask

@[ptime] theorem ptime_pair {p q : ∀ a, F2 → X a} {τ : ∀ a, Slot a} {j : α → F2} (h : PInference e I) (hp : PTime e p)
    (hq : PTime e q) (hτ : PTime e τ) (hj : PTime e j) : PTime e fun a => (I a).pair (p a) (q a) (τ a) (j a) :=
  h.pair.pull (fun a => ⟨a, p a, q a, τ a, j a⟩) (hp.pair (hq.pair (hτ.pair hj))).ptree_ext

@[ptime] theorem ptime_slot {g : ∀ a, G a} {τ : ∀ a, Slot a} (h : PInference e I) (hg : PTime e g) (hτ : PTime e τ) :
    PTime e fun a => (I a).slot (g a) (τ a) :=
  h.slot.pull (fun a => ⟨a, g a, τ a⟩) (hg.pair hτ).ptree_ext

@[ptime] theorem ptime_undo {g : ∀ a, G a} (h : PInference e I) (hg : PTime e g) : PTime e fun a => (I a).undo (g a) :=
  h.undo.pull (fun a => ⟨a, g a⟩) hg.ptree_ext

end PInference

namespace PRound
variable {ρ σ : ∀ a, Round (V a) (W a) (M a) (G a) (X a) (Slot a)}
omit [∀ a, Fintype (V a)]

theorem pull (h : PRound e ρ) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : PRound e' fun a => ρ (φ a) :=
  ⟨h.inference.pull _ (hφ.ext_map W), h.left.pull _ (hφ.ext_map W), h.right.pull _ (hφ.ext_map W),
    h.weight.pull _ (hφ.ext_map fun a => W a × V a), h.test.pull _ (hφ.ext_map fun a => W a × M a),
    h.source.pull _ (hφ.ext_map V)⟩

@[ptime] theorem ite (hc : PDec e c) (hρ : PRound e ρ) (hσ : PRound e σ) :
    PRound e fun a => if c a then ρ a else σ a where
  inference := by simpa only [apply_ite Round.inference, ite_apply] using hρ.inference.ite hc.weaken hσ.inference
  left := (PTime.ite hc.weaken hρ.left hσ.left).congr fun _ => by split_ifs <;> rfl
  right := (PTime.ite hc.weaken hρ.right hσ.right).congr fun _ => by split_ifs <;> rfl
  weight := (PTime.ite hc.weaken hρ.weight hσ.weight).congr fun _ => by split_ifs <;> rfl
  test := (PTime.ite hc.weaken hρ.test hσ.test).congr fun _ => by split_ifs <;> rfl
  source := (PTime.ite hc.weaken hρ.source hσ.source).congr fun _ => by split_ifs <;> rfl

end PRound
end KeysThatCompose.Derivations
