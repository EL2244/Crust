import Theorems.Rfc9420Second.Paths

/-! The two texts of RFC 9420 agree on valid leaves, key packages, trees and proposals. -/
namespace Standards.Rfc9420Second.Agree
open Rfc9420 Rfc8032
open Rfc9846 (uint16 uint32 uint64)
variable (C : Rfc9420.Suite) {d : Nat} {t₁ : Rfc9420.Tree d} {t : Tree} {A : Application} {psks : PSKs}
  {operation : ResumptionPSKUsage}

/-- 2.1. -/
@[simp] theorem mem_numbers {w : Nat} {x : BitVec w} {l : List (BitVec w)} : x.toNat ∈ numbers l ↔ x ∈ l := by
  simp [BitVec.toNat_inj]

@[simp] theorem isSome_guard {p : Prop} [Decidable p] : (guard p : Option Unit).isSome ↔ p := by
  unfold guard; split <;> simp [*]

theorem isSome_unit {x : Option Unit} : x.isSome ↔ x = some () := by cases x <;> simp

theorem exists_unit {p : Unit → Prop} : (∃ u, p u) ↔ p () := ⟨fun ⟨_, h⟩ => h, fun h => ⟨_, h⟩⟩

theorem forM_eq_some {α : Type} (l : List α) (f : α → Option Unit) :
    l.forM f = some () ↔ ∀ a ∈ l, f a = some () := by
  induction l with
  | nil => simp
  | cons a l ih => simpa [Option.bind_eq_some_iff, exists_unit] using fun _ => ih

/-- 7.2. -/
theorem defaults : defaultProposals = numbers Rfc9420.defaultProposals ∧
    defaultExtensions = numbers Rfc9420.defaultExtensions := by decide

theorem hasExtension (c : Rfc9420.Capabilities) (x : uint16) :
    c.second.hasExtension x.toNat ↔ x ∈ Rfc9420.defaultExtensions ++ c.extensions := by
  simp [Capabilities.hasExtension, defaults.2, Capabilities.second]

theorem hasProposal (c : Rfc9420.Capabilities) (x : uint16) :
    c.second.hasProposal x.toNat ↔ x ∈ Rfc9420.defaultProposals ++ c.proposals := by
  simp [Capabilities.hasProposal, defaults.1, Capabilities.second]

/-- 5.3. -/
theorem credential_type (c : Rfc9420.Credential) : c.second.type = c.credential_type.value.toNat := by
  rcases c with ⟨_ | _, _⟩ <;> rfl

/-- 7.2. -/
@[simp] theorem encryption_key (x : Rfc9420.LeafNode) : x.second.fields.encryption_key = x.encryption_key := rfl
@[simp] theorem signature_key (x : Rfc9420.LeafNode) : x.second.fields.signature_key = x.signature_key := rfl

/-- 4.1.1. -/
theorem root (h : t₁.Same t) : t.root = (Place.root (d := d)).second := by
  simp [Tree.root, h.depth, Place.second, Place.index]

/-- 7.2. -/
theorem source_type (x : Rfc9420.LeafNode) : (x.second.fields.source.type = 1 ↔ x.leaf_node_source = .key_package) ∧
    (x.second.fields.source = .update ↔ x.leaf_node_source = .update) := by
  rcases x with ⟨_, _, _, _, _ | _ | _, _⟩ <;> simp [LeafNode.second, LeafNode.source, Source.type]

/-- 7.3. -/
theorem current (h : 2 ^ 64 ≤ A.longest) (now : uint64) (hn : A.now = some now.toNat) (x : Lifetime) :
    (LeafNode.source .key_package x).current A = x.covers now := by
  have := x.not_after.isLt
  simp [LeafNode.source, Source.current, Lifetime.covers, hn, BitVec.le_def]; omega

theorem longest (hn : A.now = none) (x : Lifetime) :
    Source.current A (.key_package x.not_before.toNat x.not_after.toNat) = x.atMost A.longest := by
  simp [Source.current, Lifetime.atMost, hn]

/-- 7.2, 10, 13.4, 13.5: what binds the sender. -/
theorem omitsDefaults (c : Rfc9420.Capabilities) : c.second.lean = c.omitsDefaults := by
  rw [Bool.eq_iff_iff]
  simp only [Capabilities.lean, Capabilities.omitsDefaults, Capabilities.second, defaults, decide_eq_true_eq,
    List.forall_mem_map, mem_numbers, List.all_eq_true, and_comm]

theorem listsExtensions (k : Rfc9420.KeyPackage) : k.second.fields.listed = k.listsExtensions := by
  simp [KeyPackageTBS.listed, KeyPackage.listsExtensions, KeyPackage.second, LeafNode.second, Extension.second,
    hasExtension, or_imp, forall_and]

theorem distinctTypes (x : List Rfc9420.Extension) : distinct (x.map (·.second)) = distinctTypes x := by
  simp [distinct, Rfc9420.distinctTypes, Extension.second, List.Nodup, List.pairwise_map, BitVec.toNat_inj]

theorem grease : GREASE = numbers Rfc9420.GREASE := by decide

theorem supports (x y : Rfc9420.LeafNode) :
    x.second.supports y.second ↔ y.credential.credential_type.value ∈ x.capabilities.credentials := by
  simp [LeafNode.supports, LeafNode.second, credential_type, Capabilities.second]

theorem meet (c : Rfc9420.Capabilities) (context : Rfc9420.GroupContext) : c.second.meet context.second ↔
    (Rfc9420.mls10 ∈ c.versions ∧ context.cipher_suite ∈ c.cipher_suites) ∧
    (∀ e ∈ context.extensions, e.extension_type ∈ Rfc9420.defaultExtensions ++ c.extensions) ∧
    ∀ data ∈ Rfc9420.extension context.extensions .required_capabilities,
      ∃ r ∈ Rfc9420.decode Rfc9420.RequiredCapabilities data,
        r.extension_types ⊆ Rfc9420.defaultExtensions ++ c.extensions ∧
        r.proposal_types ⊆ Rfc9420.defaultProposals ++ c.proposals ∧ r.credential_types ⊆ c.credentials := by
  have one : mls10 ∈ c.second.versions ↔ _ := mem_numbers (x := Rfc9420.mls10)
  simp only [Capabilities.meet, decide_eq_true_eq, one]
  erw [extension requiredCapabilities .required_capabilities context.extensions]
  cases Rfc9420.extension context.extensions .required_capabilities <;>
    simp [-List.mem_append, GroupContext.second, Extension.second, hasExtension, hasProposal, List.subset_def,
      RequiredCapabilities.second, show c.second.cipher_suites = numbers _ from rfl,
      show c.second.credentials = numbers _ from rfl, and_assoc, BitVec.toNat_inj]

theorem validate (hA : Plain A psks operation) (h : t₁.Same t) (context : Rfc9420.GroupContext) (L : Rfc9420.Leaf d)
    (x : Rfc9420.LeafNode) : x.validate C context t₁ L = some () ↔
      x.second.sound C.second A context.second L.index ∧ x.second.supports x.second ∧
      ∀ m ∈ t.members, m.1 ≠ L.index → m.2.supports x.second ∧ x.second.supports m.2 ∧ m.2.apart x.second := by
  have life : x.second.fields.source.current A := by
    have := hA.longest
    rcases x with ⟨_, _, _, _, _ | _ | _, y, _⟩ <;> simp [LeafNode.second, LeafNode.source, Source.current, hA.now]
    have := y.not_after.isLt; omega
  have signs := leaf_signs C x context.group_id L.index
  have caps := meet x.capabilities context
  have own : (∀ e ∈ x.second.fields.extensions, x.capabilities.second.hasExtension e.extension_type) ↔
      ∀ e ∈ x.extensions, e.extension_type ∈ Rfc9420.defaultExtensions ++ x.capabilities.extensions := by
    simp [-List.mem_append, LeafNode.second, Extension.second, hasExtension]
  simp only [LeafNode.sound, hA.authentic, life, decide_eq_true_eq, members h, List.forall_mem_map, supports,
    ne_eq, index_inj]
  erw [signs, caps, own]
  unfold LeafNode.validate
  cases Rfc9420.extension context.extensions .required_capabilities <;>
    simp [isSome_unit, Option.bind_eq_some_iff, exists_unit, LeafNode.apart, LeafNode.second] <;> grind

theorem leavesValid (hA : Plain A psks operation) (h : t₁.Same t) (context : Rfc9420.GroupContext) :
    t.leavesValid C.second A context.second ↔ t₁.validateLeaves C context = some () := by
  have apart (l m : LeafNode) : l.apart m ↔ m.apart l := by simp only [LeafNode.apart, decide_eq_true_eq]; grind
  simp only [Tree.validateLeaves, forM_eq_some, validate C hA h, Tree.leavesValid, decide_eq_true_eq]
  conv => enter [1]; rw [members h, List.forall_mem_map, ← members h]
  have inj : ∀ l ∈ t.members, ∀ m ∈ t.members, l.1 = m.1 → l = m := by
    simp only [Prod.forall, Mathematics.mem_members]; grind
  have mem : ∀ a ∈ t₁.members, (a.1.index, a.2.second) ∈ t.members := fun a ha => members h ▸ List.mem_map_of_mem ha
  constructor
  · intro H a ha
    refine ⟨(H a ha).2, ((H a ha).1 _ (mem a ha)).1, fun m hm ne => ?_⟩
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 (members h ▸ hm)
    exact ⟨((H b hb).1 _ (mem a ha)).1, ((H a ha).1 _ hm).1, ((H b hb).1 _ (mem a ha)).2 ne⟩
  · intro H a ha
    refine ⟨fun m hm => ?_, (H a ha).1⟩
    by_cases e : m.1 = a.1.index
    · obtain rfl := inj _ hm _ (mem a ha) e; exact ⟨(H a ha).2.1, fun ne => absurd rfl ne⟩
    · exact ⟨((H a ha).2.2 m hm e).2.1, fun _ => (apart ..).1 ((H a ha).2.2 m hm e).2.2⟩

/-- 10.1: the first text checks the leaf once it is in the tree. -/
theorem keyPackage_valid (x : Rfc9420.KeyPackage) (context : Rfc9420.GroupContext) (new : GroupContext)
    (h : new.cipher_suite = context.cipher_suite.toNat) : x.second.valid C.second A new ↔
      x.validate C context = some () ∧ x.leaf_node.second.sound C.second A new 0 := by
  have one : x.version.toNat = mls10 ↔ x.version = Rfc9420.mls10 := BitVec.toNat_inj (y := Rfc9420.mls10)
  simp only [KeyPackage.valid, decide_eq_true_eq, h]
  erw [keyPackage_signs, (source_type x.leaf_node).1, one]
  simp [KeyPackage.validate, isSome_unit, Option.bind_eq_some_iff, exists_unit, KeyPackage.second, BitVec.toNat_inj]
  grind

/-- 12.4.3.1. -/
theorem tree_valid (hA : Plain A psks operation) (h : t₁.Same t) (context : Rfc9420.GroupContext) :
    t.valid C.second A context.second ↔ verifyTree C context t₁ = some () := by
  simp [Tree.valid, eq_ok, root h, hash C h, parentsValid h, topDown C h, leavesValid C hA h, verifyTree, isSome_unit,
    Option.bind_eq_some_iff, exists_unit, show context.second.tree_hash = context.tree_hash from rfl]
  grind

end Standards.Rfc9420Second.Agree
