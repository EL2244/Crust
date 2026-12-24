import Theorems.Rfc9420Second.Valid
import Mathlib.Data.List.Nodup

/-! The two texts of RFC 9420 agree on lists of proposals. -/
namespace Standards.Rfc9420Second.Agree
open Rfc9420 Rfc8032 Proposed Mathematics
open Rfc9846 (uint16 uint32 uint64)
variable (C : Rfc9420.Suite) {A : Application} {psks : PSKs} {operation : ResumptionPSKUsage} (list : Proposals)
  {g₁ : Rfc9420.Group} {g : Group}

local macro "each_type" : tactic => `(tactic| (
  induction ‹Proposals› with
  | nil => simp [Proposals.second, Proposals.ofType, Proposals.psks, adds, updates, removes, Proposed.psks, inits,
      extensions, types]
  | cons p list ih =>
    rcases p with ⟨⟨_ | _ | _ | _, _⟩, _ | _ | _ | _ | _ | _ | _, _⟩ <;>
      simp only [Proposals.second, Proposals.ofType, Proposals.psks, adds, updates, removes, Proposed.psks, inits,
        extensions, types, Proposal.second, Sender.second, List.map_cons, List.filterMap_cons, reduceCtorEq,
        ↓reduceDIte, Proposal.type, Sender.leaf_index, Option.map, List.length_cons, List.mem_cons,
        forall_eq_or_imp, List.not_mem_nil] at ih ⊢ <;>
      grind))

/-- 12.2: the proposals of each type. -/
theorem adds_eq : adds list.second = (list.ofType .add).map (·.2.key_package.second) := by each_type
theorem updates_eq : updates list.second =
    (list.ofType .update).filterMap (fun x => x.1.leaf_index.map (·.toNat, x.2.leaf_node.second)) := by each_type
theorem removes_eq : removes list.second = (list.ofType .remove).map (·.2.removed.toNat) := by each_type
theorem psks_eq : Proposed.psks list.second = list.psks.map (·.second) := by each_type
theorem inits_eq : inits list.second = (list.ofType .external_init).map (·.2.kem_output) := by each_type
theorem extensions_eq :
    extensions list.second = (list.ofType .group_context_extensions).map (·.2.extensions.map (·.second)) := by each_type
theorem types_eq : (5 ∉ types list.second ↔ (list.ofType .reinit).length = 0) ∧
    (6 ∉ types list.second ↔ (list.ofType .external_init).length = 0) := by each_type
theorem types_external : ((∀ type ∈ types list.second, type ∈ [3, 4, 6]) ↔ (list.ofType .external_init).length +
      (list.ofType .remove).length + (list.ofType .psk).length = list.length) ∧
    (list.ofType .external_init).length + (list.ofType .remove).length + (list.ofType .psk).length ≤ list.length := by
  each_type

/-- 12.4. -/
theorem pathRequired : pathRequired list.second = list.pathRequired := by
  have fold {α : Type} (q : α → Bool) (l : List α) (b) : l.foldl (fun b a => b || q a) b = (b || l.any q) := by
    induction l generalizing b <;> simp [*, Bool.or_assoc]
  have type (p : Rfc9420.Proposal) : p.proposal_type ∈ Proposals.pathRequiredTypes ↔ p.second.type ∉ [1, 4, 5] := by
    rcases p with ⟨_ | _ | _ | _ | _ | _ | _, _⟩ <;> simp [Proposal.second, Proposal.type, Proposals.pathRequiredTypes]
  rw [Bool.eq_iff_iff, Rfc9420Second.pathRequired, decide_eq_true_iff]
  simp [-List.mem_cons, Proposals.pathRequired, fold, type, Proposals.second, types]
  grind

/-- 12.1: the first text checks new leaves once they are in the tree. -/
theorem valid (hA : Plain A psks operation) (h : g₁.Same g) (new : GroupContext)
    (hn : new.cipher_suite = g₁.context.cipher_suite.toNat) (s : Rfc9420.Sender) (p : Rfc9420.Proposal) :
    Proposed.valid C.second A g.tree new (s.second, p.second) ↔ p.validate C g₁ operation s = some () ∧
      (∀ k ∈ adds [(s.second, p.second)], k.fields.leaf_node.sound C.second A new 0) ∧
      ∀ u ∈ updates [(s.second, p.second)], u.2.sound C.second A new u.1 := by
  rcases p with ⟨_ | _ | _ | _ | _ | _ | _, x⟩ <;> dsimp only [Proposal.Select] at x
  · simpa [Proposed.valid, Proposal.second, adds, updates, Proposal.validate] using! keyPackage_valid C _ _ _ hn
  · have replaces (l m : LeafNode) : l.replaces A m ↔ l.fields.encryption_key ≠ m.fields.encryption_key := by
      simp [LeafNode.replaces, hA.succeeds]
    rcases s with ⟨_ | _ | _ | _, i⟩ <;> dsimp only [Sender.Select] at i <;>
      simp [Proposed.valid, Proposal.second, adds, updates, Proposal.validate, Sender.second, Sender.leaf_index,
        member h.tree, (source_type _).2, replaces, Option.bind_eq_some_iff]
    grind
  · simp [Proposed.valid, Proposal.second, adds, updates, Proposal.validate, member h.tree]
  · rcases x with ⟨_ | _, y, _⟩ <;> dsimp only [PreSharedKeyID.Select] at y <;> simp [Proposed.valid, Proposal.second,
        adds, updates, Proposal.validate,
      PreSharedKeyID.second, Rfc9420.PreSharedKeyID.name, PreSharedKeyID.usage, hA.underWay, Option.bind_eq_some_iff,
      ResumptionPSKUsage.reinit, ResumptionPSKUsage.branch, ← BitVec.toNat_inj]
    grind
  all_goals
    simp only [Proposed.valid, Proposal.second, decide_eq_true_eq]
    simp [adds, updates, Proposal.validate, mls10, Rfc9420.mls10, ← BitVec.toNat_inj, Nat.one_le_iff_ne_zero]

/-- 12.2. -/
theorem regular (hA : Plain A psks operation) (t : Tree) (i : uint32) (h : (list.psks.mapM write).isSome) :
    list.validate C g₁ operation ⟨.member, i⟩ = some () ↔
      (∀ p ∈ list, p.2.validate C g₁ operation p.1 = some ()) ∧ regular A t i.toNat list.second := by
  obtain ⟨X, hX⟩ := Option.isSome_iff_exists.1 h
  have psk : X.Nodup ↔ (list.psks.map (·.second)).Nodup := by
    rw [← List.nodup_map_iff (fun _ _ => Option.some.inj), ← mapM_eq_some.1 hX, List.Nodup, List.Nodup,
        List.pairwise_map,
      List.pairwise_map]
    refine List.Pairwise.iff_of_mem fun ha _ => ?_
    obtain ⟨_, _, e⟩ := List.mem_map.1 (mapM_eq_some.1 hX ▸ List.mem_map_of_mem ha)
    rw [← e, ne_eq, eq_comm, write_inj preSharedKeyID e.symm, eq_comm]
  have touched : (updates list.second).map (·.1) ++ removes list.second = numbers
      ((list.ofType .update).filterMap (·.1.leaf_index) ++ (list.ofType .remove).map (·.2.removed)) := by
    simp [updates_eq, removes_eq, List.map_filterMap, Function.comp_def]
  simp only [Rfc9420Second.regular, touched, hA.same, decide_eq_true_eq, psks_eq, ← psk, extensions_eq,
    List.nodup_cons, mem_numbers, List.nodup_map_iff fun _ _ => BitVec.eq_of_toNat_eq, (types_eq list).2,
    ← (types_eq list).1, Proposals.validate, show Sender.leaf_index ⟨.member, i⟩ = some i from rfl, hX,
        Option.bind_eq_bind, Option.bind_eq_some_iff,
    exists_unit, forM_eq_some, guard_eq_some]
  simp [show list.second.length = list.length from List.length_map _, List.pairwise_of_forall]; grind

theorem external (s : Rfc9420.Sender) (h : s.leaf_index = none) : list.validate C g₁ operation s = some () ↔
    (∀ p ∈ list, p.2.validate C g₁ operation p.1 = some ()) ∧ (inits list.second).length = 1 ∧
      (removes list.second).length ≤ 1 ∧ ∀ type ∈ types list.second, type ∈ [3, 4, 6] := by
  simp only [Proposals.validate, h, Option.bind_eq_bind, Option.bind_eq_some_iff, exists_unit, forM_eq_some,
    guard_eq_some, (types_external list).1, inits_eq, removes_eq, List.length_map]

/-- 2.1. -/
theorem rel_some {α β : Type} {R : α → β → Prop} {x : Option α} {b : β} (h : Option.Rel R x (some b)) :
    ∃ a, x = some a ∧ R a b := by cases h; exact ⟨_, rfl, ‹_›⟩

theorem some_rel {α β : Type} {R : α → β → Prop} {a : α} {y : Option β} (h : Option.Rel R (some a) y) :
    ∃ b, y = some b ∧ R a b := by cases h; exact ⟨_, rfl, ‹_›⟩

private theorem forIn_fold {σ τ α : Type} (R : σ → τ → Prop) (I : τ → List α → Prop) (f : α → σ → Option σ)
    (step : τ → α → τ) (l : List α) {s : σ} {t : τ} (h : R s t) (hI : I t l)
    (hf : ∀ a l s t, R s t → I t (a :: l) → ∃ s', f a s = some s' ∧ R s' (step t a) ∧ I (step t a) l) :
    ∃ s', forIn l s (fun a s => (f a s).bind fun s' => some (.yield s')) = some s' ∧ R s' (l.foldl step t) ∧
      I (l.foldl step t) [] := by
  induction l generalizing s t with
  | nil => exact ⟨s, rfl, h, hI⟩
  | cons a l ih =>
    obtain ⟨s', e, h', hI'⟩ := hf a l s t h hI
    simpa [e] using ih h' hI'

/-- 12.1.3: the other members stay. -/
theorem leaf_remove (t : Tree) (L M : Nat) : (t.remove L).leaf M = if M = L then none else t.leaf M := by
  have : (t.reset L none).leaf M = if M = L then none else t.leaf M := by simp only [Tree.leaf, Tree.reset]; grind
  have fits := (depth_remove (t := t) (L := L)).1 M
  rw [← this]
  refine leaf_resize.trans ?_
  split; rfl
  exact (Option.not_isSome_iff_eq_none.1 (mt fits ‹_›)).symm

/-- 12.3: the leaves that are updated or removed are different members. -/
def Distinct (t : Tree) (ps : List Proposed) : Prop :=
  ((updates ps).map (·.1) ++ removes ps).Nodup ∧ ∀ L ∈ (updates ps).map (·.1) ++ removes ps, (t.leaf L).isSome

private theorem fold_adds (ks : List KeyPackage) (t : Tree) (js : List (Nat × KeyPackage)) :
    let r := ks.foldl (fun (t, joiners) k => (t.add k.fields.leaf_node, joiners ++ [(t.vacancy, k)])) (t, js)
    (∀ L, (t.leaf L).isSome → r.1.leaf L = t.leaf L) ∧ ∃ new, r.2 = js ++ new ∧ new.map (·.2) = ks ∧
      ∀ j ∈ new, t.leaf j.1 = none ∧ r.1.leaf j.1 = some j.2.fields.leaf_node := by
  induction ks generalizing t js with
  | nil => simp
  | cons k ks ih =>
    obtain ⟨keep, new, e, e', h⟩ := ih (t.add k.fields.leaf_node) (js ++ [(t.vacancy, k)])
    have := (vacancy_isLeast t).1
    simp only [leaf_add] at keep h
    refine ⟨fun L hL => ?_, (t.vacancy, k) :: new, by simpa using e, by simp [e'], ?_⟩ <;> grind

/-- 12.3: the new leaves are in the new tree, and so are the members whom the proposals do not concern. -/
theorem applyToTree_leaf {t : Tree} {ps : List Proposed} (h : Distinct t ps) :
    (∀ u ∈ updates ps, (applyToTree t ps).1.leaf u.1 = some u.2) ∧ (applyToTree t ps).2.map (·.2) = adds ps ∧
    (∀ j ∈ (applyToTree t ps).2, (applyToTree t ps).1.leaf j.1 = some j.2.fields.leaf_node) ∧
    ∀ L ∉ (updates ps).map (·.1) ++ removes ps, (t.leaf L).isSome →
      (applyToTree t ps).1.leaf L = t.leaf L ∧ L ∉ (applyToTree t ps).2.map (·.1) := by
  have removed (l : List Nat) (t : Tree) (L) : (l.foldl Tree.remove t).leaf L = if L ∈ l then none else t.leaf L := by
    induction l generalizing t <;> simp [*, leaf_remove]; grind
  have updated (l : List (Nat × LeafNode)) (t : Tree) (h : (l.map (·.1)).Nodup) (h' : ∀ u ∈ l, (t.leaf u.1).isSome) :
      let t' := l.foldl (fun t (L, x) => t.reset L x) t
      (∀ u ∈ l, t'.leaf u.1 = some u.2) ∧ ∀ L ∉ l.map (·.1), t'.leaf L = t.leaf L := by
    induction l generalizing t with
    | nil => simp
    | cons u l ih =>
      have lt := leaf_lt (Option.get_mem (h' u (by simp)))
      have := ih (t.reset u.1 u.2) h.of_cons (by simp only [leaf_reset lt]; grind)
      simp only [leaf_reset lt] at this; grind
  obtain ⟨nodup, present⟩ := h
  have up := updated _ t nodup.of_append_left (by grind)
  obtain ⟨keep, new, e, e', add⟩ := fold_adds (adds ps)
    ((removes ps).foldl Tree.remove ((updates ps).foldl (fun t (L, x) => t.reset L x) t)) []
  simp only [removed] at keep add
  simp only [applyToTree, e, List.nil_append]
  have := List.disjoint_of_nodup_append nodup
  grind [List.Disjoint]

private theorem adds_apply (l : List (Rfc9420.Sender × Rfc9420.Add)) {s : RatchetTree} {t : Tree} (h : s.Same t)
    (js : List (uint32 × Rfc9420.KeyPackage))
    {r} {x : Option (RatchetTree × List (uint32 × Rfc9420.KeyPackage))}
    (hr : r = (l.map (·.2.key_package.second)).foldl (fun (t, joiners) k =>
      (t.add k.fields.leaf_node, joiners ++ [(t.vacancy, k)])) (t, js.map fun j => (j.1.toNat, j.2.second)))
    (hx : x = forIn l (s, js) fun x s =>
      (x.2.apply s.1).bind fun y => some (.yield (y.1, s.2 ++ [(y.2, x.2.key_package)]))) :
    (∀ r₁ ∈ x, r₁.1.Same r.1 ∧ r.2 = r₁.2.map fun j => (j.1.toNat, j.2.second)) ∧
      ((∀ j ∈ r.2, j.1 < 2 ^ 32) → x.isSome) := by
  induction l generalizing s t js with
  | nil => simp [hr, hx, h]
  | cons y l ih =>
    have := add h y.2
    generalize e : y.2.apply s = a, e' : (guard (t.vacancy < 2 ^ 32) : Option Unit) = u at this
    cases this with
    | @some a _ h' =>
      exact ih h'.1 (js ++ [(a.2, y.2.key_package)]) (by simpa [h'.2] using! hr) (by simpa [e] using hx)
    | none =>
      obtain ⟨_, _, h', _⟩ := fold_adds (l.map (·.2.key_package.second)) (t.add y.2.key_package.leaf_node.second)
        (js.map (fun j => (j.1.toNat, j.2.second)) ++ [(t.vacancy, y.2.key_package.second)])
      have : ¬t.vacancy < 2 ^ 32 := fun h => by cases (guard_eq_some (u := ()).2 h).symm.trans e'
      refine ⟨by simp [hx, e], fun H => absurd (H (t.vacancy, y.2.key_package.second) ?_) this⟩
      erw [hr, h']; simp

theorem apply (h : g₁.Same g) (members : ∀ x ∈ list.ofType .update, x.1.leaf_index.isSome)
    (distinct : Distinct g.tree list.second) :
    (∀ r ∈ list.apply g₁, r.1.Same (applyToTree g.tree list.second).1 ∧
        (applyToContext g.context list.second).extensions = r.2.1.map (·.second) ∧
        (applyToTree g.tree list.second).2 = r.2.2.map fun j => (j.1.toNat, j.2.second)) ∧
      ((∀ j ∈ (applyToTree g.tree list.second).2, j.1 < 2 ^ 32) → (list.apply g₁).isSome) := by
  let I (t : Tree) (l : List Nat) := l.Nodup ∧ ∀ L ∈ l, (t.leaf L).isSome
  let φ (x : Rfc9420.Sender × Update) := x.1.leaf_index.map (·.toNat, x.2.leaf_node.second)
  obtain ⟨t₂, e₂, h₂, -, i₂⟩ := forIn_fold RatchetTree.Same
    (fun t l => (∀ x ∈ l, x.1.leaf_index.isSome) ∧ I t ((l.filterMap φ).map (·.1) ++ removes list.second))
    (fun x s => x.1.leaf_index.bind (x.2.apply · s)) (fun t x => (φ x).elim t fun u => t.reset u.1 u.2)
    (list.ofType .update) h.tree ⟨members, by simpa only [Distinct, updates_eq] using! distinct⟩ fun x l s t h hI => by
      obtain ⟨i, e⟩ := Option.isSome_iff_exists.1 (hI.1 x (by simp))
      have := update h x.2 i
      simp only [I, φ, e, List.filterMap_cons, Option.map_some, Option.elim] at hI ⊢
      obtain ⟨_, hl⟩ := Option.isSome_iff_exists.1 (hI.2.2 i.toNat (by simp))
      simp only [leaf_reset (leaf_lt hl)]
      rw [hl] at this
      obtain ⟨s', e', h'⟩ := rel_some this
      grind
  obtain ⟨t₃, e₃, h₃, -⟩ := forIn_fold RatchetTree.Same (fun t l => I t (l.map (·.2.removed.toNat)))
    (fun (x : Rfc9420.Sender × Remove) s => x.2.apply s) (fun t x => t.remove x.2.removed.toNat)
    (list.ofType .remove) h₂ (by simpa only [removes_eq] using! i₂) fun x l s t h hI => by
      have := remove h x.2
      simp only [I, leaf_remove] at hI ⊢
      obtain ⟨_, hl⟩ := Option.isSome_iff_exists.1 (hI.2 x.2.removed.toNat (by simp))
      rw [hl] at this
      obtain ⟨s', e', h'⟩ := rel_some this
      grind
  have ext (l : List (Rfc9420.Sender × GroupContextExtensions)) (c : GroupContext) (e : List Rfc9420.Extension)
      (he : c.extensions = e.map (·.second)) :
      ((l.map (·.2.extensions.map (·.second))).foldl (fun c extensions => { c with extensions }) c).extensions =
        (l.foldl (fun _ x => x.2.extensions) e).map Rfc9420.Extension.second := by
    induction l generalizing c e with
    | nil => exact he
    | cons x l ih => exact ih _ _ rfl
  have last := adds_apply (list.ofType .add) h₃ [] (r := applyToTree g.tree list.second) (by
    simp only [applyToTree, adds_eq, updates_eq, removes_eq, List.foldl_filterMap,
        List.foldl_map (l := list.ofType .remove)]
    congr 4; funext t x; unfold φ; cases x.1.leaf_index <;> rfl) rfl
  simp only [Option.bind_assoc] at e₂
  have := ext (list.ofType .group_context_extensions) g.context g₁.context.extensions (h.context ▸ rfl)
  have e : list.apply g₁ = (forIn (list.ofType .add) (t₃, []) fun x s => (Add.apply x.2 s.1).bind fun y =>
      some (.yield (y.1, s.2 ++ [(y.2, x.2.key_package)]))).map fun s =>
        (s.1, (list.ofType .group_context_extensions).foldl (fun _ x => x.2.extensions) g₁.context.extensions,
            s.2) := by
    simp only [Proposals.apply, Option.bind_eq_bind, Option.pure_def]
    erw [List.forIn_pure_yield_eq_foldl, Option.bind_some, e₂, Option.bind_some, e₃, Option.map_eq_bind]; rfl
  rw [e, applyToContext, extensions_eq, this]
  refine ⟨fun r hr => ?_, by simpa using last.2⟩
  obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 hr
  exact ⟨(last.1 s hs).1, rfl, (last.1 s hs).2⟩

end Standards.Rfc9420Second.Agree
