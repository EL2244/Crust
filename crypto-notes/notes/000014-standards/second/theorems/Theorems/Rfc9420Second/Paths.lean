import Theorems.Rfc9420Second.Framing
import Mathlib.Logic.Function.Iterate

/-! The two texts of RFC 9420 agree on update paths. -/
namespace Standards.Rfc9420Second.Agree
open Rfc9420 Rfc8032
open Rfc9846 (uint32)
variable {α β γ : Type} (C : Rfc9420.Suite) {d : Nat} {t₁ : Rfc9420.Tree d} {t : Tree}

/-- 2.1: when a computation in `Option` has a result. -/
@[simp] theorem guard_eq_some {p : Prop} [Decidable p] {u : Unit} : (guard p : Option Unit) = some u ↔ p := by
  unfold guard; split <;> simp [*]

@[simp] theorem failure_eq : (failure : Option α) = none := rfl

theorem mapM_eq_some {f : α → Option β} {l : List α} {r : List β} : l.mapM f = some r ↔ l.map f = r.map some := by
  induction l generalizing r <;> cases r <;> simp [Option.bind_eq_some_iff, *]

theorem length_of_mapM {f : α → Option β} {l : List α} {r : List β} (h : l.mapM f = some r) : r.length = l.length := by
  simpa using (congrArg List.length (mapM_eq_some.1 h)).symm

theorem exactly_eq_some {n : Nat} {X : Bytes} {x} : (Rfc9420Second.exactly n X).toOption = some x ↔ X = x.toList := by
  unfold Rfc9420Second.exactly; split
  · subst n; simp [← Vector.toList_inj, eq_comm]
  · simp; rintro rfl; simp at *

theorem rel_iff {R : α → β → Prop} {x : Option α} {y : Option β} :
    Option.Rel R x y ↔ (∀ a, x = some a → ∃ b, y = some b ∧ R a b) ∧ ∀ b, y = some b → x.isSome := by
  cases x <;> cases y <;> simp

theorem rel_bind {δ : Type} {R : α → β → Prop} {Q : γ → δ → Prop} {x y} {f : α → Option γ} {g : β → Option δ}
    (h : Option.Rel R x y) (hf : ∀ a b, x = some a → y = some b → R a b → Option.Rel Q (f a) (g b)) :
    Option.Rel Q (x.bind f) (y.bind g) := by cases h <;> simp_all

theorem rel_bind_same {Q : β → γ → Prop} {x : Option α} {f : α → Option β} {g : α → Option γ}
    (hf : ∀ a, x = some a → Option.Rel Q (f a) (g a)) : Option.Rel Q (x.bind f) (x.bind g) := by
  cases x <;> simp_all

theorem mapM_map_right (f : α → Option β) (g : β → γ) (l : List α) :
    (l.mapM fun a => (f a).map g) = (l.mapM f).map (List.map g) := by
  induction l <;> simp [*, Option.bind_map, Option.map_bind]

@[simp] theorem value_map (f : α → β) (x : Signing α) : (f <$> x).value = x.value.map f := by
  rcases x with _ | _ | _ <;> rfl

instance : LawfulMonad Rfc9420.Signing := .mk' _ (by rintro _ ⟨_ | _ | _⟩ <;> rfl) (fun _ _ => rfl)
  (by rintro _ _ _ ⟨_ | _ | _⟩ _ _ <;> rfl)

@[simp] theorem join_map (f : α → β) (x : Rfc9420.Signing α) : (f <$> x).run.join = x.run.join.map f := by
  rcases x with _ | _ | _ <;> rfl

@[simp] theorem join_mapM (f : α → Rfc9420.Signing β) (l : List α) :
    (l.mapM f).run.join = l.mapM fun a => (f a).run.join := by 
  induction l <;> simp [*, Option.map_eq_bind]

/-- 7.4: the next path secret, which always exists. -/
def next (s : C.Secret) : C.Secret :=
  (Rfc9420.DeriveSecret C s (ascii "path")).get (DeriveSecret_isSome C s _ (by decide))

theorem next_eq (s : C.Secret) : Rfc9420.DeriveSecret C s (ascii "path") = some (next C s) := by simp [next]

theorem path_secret (s : C.Secret) (n : Nat) : path_secret C s n = some ((next C)^[n] s).toList := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Rfc9420.path_secret, ih, next_eq, Function.iterate_succ_apply']

theorem pathSecrets (s : C.Secret) (n : Nat) :
    pathSecrets C.second s n = .ok ((List.range n).map ((next C)^[·] s), (next C)^[n] s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp [eq_ok, Rfc9420Second.pathSecrets, DeriveSecret, next_eq, ih, List.range_succ_eq_map, Function.comp_def]

theorem nodePair (s : C.Secret) : (nodePair C.second s).toOption = (nodeKeyPair C s).map Prod.swap := by
  simp [Rfc9420Second.nodePair, nodeKeyPair, DeriveSecret, DeriveKeyPair, Option.map_bind]

private theorem check_each (f : Nat → Option (β × Bytes)) (key : α → Option Bytes) (l : List α) (n : Nat) :
    ((l.zipIdx n).mapM fun x => (f x.2).bind fun p => (guard (key x.1 = some p.2) : Option Unit).bind fun _ =>
      some p.swap) = (l.mapM key).bind fun keys =>
        ((List.range' n keys.length).mapM fun i => (f i).map Prod.swap).bind fun pairs =>
          (guard (pairs.map (·.1) = keys) : Option Unit).bind fun _ => some pairs := by
  induction l generalizing n with
  | nil => simp
  | cons a l ih =>
    simp only [List.zipIdx_cons, List.mapM_cons, ih]
    ext (_ | ⟨⟨_, _⟩, _⟩) <;> simp [Option.bind_eq_some_iff, List.range'_succ]
    grind

/-- 7.5. -/
theorem recover (t₁ : Rfc9420.Tree d) (path : List (Step d)) (h : path ≠ []) (secret : Bytes) :
    ((path.mapM fun x => t₁.encryption_key ⟨x.node⟩).bind fun keys => (recover C.second secret keys).toOption).map
      (fun r => (r.1, r.2.toList)) = derivePrivateKeys C t₁ path secret := by
  have each := check_each (fun n => Rfc9420.path_secret C secret n >>= nodeKeyPair C)
    (fun x : Step d => t₁.encryption_key ⟨x.node⟩) path 0
  simp only [Option.bind_eq_bind, Option.bind_assoc, Prod.swap] at each
  simp only [derivePrivateKeys, Option.bind_eq_bind, Option.pure_def, each, Rfc9420Second.recover]
  cases hk : path.mapM fun x => t₁.encryption_key ⟨x.node⟩ with
  | none => rfl
  | some keys =>
    have := length_of_mapM hk
    cases hs : (Rfc9420Second.exactly C.KDF.Nh secret).toOption with
    | none =>
      obtain ⟨n, hn⟩ : ∃ n, keys.length = n + 1 := ⟨path.length - 1, by have := List.length_pos_iff.2 h; omega⟩
      simp [hs, hn, List.range'_succ, Rfc9420.path_secret, nodeKeyPair, DeriveSecret_bytes C secret]
    | some s =>
      obtain rfl := exactly_eq_some.1 hs
      simp [hs, pathSecrets, path_secret, nodePair, this, List.range_eq_range', List.mapM_map, Function.comp_def,
        Option.map_eq_bind, Option.bind_assoc]

theorem forIn_check (l : List α) (f : α → PUnit → Option (ForInStep PUnit)) (p : α → Prop) [DecidablePred p]
    (h : ∀ x ∈ l, f x ⟨⟩ = (guard (p x) : Option Unit).map .yield) : forIn l ⟨⟩ f = guard (∀ x ∈ l, p x) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.forIn_cons, h a (by simp)]
    by_cases p a <;> simp [*, guard, ih fun x hx => h x (by simp [hx])]

private theorem find_step {σ ν ρ : Type} (p : σ → Bool) (R : σ → Option ρ) (F : ρ → ν → List σ → Option α)
    (steps : List σ) (nodes : List ν) (rows : List ρ) (hl : steps.length = nodes.length)
    (hr : steps.map R = rows.map some) :
    ((steps.findIdx? p).bind fun i => (rows.zip nodes)[i]?.bind fun x => F x.1 x.2 (steps.drop i)) =
      let l := (steps.zip nodes).dropWhile (!p ·.1)
      l.head?.bind fun x => (R x.1).bind fun row => F row x.2 (l.map (·.1)) := by
  induction steps generalizing nodes rows with
  | nil => simp
  | cons s steps ih =>
    rcases nodes with _ | ⟨n, nodes⟩ <;> rcases rows with _ | ⟨r, rows⟩ <;> simp at hl hr
    cases hp : p s
    · simpa [List.findIdx?_cons, hp, Option.bind_map, Function.comp_def] using ih nodes rows hl hr.2
    · simp [List.findIdx?_cons, hp, hr.1, List.map_fst_zip, hl]

private theorem lengths {σ ν ρ : Type} (R : σ → Option ρ) (f : ν → Nat) (g : ρ → Nat) (steps : List σ) (nodes : List ν)
    (hl : steps.length = nodes.length) : (∀ x ∈ steps.zip nodes, ∃ row ∈ R x.1, f x.2 = g row) ↔
      ∃ rows ∈ steps.mapM R, nodes.map f = rows.map g := by
  induction steps generalizing nodes <;> cases nodes <;> simp [Option.bind_eq_some_iff] at hl ⊢
  grind [Option.mem_def]

theorem decryptPath (h : t₁.Same t) (L me : Rfc9420.Leaf d) (added : List uint32) (context : Rfc9420.GroupContext)
    (path : Rfc9420.UpdatePath) (keys : PrivateKeys C) (merged : (t₁.filteredDirectPath L).map
      (fun x => t₁.encryption_key ⟨x.node⟩) = path.nodes.map fun n => some n.encryption_key) :
    (decryptPath C.second t L.index (numbers added) context.second path.second me.index keys).toOption.map
      (fun r => (r.1, r.2.toList)) =
      decryptPathSecrets C t₁ L me (added.filterMap (Place.leaf d)) context path keys := by
  have hl : (t₁.filteredDirectPath L).length = path.nodes.length := by simpa using congrArg List.length merged
  simp only [decryptPathSecrets, Rfc9420Second.decryptPath, decryptSecret, toOption_bind, recipients h, meeting h,
    toOption_orElse, toOption_require, toOption_pure, groupContext.write]
  generalize Rfc9420.recipients t₁ (added.filterMap (Place.leaf d)) = R
  rw [forIn_check _ _ (fun x => ∃ row ∈ R x.1, x.2.encrypted_path_secret.length = row.length)
    fun x _ => by cases R x.1 <;> simp [guard, Option.map_eq_bind]]
  simp only [lengths R (·.encrypted_path_secret.length) (·.length) _ _ hl]
  cases hr : (t₁.filteredDirectPath L).mapM R with
  | none => simp [guard]
  | some rows =>
    have := find_step (fun x => me ∈ x.copathChild.leaves) R (fun row node steps =>
      ((row.zip node.encrypted_path_secret).findSome? fun x => (keys.lookup x.1).map (·, x.2)).bind fun x =>
        (write context).bind fun c => (Rfc9420.DecryptWithLabel C x.1 (ascii "UpdatePathNode") c x.2.kem_output
          x.2.ciphertext).bind (derivePrivateKeys C t₁ steps)) _ _ _ hl (mapM_eq_some.1 hr)
    simp [← this, UpdatePath.second, UpdatePathNode.second, Function.comp_def, Option.map_bind, Option.bind_assoc]
    refine Option.bind_congr fun _ _ => Option.bind_congr fun i hi => ?_
    have rest (secret) := recover C t₁ (List.drop i (t₁.filteredDirectPath L))
      (by simpa using (List.findIdx?_eq_some_iff_getElem.1 hi).1) secret
    rw [mapM_eq_some.2 (by rw [List.map_drop, merged, List.map_drop, List.map_map]; rfl)] at rest
    have find (l : List (Bytes × Rfc9420.HPKECiphertext)) :
        l.findSome? (fun x => (keys.lookup x.1).map (·, x.2.second)) =
          (l.findSome? fun x => (keys.lookup x.1).map (·, x.2)).map fun x => (x.1, x.2.second) := by
      rw [List.map_findSome?]; simp [Function.comp_def]
    simp only [← funext rest, List.zip_map_right, List.findSome?_map, Function.comp_def, Option.bind_map, Prod.map,
      List.getElem?_map, id, find, DecryptWithLabel, Option.bind_some]

/-- 7.5: what the two texts return for a new path. -/
structure Updated.Same (secret : C.Secret) (L : Rfc9420.Leaf d) (r₁ : Rfc9420.Tree d × Rfc9420.LeafNode × PrivateKeys C)
    (u : Updated C.second) : Prop where
  tree : r₁.1.Same u.tree
  leaf : u.leaf_node = r₁.2.1.second
  keys : u.leaf_pair :: u.node_pairs = r₁.2.2
  secrets : u.path_secrets = (List.range (r₁.1.filteredDirectPath L).length).map ((next C)^[·] secret)
  commit : u.commit_secret = (next C)^[(r₁.1.filteredDirectPath L).length] secret
  path : (r₁.1.filteredDirectPath L).map (fun x => r₁.1.encryption_key ⟨x.node⟩) = u.node_pairs.map (some ·.1)

theorem updatePath (h : t₁.Same t) (L : Rfc9420.Leaf d) (l : Rfc9420.LeafNode) (group_id : Bytes) (sk)
    (secret : C.Secret) (r r' encap) :
    Option.Rel (Updated.Same C secret L) (updateDirectPath C t₁ L l group_id sk secret r r').run.join
      (updatePath C.second t group_id L.index ⟨some secret, r, l.second.fields, (sk, r'), encap⟩).value := by
  simp [updateDirectPath, Rfc9420Second.updatePath, pathSecrets, path_secret, filteredCopath h, nodePair,
    List.mapM_map, Function.comp_def, mapM_map_right, Option.bind_map, Suite.keyPair]
  refine rel_bind_same fun pairs hp => rel_bind (newPath C h L _) fun r₁ ⟨nodes, hash⟩ _ hn ⟨e, same⟩ =>
    rel_bind_same fun pair _ => ?_
  obtain rfl : hash = r₁.2 := e
  erw [leaf_sign C { l with
    encryption_key := (C.KEM.SerializePublicKey pair.2).toList, leaf_node_source := .commit, select := r₁.2 }]
  generalize Option.join _ = x
  rcases x with _ | a <;> simp
  have ⟨copath, keys⟩ := withPath_keys (h.depth ▸ (index_lt L).1) (eq_ok.2 hn) a.second
  have len := congrArg List.length copath
  simp only [filteredCopath (same a), filteredCopath h, List.length_map] at len
  refine ⟨same a, rfl, rfl, by rw [len], by rw [len], ?_⟩
  simpa [filteredDirectPath (same a), Function.comp_def, ← key (same a), AnyPlace.second] using keys

private theorem encrypt_each {σ ρ κ : Type} (R : σ → Option ρ) (key : σ → Option Bytes) (s : Nat → γ)
    (G : ρ → γ → Bytes → Nat → Option α) (steps : List σ) (pairs : List (Bytes × κ)) (n : Nat)
    (h : steps.map key = pairs.map (some ·.1)) :
    ((steps.mapM R).bind fun rows => ((rows.zip (((List.range' n steps.length).map s).zip pairs)).zipIdx n).mapM
      fun a => G a.1.1 a.1.2.1 a.1.2.2.1 a.2) =
      (steps.zipIdx n).mapM fun x => (R x.1).bind fun row => (key x.1).bind (G row (s x.2) · x.2) := by
  induction steps generalizing n pairs <;> cases pairs <;> simp at h ⊢
  rename_i ih _ _
  simp only [← ih _ _ h.2, h.1, List.range'_succ]
  ext; simp [Option.bind_eq_some_iff]; grind

theorem encryptPath {secret L r₁} {u : Updated C.second} (h : Updated.Same C (d := d) secret L r₁ u)
    (added : List uint32) (context : Rfc9420.GroupContext) (encap) :
    (encryptPath C.second u L.index (numbers added) context.second encap).toOption =
      (write context).bind fun _ => (encryptPathSecrets C r₁.1 L (added.filterMap (Place.leaf d)) context secret
        encap).map fun nodes => UpdatePath.second ⟨r₁.2.1, nodes⟩ := by
  simp [Rfc9420Second.encryptPath, encryptPathSecrets, groupContext.write, recipients h.tree, path_secret, h.secrets,
    EncryptWithLabel, List.range_eq_range']
  refine Option.bind_congr fun c hc => ?_
  have := encrypt_each (Rfc9420.recipients r₁.1 (added.filterMap (Place.leaf d))) _ ((next C)^[·] secret)
    (fun row s key i => (row.zipIdx.mapM fun x => (Rfc9420.EncryptWithLabel C x.1 (ascii "UpdatePathNode") c s
      (encap i x.2)).map (·.second)).map (UpdatePathNode.mk key)) _ _ 0 h.path
  erw [← Option.map_bind, this, ← Option.map_map (UpdatePath.mk r₁.2.1.second) (List.map UpdatePathNode.second),
    ← mapM_map_right, h.leaf]
  congr 2; funext x
  simp only [hc, mapM_map_right]
  ext; simp [Option.bind_eq_some_iff, UpdatePathNode.second]; grind

end Standards.Rfc9420Second.Agree
