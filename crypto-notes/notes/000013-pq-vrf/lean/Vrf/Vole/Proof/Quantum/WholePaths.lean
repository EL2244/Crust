import Vrf.Vole.Proof.Quantum.PathTools
import Vrf.Vole.Proof.Hide.VeilWhole
/-! # The hidden paths of one tree -/
noncomputable section
namespace Vrf.Vole
open Classical Common Common.Subgaussian Gadget Shape Fintype Function Late
namespace Tr
variable {Z P ι Seed : Type} {V : Z → Type} {I : Z → Prop} {X : P → Seed → Prog Z V (Seed × Seed)} (hid : ι → Prop)
/-- The inner nodes above a hidden leaf, and the others. -/
def shut : Tr P ι → List P
  | leaf _ => []
  | node p l r => if ∀ x ∈ (node p l r).leaves, ¬ hid x then [] else p :: l.shut ++ r.shut
def free : Tr P ι → List P
  | leaf _ => []
  | node p l r => if ∀ x ∈ (node p l r).leaves, ¬ hid x then (node p l r).nodes else l.free ++ r.free
theorem shut_free (t : Tr P ι) : (t.shut hid ++ t.free hid).Perm t.nodes := by
  induction t with
  | leaf x => rfl
  | node p l r hl hr =>
    rw [shut, free]; split
    · rfl
    · rw [nodes, List.cons_append, List.cons_append, List.cons_append]
      refine .cons _ (.trans ?_ (hl.append hr))
      simp only [List.append_assoc]
      exact .append_left _ (List.perm_append_comm_assoc ..)
theorem keys_explain [Inhabited Seed] (u : P ⊕ ι → Seed) (t : Tr P ι) (o) : (t.explain hid u o).1.map Prod.fst = t.shut hid := by
  induction t generalizing o with
  | leaf x => rfl
  | node p l r hl hr => rw [explain, shut]; split <;> simp [hl, hr]
theorem within_grow : ∀ (t : Tr P ι) s, (∀ p ∈ t.nodes, ∀ s, Within I (X p s)) → Within I (t.grow X s)
  | leaf _, _, _ => within_pure _
  | node _ l r, _, h => (h _ (by simp [nodes]) _).bind fun _ => (within_grow l _ fun p m => h p (by simp [nodes, m])).bind fun _ =>
      (within_grow r _ fun p m => h p (by simp [nodes, m])).bind fun _ => within_pure _
theorem within_reveal (h : ∀ p s, Within I (X p s)) : ∀ (t : Tr P ι) s, Within I (t.reveal X hid s)
  | leaf _, _ => within_pure _
  | node _ l r, _ => within_ite (fun _ => within_pure _) fun _ => (h ..).bind fun _ => (within_reveal h l _).bind fun _ =>
      (within_reveal h r _).bind fun _ => within_pure _
theorem within_regrow (t : Tr P ι) (o) (h : ∀ p ∈ t.free hid, ∀ s, Within I (X p s)) : Within I (t.regrow X hid o) := by
  induction t generalizing o with
  | leaf x => exact within_pure _
  | node p l r hl hr =>
    rw [free] at h
    refine within_ite (fun e => ?_) fun e => ?_
    · rw [if_pos e] at h
      cases o.head?
      · exact within_pure _
      · exact .map _ (within_grow _ _ h)
    · rw [if_neg e] at h
      refine (hl _ fun p m => h p (by simp [m])).bind fun y => ?_
      split
      · refine (hr _ fun p m => h p (by simp [m])).bind fun y => ?_
        split <;> exact within_pure _
      · exact within_pure _
end Tr

namespace Whole
variable (F : Whole)
abbrev Pts := Pt (S := F.S) F.R F.X
def paths : Paths F.trees where
  Y := List F.Seed
  U := F.Rest
  shown c := (unif (Fin (size c) → F.Seed)).map List.ofFn
  rest := unif _
  short c := size c ≤ F.cap
  opening c := (unif (Fin (size c) → F.Seed)).map List.ofFn
  base c y u := (hidden (Classical.arbitrary _) c y u).1
  shift _ _ := .refl _
  opens _ _ y := y
  nodes σ c y u := (hidden σ c y u).2
  seed c _ u i := u (.inr ⟨i, part c i⟩)
variable {F}
theorem hidden_shut {σ c o} {u : F.Rest} {z} (h : (hidden σ c o u).2 z ≠ none) :
    ∃ p ∈ F.tree.1.shut (hid c) ++ F.tree.2.shut (hid c), z = .node σ p (u.at (.inl p)) := by
  cases z with
  | node σ' p s =>
    have e : σ' = σ ∧ s = u.at (.inl p) := by by_contra n; exact h (if_neg n)
    refine ⟨p, ?_, by rw [e.1, e.2]⟩
    have := fun n => h ((if_pos e).trans n)
    rw [← Tr.keys_explain _ u.at _ o, ← Tr.keys_explain _ u.at _ (F.tree.1.explain (hid c) u.at o).2, ← List.map_append]
    by_contra n
    exact this (List.lookup_eq_none_iff.2 fun y m => bne_iff_ne.2 fun e => n (e ▸ List.mem_map_of_mem m))
  | _ => exact (h rfl).elim
theorem shut_parts (c : F.G.Chal) : ((F.tree.1.shut (hid c) ++ F.tree.2.shut (hid c)) ++
    (F.tree.1.free (hid c) ++ F.tree.2.free (hid c))).Perm (F.tree.1.nodes ++ F.tree.2.nodes) := by
  refine .trans ?_ ((Tr.shut_free (hid c) _).append (Tr.shut_free (hid c) _))
  simp only [List.append_assoc]
  exact .append_left _ (List.perm_append_comm_assoc ..)
theorem regrow_off (σ c) (o y : List F.Seed) (u : F.Rest) :
    Within (fun z => z.isNode σ ∧ (hidden σ c y u).2 z = none) (F.trees.regrow σ c o) := by
  have off : ∀ p ∈ F.tree.1.free (hid c) ++ F.tree.2.free (hid c), ∀ s,
      Within (fun z : F.Pts => z.isNode σ ∧ (hidden σ c y u).2 z = none) (at' (S := F.S) (X := F.X) (.node σ p s)) :=
    fun p m s => within_call ⟨rfl, by
      by_contra n
      obtain ⟨p', m', e⟩ := hidden_shut n
      cases e
      exact List.disjoint_of_nodup_append ((shut_parts c).nodup_iff.2 F.formed.2.2) m' m⟩
  refine within_ite (fun _ => within_pure _) fun _ =>
    (Tr.within_regrow _ _ _ fun p m => off p (List.mem_append_left _ m)).bind fun y => ?_
  split
  · refine (Tr.within_regrow _ _ _ fun p m => off p (List.mem_append_right _ m)).bind fun y => ?_
    split <;> exact within_pure _
  · exact within_pure _
theorem rest_hit (σ c) (y : List F.Seed) (z : F.Pts) :
    mean (unif F.Rest) (fun u => ind (∃ t, F.paths.hid σ c y u t z ≠ none)) ≤ .ofReal (1 / card F.Seed) := by
  cases z with
  | node σ' p s =>
    have at_ (u t) (e : F.paths.hid σ c y u t (.node σ' p s) ≠ none) :
        ∃ m : p ∈ F.tree.1.nodes ++ F.tree.2.nodes, s = u (.inl ⟨p, m⟩) := by
      obtain ⟨p', m, e'⟩ := hidden_shut (σ := σ) (c := c) (o := y) (u := u) (z := .node σ' p s)
        fun n => e (congrArg (Option.or · none) n)
      cases e'
      have m' := (shut_parts c).subset (List.mem_append_left _ m)
      exact ⟨m', dif_pos m'⟩
    by_cases m : p ∈ F.tree.1.nodes ++ F.tree.2.nodes
    · exact mean_hit (.inl ⟨p, m⟩) fun u u' _ ⟨t, e⟩ ⟨t', e'⟩ => (at_ u t e).2.symm.trans (at_ u' t' e').2
    · exact mean_le _ fun u _ => (ind_neg fun ⟨t, e⟩ => m (at_ u t e).1).trans_le zero_le
  | leaf σ' i j s =>
    have at_ (u t) (e : F.paths.hid σ c y u t (.leaf σ' i j s) ≠ none) : s = u (.inr ⟨i, part c i⟩) := by
      by_contra n; exact e (if_neg fun h => n h.2.2)
    exact mean_hit (.inr ⟨i, part c i⟩) fun u u' _ ⟨t, e⟩ ⟨t', e'⟩ => (at_ u t e).symm.trans (at_ u' t' e')
  | _ => exact mean_le _ fun _ _ => (ind_neg fun ⟨_, e⟩ => e rfl).trans_le zero_le

theorem paths_ok (h : WholeOpens) [Fintype F.Pts] : F.paths.Ok (1 / card F.Seed) where
  grow σ a δ := (Tr.within_grow _ _ fun _ _ _ => by exact within_call rfl).bind fun _ =>
    (Tr.within_grow _ _ fun _ _ _ => by exact within_call rfl).bind fun _ => within_pure _
  reveal σ a δ c := within_ite (fun _ => within_pure _) fun _ => (Tr.within_reveal _ (fun _ _ => by exact within_call rfl) ..).bind fun _ =>
    (Tr.within_reveal _ (fun _ _ => by exact within_call rfl) ..).bind fun _ => within_pure _
  regrow σ c o := (regrow_off σ c o o fun _ => default).mono fun _ => And.left
  own σ c y u z n := by
    by_contra e
    obtain ⟨p, -, rfl⟩ := hidden_shut e
    exact n rfl
  long c n g σ a δ := (h F σ c δ).1 (not_le.1 n) a g
  opening δ _ := PMF.map_id _
  law σ c s := ext_mean fun φ => by
    let ψ (r : (F.Seed × F.Seed) × Option (List F.Seed) × Ov (S := F.S) F.X F.R) := mean (pi Pt.law) fun g => φ (r.1, fill r.2.2 g)
    have := congrArg (mean · ψ) ((h F σ c 0).2 s).1
    simp only [paths, mean_bind, mean_map]
    refine .trans (.trans ?_ this.symm) ((mean_bind ..).trans (mean_congr _ fun a _ =>
      (mean_map ..).trans (lazy_fill Pt.law _ _ fun g => φ (a, g))))
    rw [mean_bind]
    exact mean_congr _ fun _ _ => by rw [mean_map]; rfl
  unread σ δ c y _ u g _ := (regrow_off σ c _ y u).2 _ _ fun z hz => by simp only [Late.fill, paths, hz.2, Option.getD_none]
  opened σ δ c y m u g s e := by
    obtain ⟨o, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    have := ((h F σ c δ).2 s).2 _ u g (List.length_ofFn (f := o)) e
    exact ⟨this.1, this.2.1, this.2.2, fun _ _ => Subsingleton.elim (α := Empty → F2) _ _⟩
  before σ c z _ := mean_le _ fun y _ => rest_hit σ c y z
theorem paths_afterAny (C) (K : Faker (wholeOps F.G F.z F.tree F.cap C F.sa F.co)) : F.paths.After K ⟨fun _ _ => none, fun _ _ _ => none⟩
    (1 / card F.Seed) where
  own _ _ _ := rfl
  after m _ y _ _ _ g z := le_trans (mean_ind_mono _ fun _ _ e => ⟨_, fun n => e (congrArg (Option.getD · (g z)) n)⟩)
    (rest_hit m.σ m.c y z)
end Whole
theorem Whole.paths_after {F : Whole} [Fintype (Pt (S := F.S) F.R F.X)] (C d n) : F.paths.After (wholeFaker F.G F.z F.tree F.cap C d n F.sa F.co)
    ⟨fun _ _ => none, fun _ _ _ => none⟩ (1 / Fintype.card F.Seed) := Whole.paths_afterAny ..
theorem wholePaths : WholePaths := fun F _ => ⟨F.paths, rfl, rfl, Whole.paths_ok wholeOpens, Whole.paths_afterAny⟩
end Vrf.Vole
