import Vrf.Transparency.Proof.Bytes.Hide.Spread
import Vrf.Transparency.Proof.Bytes.Crate
/-! # The veil of a statement of the crate -/
noncomputable section
namespace Vrf.Transparency.Bytes
open Classical Common Vrf.Vole Vrf.Vole.Gadget Vrf.Vole.Shape Vrf.Vole.Sound Function
open Fintype (card)
open scoped ENNReal
variable {cap cn : ℕ}

section Any
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {Z : Type} {V : Z → Type} (O : Ops R Z V) {g : (z : Z) → V z}
theorem only_labels {A : Z → Prop} {σ} (a : ∀ c o, Only A (O.T.regrow σ c o)) (b : ∀ i j s, Only A (O.leaf σ i j s)) (π) : Only A (O.labels σ π) := by
  refine only_bind (a ..) fun y => ?_
  rcases y with _ | y
  · trivial
  · exact only_bind (only_allD fun _ => only_ite (fun _ => trivial) fun _ => b ..) fun _ => trivial
end Any
theorem only_H {A : Pt → Prop} {z} (n) (h : A z := by rfl) : Only A (H (cap := cap) n z) := only_map _ (only_call h)
theorem mem_opening {c o} {x : Item cap} (h : o ∈ ((x.F.faker cn).opening c).support) : List.length o = Form.seeds c := by
  obtain ⟨f, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h; exact List.length_ofFn ..
theorem sc_known {α : Type} {T : Tb cap} {z v} (h : T z = some v) (f : Fin (2 ^ cap) → α) (P : α → Run cap Prop) :
    sc (law cap) ((f <$> call (R := Ans cap) z) >>= P) T = sc (law cap) (P (f v)) T := by
  rw [sc_bind, mean_lawWith_map, lawWith_call, ro_some _ h, mean_pure]
namespace Item
variable (x : Item cap)
theorem only_regrow {A : Pt → Prop} (σ : Word 128) (h : ∀ p s, A (.tree σ p s)) (c o) : Only A (x.O.T.regrow σ c o) := by
  have hX (p s) : Only A (Form.children (cap := cap) σ p s) := only_map _ (only_H _ (h ..))
  refine only_ite (fun _ => trivial) fun _ => only_bind (Tr.only_regrow _ _ (fun p _ => hX p) _) fun y => ?_
  rcases y with _ | ⟨x, l⟩
  · trivial
  · refine only_bind (Tr.only_regrow _ _ (fun p _ => hX p) _) fun y => ?_
    rcases y with _ | ⟨x, l⟩ <;> trivial
theorem val_leaf (g : Full cap) (σ i j s) : val g (x.O.leaf σ i j s) = x.tapeOf i (g (.leaf σ (num (.inr ⟨i, j⟩)) s)) := rfl
theorem install_at (p : Fin (2 ^ 32) → Fin (2 ^ cap)) (h : ℕ × K) {i} (hi : i < 2 ^ 32) :
    (x.F.faker cn).install p h (.last h.1 i) = some (p (.ofNat _ i)) := if_pos ⟨rfl, hi⟩
theorem put_install (p : Fin (2 ^ 32) → Fin (2 ^ cap)) (h : ℕ × K) :
    Vole.put (V := Ans cap) (fun i : Fin (2 ^ 32) => Pt.last h.1 i) p = (x.F.faker cn).install p h := by
  funext z
  by_cases c : ∃ i : Fin (2 ^ 32), z = .last h.1 i
  · obtain ⟨i, rfl⟩ := c
    rw [x.install_at p h i.2, show Fin.ofNat _ i.val = i from Fin.ext (Nat.mod_eq_of_lt i.2)]
    exact put_at (V := Ans cap) (pt := fun i : Fin (2 ^ 32) => Pt.last h.1 i) (fun _ _ e => Fin.ext (Pt.last.inj e).2) p i
  · exact (putOn_off _ fun i _ e => c ⟨i, e.symm⟩).trans (by_contra fun n => let ⟨i, a, b⟩ := install_ne (Ne.symm n); c ⟨⟨i, b⟩, a⟩)
variable {x} in
theorem found_ok {p i c} (h : (x.F.faker cn).found p = some (i, c)) : c ≠ 0 ∧ Form.seeds c ≤ 106 := by
  obtain ⟨k, -, e⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨e, s⟩ := Option.filter_eq_some_iff.1 e
  unfold Form.pass at e
  split at e <;> cases e
  exact ⟨‹_ ∧ _›.2, of_decide_eq_true s⟩
theorem search (hn : cn ≤ 2 ^ 32) {g : Full cap} {p h i c σ a o} (e : Extends g ((x.F.faker cn).install p h))
    (hf : (x.F.faker cn).found p = some (i, c)) (ho : val g (x.O.T.reveal σ a 0 c) = some o) :
    val g (x.F.find σ a h.1 (List.range cn)) = some (i, c, o) := by
  refine (val_find x ..).trans ?_
  have key (l : List ℕ) (hl : ∀ k ∈ l, k < 2 ^ 32) (hf : (l.findSome? fun i => (Form.pass i ((p (.ofNat _ i)).val % 2 ^ 137)).filter
      (Form.seeds ·.2 ≤ 106)) = some (i, c)) : (l.findSome? fun i => (Form.pass i ((g (.last h.1 i)).val % 2 ^ 137)).bind fun y =>
        (val g (x.O.T.reveal σ a 0 y.2)).map (y.1, y.2, ·)) = some (i, c, o) := by
    induction l with
    | nil => cases hf
    | cons k l ih =>
      rw [List.findSome?_cons] at hf ⊢
      rw [e _ _ (x.install_at p h (hl k (.head _)))]
      have ih := ih fun k m => hl k (.tail _ m)
      rcases e : Form.pass k ((p (.ofNat _ k)).val % 2 ^ 137) with _ | y <;> rw [e] at hf
      · exact ih hf
      by_cases s : Form.seeds y.2 ≤ 106
      · rw [Option.filter_some, if_pos (decide_eq_true s)] at hf
        cases hf; rw [Option.bind_some, ho]; rfl
      · rw [Option.filter_some, if_neg (by simpa using s)] at hf
        rw [Option.bind_some, show val g (x.O.T.reveal σ a 0 y.2) = none from congrArg (val g) (if_pos (not_le.1 s))]
        exact ih hf
  exact key _ (fun k m => (List.mem_range.1 m).trans_le hn) hf
theorem grown (hc : 256 ≤ cap) (σ : Word 128) (c : G.Chal) (P : Word 128 × Word 128 → Run cap Prop) (T : Tb cap) (D : Pt → Prop) (hD : ∀ z, T z ≠ none → D z) :
    mean (unif (Word 128)) (fun ρ => sc (law cap) (Form.children σ 1 ρ >>= P) T) ≤
      mean ((unif (Fin (Form.seeds c) → Word 128)).map List.ofFn) fun o => mean (unif (Twig cap)) fun u =>
      if ∃ z, nodesTo 22528 σ (Way c) (blend c o u.1) u.2 z ≠ none ∧ D z then 1 else
        sc (law cap) (P (read (blend c o u.1) 2, read (blend c o u.1) 3)) (atop T (nodesTo 22528 σ (Way c) (blend c o u.1) u.2)) := by
  refine (tree_ahead hc σ (fun p h => (Way.range c h).1) (fun ρ => Form.children σ 1 ρ >>= P) hD 22528 le_rfl).trans ?_
  rw [mean_blend c, mean_map]
  refine mean_mono _ fun o _ => ?_
  rw [mean_unif_prod]
  refine mean_mono _ fun u _ => mean_mono _ fun fl _ => ?_
  generalize blend c (List.ofFn o) u = v
  split
  · next b =>
    obtain ⟨p, a, b, d⟩ := b
    exact (if_pos ⟨.tree σ p (read v p).val, (congrArg (· ≠ none) (if_pos ⟨rfl, a, b, rfl⟩)).mpr (Option.some_ne_none _), d⟩).ge
  split
  · exact sc_le_one ..
  · refine (sc_known (atop_some (if_pos ⟨rfl, by omega, way_one c, rfl⟩)) kidsOf P).le.trans_eq ?_
    rw [(even_kids hc).lift_part]
variable {x} (pl : x.Plain) (hc : x.F.tape + 256 ≤ cap) (hn : cn ≤ 2 ^ 32)
def veil : Veil x.O (x.F.faker cn) x.s where
  short c := Form.seeds c ≤ 106
  root σ := Form.children σ 1
  top c o u := (read (blend c o u.1) 2, read (blend c o u.1) 3)
  nodes σ c o u := nodesTo 22528 σ (Way c) (blend c o u.1) u.2
  leafPt σ c u i := .leaf σ (num (.inr ⟨i, part c i⟩)) (read u.1 (num (.inr ⟨i, part c i⟩))).val
  seed c u i := read u.1 (num (.inr ⟨i, part c i⟩))
  tape := x.tapeOf
  labelPt := x.labelPt
  hash := x.hashOf
  note := id
  spot h z := ∃ i, z = .last h.1 i ∧ i < 2 ^ 32
  find σ a h := x.F.find σ a h.1 (List.range cn)
  a := x.cols
  b := x.reqs
  fair := pl.fair
  early := pl.early
  root_only _ _ := only_map _ (only_H _)
  grow_only _ _ _ := only_bind (Tr.only_grow _ (fun _ _ _ => only_map _ (only_H _)) _) fun _ =>
    only_bind (Tr.only_grow _ (fun _ _ _ => only_map _ (only_H _)) _) fun _ => trivial
  regrow_only σ := x.only_regrow σ fun _ _ => rfl
  leaf_only _ _ _ _ := only_map _ (only_H _)
  leaf_val g σ c u i := x.val_leaf g σ i (part c i) _
  hash_val g σ t e l := val_hash x g σ t e l
  even_tape i E := (x.even_tape hc i E).trans (frac_inst ..)
  even_hash E := (x.even_hash (by unfold Form.tape at hc; omega) E).trans (frac_inst ..)
  leaf_inj _ c _ i j e := congrArg Sigma.fst (Bytes.leaf_inj (y := ⟨i, part c i⟩) (y' := ⟨j, part c j⟩) (Pt.leaf.inj e).2.1)
  label_inj _ _ _ _ e := (x.labelPt_inj e).1
  nodes_sort _ _ _ _ _ h := by obtain ⟨_, -, -, rfl⟩ := nodesTo_ne h; rfl
  leaf_sort _ _ _ _ := rfl
  label_sort _ _ _ := rfl
  spot_sort _ _ := by rintro ⟨_, rfl, -⟩; rfl
  found_ok _ _ _ := found_ok
  search _ _ _ _ _ _ _ δ _ e hf ho := x.search hn e hf (Subsingleton.elim (α := Empty → F2) δ 0 ▸ ho)
  find_plain _ _ _ := (pl.find ..).1
  install_ne _ _ _ := install_ne
  install_law p h T hT := (sc_put (V := Ans cap) p (pt := fun i : Fin (2 ^ 32) => Pt.last h.1 i) (fun _ _ e => Fin.ext (Pt.last.inj e).2)
    fun i => hT _ ⟨i, rfl, i.2⟩).trans ((mean_unif_inst _).trans
      (congrArg (mean _) (funext fun y => congrArg (fun H => sc (law cap) p (atop T H)) (x.put_install y h))))
  grown σ c _ := grown (by omega) σ c
  opens σ δ c u g h o m e := by
    have := opens (by omega) x h e δ
    rw [blend_cover c (mem_opening m)] at this
    exact ⟨this.1, this.2.1, fun i => (this.2.2 i).trans (blend_off c (leaf_off c i))⟩
  regrows σ c h o m := regrows x σ h (mem_opening m)
  head := inferInstanceAs (Subsingleton (Empty → F2))
  left := ⟨fun _ _ => funext fun i => (i.2 trivial).elim⟩
  note_val _ _ _ := rfl
  note_plain σ π := (pl.fair.labels σ π).1
def neat : (veil pl hc hn).Neat :=
  have st (k h m) : Only (·.sort = 4) (Form.step (cap := cap) (z := x.z) k h m) := only_ite (fun _ => trivial) fun _ => only_map _ (only_H _)
  { first _ _ _ := only_bind ((only_of_calls (pl.2 (fun z => decide (z.sort ≠ 4)) (fun _ _ => rfl) fun _ => rfl)).mono fun z h => by simpa using h)
      fun _ => only_map _ (only_H _)
    one _ := only_map _ (only_all fun _ => only_map _ (only_H _))
    second _ _ _ _ := only_bind (only_H _) fun _ => st ..
    ask _ _ := trivial
    next _ _ _ := st ..
    chi h := only_all (f := fun k : x.L.rel.NH => (Math.Gf.ofWord : ℕ → K) <$> H 128 (.weight h.1 (x.F.con k))) fun _ => only_map _ (only_H _)
    hash _ _ _ _ := only_map _ (only_H _)
    note σ π := only_labels x.O (x.only_regrow σ fun _ _ => zero_le_one) (fun _ _ _ => only_map _ (only_H _ le_rfl)) π
    pt h a a0 := .third h.1 (a0.word :: words a)
    digest v := (v.val % 2 ^ 256, 0)
    key h := h.1
    third _ _ _ := rfl
    pt_inj _ _ _ _ _ e := words_inj (List.cons.inj (Pt.third.inj e).2).2
    pt_sort _ _ _ := rfl
    spread n := by
      have := frac_field (a := 0) (n := 256) (cap := cap) (by omega) n
      simp only [field_zero, ← chance_frac] at this
      refine (Rounds.mean_le_of_chance this).trans_eq ?_
      rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat] }
def _root_.Vrf.Transparency.Bytes.Pt.salt : Pt → Option ℕ | .tree σ .. | .leaf σ .. | .label σ .. => some σ | _ => none
include hc in
theorem spread_salt (hl : 128 ≤ x.F.ℓ) (w : Bits x.S.Wit) (σ : Word 128) (c : G.Chal) (h : Form.seeds c ≤ 106) (z : Pt) :
    spreadOf x.O ((x.F.faker cn).opening c) (x.labelPt σ) σ c w z ≤ ind (z.salt = some σ.val) * (2 / 2 ^ 128) := by
  by_cases e : z.salt = some σ.val
  · rw [ind_pos e, one_mul]; exact x.spread hc hl w σ c h z
  refine le_trans (mean_le _ fun o _ => mean_le _ fun d _ => mean_le _ fun r hr => (ind_neg ?_).le) zero_le
  rintro (n | ⟨_, rfl | rfl⟩)
  · refine n (Only.keeps _ (A := (·.salt = some σ.val)) (only_bind (x.only_regrow σ (fun _ _ => rfl) ..) fun _ => only_map _ (only_map _
      (only_allD fun _ => only_ite (fun _ => only_pure _) fun _ => only_map _ (only_H _)))) hr e)
  all_goals exact e rfl
/-- The hidden points in the tree are read off the left-over seeds. -/
def treeAt (σ : ℕ) (u : Seeds) (z : Pt) : Prop := ∃ p < 45056, z = .tree σ p (read u p).val ∨ z = .leaf σ p (read u p).val
theorem hid_kind {w m u z} (h : (veil pl hc hn).hid w m u z) : treeAt m.σ u.1 z ∨ ∃ e, z = x.labelPt m.σ e (m.note e + x.S.cut w) := by
  rcases h with h | ⟨i, rfl⟩ | h
  · obtain ⟨p, a, b, rfl⟩ := nodesTo_ne h
    exact .inl ⟨p, by omega, .inl (congrArg (fun s : Word 128 => Pt.tree _ p s.val) (blend_off _ (Way.range _ b).2.2))⟩
  · exact .inl ⟨_, (leaf_num ⟨i, part m.π.later.c i⟩).2, .inr rfl⟩
  · exact .inr h
end Item
end Vrf.Transparency.Bytes
