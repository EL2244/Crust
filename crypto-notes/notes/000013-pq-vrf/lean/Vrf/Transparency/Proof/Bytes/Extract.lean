import Vrf.Transparency.Proof.Bytes.Ends
import Vrf.Vole.Count.Proof.Points
/-! # On a table with no luck, an accepted proof gives a string that meets the constraints -/
noncomputable section
namespace Vrf.Transparency.Bytes
open Classical Common Vrf.Math Vrf.Vole Vrf.Vole.Gadget Vrf.Vole.Shape Vrf.Vole.Sound Rounds Function Nizk
variable {cap cn : ℕ} {T T' : Tb cap} {κ : Kit cap} {x : Item cap}

section Any
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {Z : Type} {V : Z → Type} {O : Ops R Z V}
theorem dlookup_ext (L : Log V) (b : (z : Z) → V z) : Extends (fun z => (L.dlookup z).getD (b z)) (table L) := by
  intro z v h
  suffices L.dlookup z = table L z by simp [this, h]
  clear h
  induction L with
  | nil => rfl
  | cons x L ih =>
    obtain ⟨y, w⟩ := x
    by_cases c : z = y
    · subst c; simp
    · rw [List.dlookup_cons_ne _ _ c, table_cons, update_of_ne c, ih]
theorem mem_candidates {F : Faker O} {s a b} (H : Fair O s a b) {L π σ f q} (a₁ : Can (table L) (O.salt s π.sent) σ)
    (a₂ : Can (table L) (O.recover σ π) (some (f, q))) (e : S.Leaves S.Seed) (t : S.Tapes) (i : {i // S.lead i})
    (sd : ∀ j, F.seed L σ i j (f.1 i j) = some (e i j, t i j)) : groupString e t f.2.1 i ∈ (O.candidates F L s π).map (·.2) := by
  have x := dlookup_ext L F.blank
  have cand : O.candidate F L σ f i = some (groupString e t f.2.1 i) := by
    unfold Ops.candidate
    rw [dif_pos fun j => by rw [sd j]; rfl]
    simp only [sd, Option.get_some]; rfl
  simp only [Ops.candidates]
  rw [a₁.val (H.salt ..).1 x, a₂.val (H.recover ..).1 x]
  exact List.mem_map.2 ⟨_, List.mem_map.2 ⟨_, List.mem_filterMap.2 ⟨_, Finset.mem_toList.2 (Finset.mem_univ _), cand⟩, rfl⟩, rfl⟩
/-- With no lucky challenge the slope is the string of a group all of whose leaves are known. -/
theorem slope_group {s g g' σ f q π ε} {D : R.Doom ε} {e : S.Leaves S.Seed} {t : S.Tapes}
    {A : (i : Fin S.τ) → Idx (S.n i) → Prop} (inj : Injective S.lift) (gr : R.Graded (S.dm + 1)) (bo : R.Boolean)
    (m : (π.c, q) ∈ points O g' σ f e t A) (h0 : π.c ≠ 0) (nl : ¬ O.C.Lucky g s σ f q π (points O g' σ f e t A) D) :
    ∃ i : {i // S.lead i}, (∀ j, A i j) ∧ ∃ c u, ¬ D.Fails s π.m0 c π.m1 (up (groupString e t f.2.1 i) u) := by
  obtain ⟨⟨u, v, line, sl⟩, ⟨p, hp, p', hp', ne⟩, qd, hi, nf⟩ := (unlucky S R _ _ _ _ O.C g s σ f q π ε D _ inj gr m h0).1 nl
  obtain ⟨k, hk⟩ := Function.ne_iff.1 ne
  have str := slopeIsString S e t f.2.1 p.1 p'.1 _ _ u v inj (by
    rintro y (rfl | rfl)
    exacts [line _ (show (p.1, tagsAt O g' σ f e t p.1) ∈ _ from hp.1.2 ▸ hp), line _ (show (p'.1, tagsAt O g' σ f e t p'.1) ∈ _ from hp'.1.2 ▸ hp')])
    (sl ▸ bo _ _ _ _ qd hi) k hk
  refine ⟨⟨k.1.1, k.2⟩, fun j => ?_, _, _, str ▸ sl ▸ nf⟩
  by_cases o : j = Gadget.part p.1 k.1.1
  · refine hp'.1.1 _ j fun o' => hk ?_
    simpa [Gadget.part, cutAt, spot, join, k.2] using congrFun (o.symm.trans o') k.1.2
  · exact hp.1.1 _ j o
theorem mem_points' {s a b} (H : Fair O s a b) {T : Table V} {g σ π f q e t A} (x : Extends g T) (h : Can T (O.recover σ π) (some (f, q)))
    (p : ∀ i j s u, Can T (O.leaf σ i j s) u → u.1 = f.1 i j → A i j ∧ s = e i j ∧ u = t i j) : (π.later.c, q) ∈ points O g σ f e t A := by
  obtain ⟨s, t', a, rfl⟩ := can_recover H h x
  refine ⟨fun i j n => (p i j _ _ (a i j n).1 (a i j n).2).1, ?_⟩
  simp only [tagsAt]
  rw [Count.rows_congr (s' := e) (t' := t) fun i j n => (p i j _ _ (a i j n).1 (a i j n).2).2]
end Any

theorem tape_com (i v) : (x.tapeOf i v).1 = word 256 v :=
  Fin.ext (Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (Nat.le_add_right ..)))
theorem can_leaf {σ i j s t} (h : Can T (x.O.leaf σ i j s) t) : ∃ v, T (.leaf σ (leafNode i (index j)) s) = some v ∧ x.tapeOf i v = t := by
  obtain ⟨_, a, rfl⟩ := can_map.1 h
  obtain ⟨v, b, rfl⟩ := can_H.1 a
  exact ⟨v, b, rfl⟩
theorem pick_eq (n : ¬ (links cap).Clash T) {σ : Word 128} {i j} {s : Word 128} {v} (h : T (.leaf σ (leafNode i (index j)) s) = some v) :
    pickLeaf T σ i j (word 256 v) = some (s, v) := by
  have k : ∃ y : Word 128 × Fin (2 ^ cap), T (.leaf σ (leafNode i (index j)) y.1) = some y.2 ∧ word 256 y.2 = word 256 v := ⟨(s, v), h, rfl⟩
  rw [pickLeaf, dif_pos k]
  obtain ⟨a, b⟩ := k.choose_spec
  generalize k.choose = y at a b
  obtain ⟨s', t'⟩ := y
  have := Kit.same_pt n a h rfl (congrArg (fun d : Word 256 => some (Sum.inr (σ.val, leafNode i (index j), d.val))) b.symm)
  cases Fin.ext (Pt.leaf.inj this).2.2
  cases a.symm.trans h; rfl
theorem P_eq (σ f) : Hd.P T ⟨x, σ, f⟩ = points x.O (fill T) σ f (Hd.seeds T ⟨x, σ, f⟩) (Hd.tapes T ⟨x, σ, f⟩)
    fun i j => (pickLeaf T σ i j (f.1 i j)).isSome := by unfold Hd.P; rfl
theorem picked {σ f i j s v} (p : pickLeaf T σ i j (f.1 i j) = some (s, v)) :
    Hd.seeds T ⟨x, σ, f⟩ i j = s ∧ Hd.tapes T ⟨x, σ, f⟩ i j = x.tapeOf i v :=
  ⟨congrArg seedOf p, congrArg (fun y => x.tapeOf i (ansOf y)) p⟩
theorem mem_points (pl : x.Plain) (c : ¬ (links cap).Clash T) {σ π f q} (h : Can T (x.O.recover σ π) (some (f, q))) :
    (π.later.c, q) ∈ Hd.P T ⟨x, σ, f⟩ := by
  rw [P_eq]
  refine mem_points' pl.fair (fill_ext T) h fun i j s u a e => ?_
  obtain ⟨v, b, rfl⟩ := can_leaf a
  have p : pickLeaf T σ i j (f.1 i j) = some (s, v) := by rw [← e, tape_com]; exact pick_eq c b
  exact ⟨congrArg Option.isSome p, (picked p).1.symm, (picked p).2.symm⟩
theorem seed_eq (k : 0 < κ.big) {L} (ti : Tied κ.game L T) (c : ¬ (links cap).Clash T) {σ i j d y} (h : pickLeaf T σ i j d = some y) :
    (x.F.faker cn).seed L σ i j d = some (y.1, x.tapeOf i y.2) := by
  obtain ⟨a, rfl⟩ := pick_some h
  have m := ti.own _ _ (fun _ => Kit.leaf_cell k) a
  rcases e : (x.F.faker cn).seed L σ i j (word 256 y.2) with _ | y'
  · have := List.findSome?_eq_none_iff.1 e _ m
    rw [dif_pos ⟨y.1, rfl, tape_com ..⟩] at this; cases this
  obtain ⟨⟨z, v⟩, m', e'⟩ := List.exists_of_findSome?_eq_some e
  dsimp only at e'
  split at e'
  swap
  · cases e'
  next p =>
  obtain ⟨b, d⟩ := p.choose_spec
  generalize p.choose = s at b d e'
  subst b; cases e'
  have := pick_eq c (ti.inside _ m')
  rw [← tape_com (x := x) i, show (x.tapeOf i v).1 = word 256 y.2 from d, h] at this
  cases this; rfl
theorem true_of {c a} {w : Bits x.S.Wit} {u} (nf : ¬ Rel.Doom.Fails x.L.doom x.s () c a (up w u)) : x.L.True x.s (Lists.inK K w) :=
  by_contra fun n => nf (x.L.doom_fails x.s c a _ n)
theorem seed_at (k : 0 < κ.big) {L} (ti : Tied κ.game L T) (c : ¬ (links cap).Clash T) {σ f i j} (h : (pickLeaf T σ i j (f.1 i j)).isSome) :
    (x.F.faker cn).seed L σ i j (f.1 i j) = some (Hd.seeds T ⟨x, σ, f⟩ i j, Hd.tapes T ⟨x, σ, f⟩ i j) := by
  obtain ⟨⟨s, v⟩, hy⟩ := Option.isSome_iff_exists.1 h
  rw [(picked hy).1, (picked hy).2]; exact seed_eq k ti c hy
theorem yields (k : 0 < κ.big) (pl : x.Plain) (gd : x.Good κ.big) {L π} (rd : κ.Ready T) (ti : Tied κ.game L T) (c : ¬ (links cap).Clash T)
    (nl : ¬ κ.Luck T) (fit₀ : Fit x.z 0 π.later.m1) (fit : ∀ r, Fit x.z (r.val + 1) (π.later.msgs r))
    (kn : ∀ st, Can T (x.F.stmt x.s) st → κ.Known T x st) (r : look (table L) (x.O.verify x.s π) = some true) :
    ∃ w ∈ (x.O.candidates (x.F.faker cn) L x.s π).map (·.2), x.L.True x.s (Lists.inK K w) := by
  obtain ⟨σ, f, q, h, a₁, a₂, h0, a₃, a₄⟩ := accepted (Can.of_look r)
  have m := mem_points pl c (a₂.mono ti.grows)
  have l := mt (Item.can_replay pl rd fit₀ fit kn (a₃.mono ti.grows) (a₄.mono ti.grows)) nl
  rw [P_eq] at m l
  obtain ⟨i, all, ch, u, nf⟩ := slope_group (O := x.O) (D := x.L.doom) exact_G.inj gd.graded gd.boolean m h0 l
  exact ⟨_, mem_candidates pl.fair a₁ a₂ (Hd.seeds T ⟨x, σ, f⟩) (Hd.tapes T ⟨x, σ, f⟩) i fun j => seed_at k ti c (all j),
    true_of nf⟩
end Vrf.Transparency.Bytes
