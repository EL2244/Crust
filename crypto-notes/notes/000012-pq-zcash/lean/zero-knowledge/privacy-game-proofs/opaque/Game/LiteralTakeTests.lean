import Game.LiteralDefinition
import Game.ListsSlotsBooks
import Ledger.LiftedAnchorLocality
/-! On a witnessed chain with clean calls the two tests of Take agree -/
namespace PrivacyGame.Recursive
open PrunedLedger Hide
set_option synthInstance.maxSize 4000
variable {U : Nat} {P : Params} {S : PrunedLedger.Scheme Nat} {R : Pubr} {H : Hash Nat} {ws ws' : List Wit} {ch : Chain}
  {ω : K Tag Nat → Nat} {b held : Bool} {C : Pub (sig U)} {σ : Priv (sig U)}
local notation "G" => sig U
local notation "ER" => envR (U := U) S ω
local notation "HH" => Env.H (envR (U := U) S ω)
local notation "SC" => scheme (U := U) P S R
local notation "LT" => lit (U := U) P S R held
variable (P H ws ch) in
/-- x has a witness at an anchor of the first h blocks -/
def At (h : Nat) (x : Inst) : Prop := ∃ w ∈ ws, ∃ ℓ ≤ h, V P H { x with an := anchor P H (ch.take ℓ) } w
theorem At.mono {h h' x bs} (a : At P H ws ch h x) (s : ws ⊆ ws') (l : h ≤ ch.length) (l' : h ≤ h') :
    At P H ws' (ch ++ bs) h' x :=
  let ⟨w, m, ℓ, c, v⟩ := a; ⟨w, s m, ℓ, c.trans l', by rwa [List.take_append_of_le_length (c.trans l)]⟩
variable (P H ws ch) in
def Known (x : Inst) : Prop := (∃ w ∈ ws, V P H x w) ∨ At P H ws ch ch.length x
theorem Known.mono {x bs} (a : Known P H ws ch x) (s : ws ⊆ ws') : Known P H ws' (ch ++ bs) x :=
  a.imp (.imp fun _ g => ⟨s g.1, g.2⟩) (·.mono s le_rfl (by simp))
theorem Known.at {x ℓ} (a : Known P H ws ch x) (e : x.an = anchor P H (ch.take ℓ)) : At P H ws ch ch.length x :=
  a.elim (fun ⟨w, m, v⟩ => ⟨w, m, min ℓ ch.length, Nat.min_le_right .., by rwa [← List.take_eq_take_min, ← e]⟩) id
variable (P H ws ch) in
structure Mined : Prop where
  rules : Rules P ch
  n6 : N6 ch
  wit : ∀ x ∈ forms ch, ∀ j < x.2.eff.c, At P H ws ch x.1 (x.2.inst P 0 j)
theorem dress_pub : (dress P H ws ch).pub = ch := by
  simp only [WChain.pub, dress, List.map_map, Function.comp_def, List.map_id', List.zipIdx_map_fst]
theorem Mined.wd (m : Mined P H ws ch) : LiftedAnchors.Wd P H (dress P H ws ch) := by
  obtain ⟨a, b, c, d⟩ := m.rules
  refine ⟨⟨dress_pub.symm ▸ ⟨a, b, fun x m => ⟨(c x m).1, (c x m).2.1.2.1, (c x m).2.2⟩, d⟩, fun x g j l => ?_⟩,
    dress_pub.symm ▸ m.n6⟩
  obtain ⟨i, Y⟩ := x
  obtain ⟨_, e, g⟩ := mem_forms.1 g
  simp only [dress, List.getElem?_map, List.getElem?_zipIdx, Option.map_eq_some_iff, Nat.zero_add] at e
  obtain ⟨_, ⟨bl, e, rfl⟩, rfl⟩ := e
  obtain ⟨Z, g', rfl⟩ := List.mem_map.1 g
  obtain ⟨w, k, v⟩ := m.wit (i, Z) (mem_forms.2 ⟨bl, e, g'⟩) j l
  obtain ⟨w, k⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨w, k, decide_eq_true v⟩ : (ws.find? fun w =>
    ∃ ℓ ≤ i, V P H (Z.inst P (anchor P H (ch.take ℓ)) j) w).isSome)
  have := List.find?_some k
  simp only [dress_pub, WForm.v, List.getD, List.getElem?_map, List.getElem?_range l, Option.map_some, k, Option.getD_some]
  exact of_decide_eq_true this
theorem made_le (hP : P.Ok) {W : WChain} (w : LiftedAnchors.WitV P H W) {t} (m : t ∈ made H W) : t.v ≤ P.M := by
  obtain ⟨x, g, m⟩ := List.mem_flatMap.1 m
  rcases List.mem_append.1 m with m | m
  · obtain ⟨j, l, m⟩ := List.mem_flatMap.1 m
    obtain ⟨a, m', rfl⟩ := List.mem_map.1 m
    obtain ⟨ℓ, -, v⟩ := w.2 x g j (List.mem_range.1 l)
    have := v.2.2.2.2.1.1 a (List.mem_filter.1 m').1
    cases a <;> exact this
  · cases List.mem_singleton.1 m
    have c := cpos hP (w.1.2.2.1 _ (pub_mem g)).1
    obtain ⟨ℓ, -, v⟩ := w.2 x g (x.2.eff.c - 1) (Nat.sub_lt c Nat.one_pos)
    exact (Nat.sub_le ..).trans (v.2.2.2.2.1.2.2 _ (if_pos (Nat.sub_add_cancel c))).2.2.1
variable (P H ch) in
/-- what soundness and clean calls give for the notes l -/
structure Facts (l : List (Note Nat)) : Prop where
  range : ∀ x ∈ l, Leaf ch (cmOf H x) → x.v ≤ P.M
  psi : ∀ x ∈ l, ∀ y ∈ l, Leaf ch (cmOf H x) → Leaf ch (cmOf H y) → x.ψ = y.ψ → x.v = y.v
  cm : ∀ x ∈ l, ∀ y ∈ l, cmOf H x = cmOf H y → x = y
theorem Mined.facts (hP : P.Ok) (m : Mined P H ws ch) {l : List (Note Nat)}
    (c : Clean H (callsV P H (dress P H ws ch) ++ l.flatMap (·.calls H))) : Facts P H ch l := by
  have sub : ∀ x ∈ l, x.calls H ⊆ callsV P H (dress P H ws ch) ++ l.flatMap (·.calls H) := fun x a _ g =>
    List.mem_append_right _ (List.mem_flatMap.2 ⟨x, a, g⟩)
  have md : ∀ x ∈ l, Leaf ch (cmOf H x) → x.tri H ∈ made H (dress P H ws ch) := fun x a g =>
    lift (C := (LiftedAnchors.BirthLeafMade P · _ _)) (fun _ i => LiftedAnchors.birth_leaf_made hP i _ _) (fun _ a _ => LiftedAnchors.loc_birth_leaf_made a) (c.mono (List.append_subset.2 ⟨List.subset_append_left .., fun _ k => sub x a (.tail _ k)⟩))
      m.wd.1 (dress_pub.symm ▸ g)
  have nd := (lift (C := (LiftedAnchors.SupplyForm P · _ [])) (fun _ i => LiftedAnchors.supply_ok hP i _ []) (fun _ a i => LiftedAnchors.loc_supply hP i a)
    (c.mono (by simp)) m.wd).2.2.2.1.1
  refine ⟨fun x a g => made_le hP m.wd.1 (md x a g), fun x a y d g k e =>
    congrArg Tri.v (List.inj_on_of_nodup_map nd (md x a g) (md y d k) e), fun x a y d e => ?_⟩
  have e1 := c.1 _ (sub x a (.tail _ (.head _))) _ (sub y d (.tail _ (.head _))) e
  simp only [Prod.mk.injEq, List.cons.injEq, true_and, and_true, Note.tri] at e1
  have e2 := c.1 _ (sub x a (.head _)) _ (sub y d (.head _)) e1.1
  simp only [Prod.mk.injEq, List.cons.injEq, true_and, and_true] at e2
  cases x; cases y; simp_all
theorem accept_pk {w : Wal U} {a x} (k : w.idx ER a ≤ w.n) (g : Accept P HH ((ER).K w.a) ch (w.idx ER a) x) :
    x.pk = a ∧ Leaf ch (cmOf HH x) := by
  have l : w.idx ER a < ((List.range (w.n + 1)).map fun k => (Payee.addr w.a k).get ER).length := by simp; omega
  have : _ = a := (List.getElem_map _).symm.trans (List.getElem_idxOf l)
  rw [List.getElem_range] at this
  refine ⟨g.1.trans this, ?_⟩
  have := g.2.1; rwa [Full.cm, Full.tri, Full.note, ← g.1] at this
variable (H ch) in
/-- the strings taken: paid to their address, leaves, with distinct cm in a wallet -/
def Taken (Q : Hd → Fin U → Prop) (l : List (Note Nat)) (tk : List (Hd × Fin U × Nat × Note Nat)) : Prop :=
  (∀ z ∈ tk, z.2.2.2.pk = z.2.2.1 ∧ Leaf ch (cmOf H z.2.2.2) ∧ Q z.1 z.2.1 ∧ z.2.2.2 ∈ l) ∧
  tk.Pairwise fun z z' => z.2.1 = z'.2.1 → cmOf H z.2.2.2 ≠ cmOf H z'.2.2.2
theorem take_eq {Q l h w x} (f : Facts P HH (fullChain P C.L) l) (t : Taken HH (fullChain P C.L) Q l σ.took) (m : x.2 ∈ l) (q : Q h w) :
    σ.take LT ω C h w x = σ.take SC ω C h w x ∧ Taken HH (fullChain P C.L) Q l (σ.take SC ω C h w x).2.took := by
  generalize hw : (σ.wal w).getD ((SC).new ω C.L w) = w0
  have key : w0.idx ER x.1 ≤ w0.n → Accept P HH ((ER).K w0.a) (fullChain P C.L) (w0.idx ER x.1) x.2 →
      ∀ y ∈ (σ.took.filter (·.2.1 = w)).map (·.2.2), (cmOf HH y.2 = cmOf HH x.2 → y = x) ∧
        ((y.1, y.2.rcm, y.2.ψ) = (x.1, x.2.rcm, x.2.ψ) → y = x) := fun k g => List.forall_mem_map.2 fun z a => by
    obtain ⟨g1, g2⟩ := accept_pk k g
    obtain ⟨a1, a2, -, a3⟩ := t.1 z (List.mem_filter.1 a).1
    refine ⟨fun e => have := f.cm _ a3 _ m e; Prod.ext (by rw [← a1, this, g1]) this, fun e => ?_⟩
    simp only [Prod.mk.injEq] at e
    have := f.psi _ a3 _ m a2 g2 e.2.2
    obtain ⟨_, _, _, ⟨⟩⟩ := z; obtain ⟨_, ⟨⟩⟩ := x; simp_all
  have e : (LT).take x ω C.t C.L [(w0, (σ.took.filter (·.2.1 = w)).map (·.2.2))] σ.box =
      (SC).take x ω C.t C.L [(w0, (σ.took.filter (·.2.1 = w)).map (·.2.2))] σ.box := by
    simp only [lit, scheme, List.head?_cons, Option.bind_some]
    refine congrArg (·, _) (if_congr (and_congr_right fun k => ⟨fun ⟨g, c⟩ => ⟨f.range _ m (accept_pk k g).2, g, fun y a e => ?_⟩,
      fun ⟨_, g, c⟩ => ⟨g, fun y a _ e => ?_⟩⟩) rfl rfl)
    · cases (key k g y a).2 e; exact c _ a (fun _ => g) rfl
    · cases (key k g y a).1 e; exact c _ a rfl
  refine ⟨by simp only [Priv.take, Priv.run, List.map_singleton, show (LT).new = (SC).new from rfl, hw, e], ?_⟩
  simp only [Priv.take, Priv.run, List.map_singleton, hw]
  simp only [scheme, List.head?_cons, Option.bind_some]
  split
  swap; simpa using t
  rename_i c
  obtain ⟨k, -, g, c⟩ := c
  refine ⟨List.forall_mem_append.2 ⟨t.1, List.forall_mem_singleton.2 ⟨(accept_pk k g).1, (accept_pk k g).2, q, m⟩⟩,
    List.pairwise_append.2 ⟨t.2, List.pairwise_singleton .., fun z a => List.forall_mem_singleton.2 fun e d => ?_⟩⟩
  have a : z.2.2 ∈ (σ.took.filter (·.2.1 = w)).map (·.2.2) := List.mem_map_of_mem (List.mem_filter.2 ⟨a, decide_eq_true e⟩)
  exact c _ a (by rw [(key k g _ a).1 d])
end PrivacyGame.Recursive
