import Ledger.TermNames
/-! The discipline on terms gives Keyed -/
namespace PrunedLedger
open Hide KeyedHops Classical
variable {Z : Nat} {X X' : List T} {K : Nm Z} {S : List (Nm Z)} {H : Hash Nat} {b : Bool} {V W : List T}
  {C : List (T × T)}
mutual
theorem tind {p : T → Prop} (w : ∀ n, p (.w n)) (a : ∀ i, p (.atom i)) (h : ∀ t a, (∀ x ∈ a, p x) → p (.h t a)) : ∀ x, p x
  | .w n => w n | .atom i => a i | .h t l => h t l (tinds w a h l)
theorem tinds {p : T → Prop} (w : ∀ n, p (.w n)) (a : ∀ i, p (.atom i)) (h : ∀ t a, (∀ x ∈ a, p x) → p (.h t a)) :
    ∀ l : List T, ∀ x ∈ l, p x
  | [] => nofun | y :: l => List.forall_mem_cons.2 ⟨tind w a h y, tinds w a h l⟩
end
theorem frees : ∀ {l : List T}, (∀ x ∈ l, (ann Z X x).Free S K) → KT.Frees S K (l.map (ann Z X))
  | [], _ => trivial | _ :: _, h => ⟨h _ (.head _), frees fun x m => h x (.tail _ m)⟩
theorem Sub.one {x t a} (m : x ∈ a) : Sub x (.h t a) := .arg m (.refl _)
theorem Good.ord (g : Good V W C) {x} (m : x ∈ V ++ W) : Ord x := fun t a s => (g.order x t a m s).1
def Cov (X U : List T) : Prop := ∀ x ∈ U, subs x ⊆ X
theorem Cov.val {x} (c : Cov X (V ++ W)) : Cov (meet X (subs x)) (x :: V ++ W) :=
  List.forall_mem_cons.2 ⟨meet_sub _, fun y m => List.Subset.trans (c y m) (meet_pre _).subset⟩
theorem Cov.neq {x y} (c : Cov X (V ++ W)) : Cov (meet X (subss [x, y])) (V ++ x :: y :: W) := fun z m => by
  by_cases h : z ∈ [x, y]
  · exact List.Subset.trans (subss_mem h) (meet_sub _)
  · exact List.Subset.trans (c z (by simp at h m ⊢; tauto)) (meet_pre _).subset
theorem kind_nw {x} (h : kindT x ≠ 0) : ¬ x.IsW := by cases x <;> simp_all [kindT, Tm.IsW]
theorem Unif.nw {x} (h : Unif x) : ¬ x.IsW := by
  cases x with | w => rcases h with ⟨_, h⟩ | ⟨_, h, _⟩ <;> cases h | _ => exact id

theorem last_ok (g : T1) : ∀ X V W C Q Zd n, g.Disc V W C → Cov X (V ++ W) → (∀ x ∈ V, x ∈ X) →
    (g.named Z X).Count K Q Zd n → (g.named Z X).Last (keyList Z) (V.map (nmT Z X)) Zd n := by
  have bl : Below 13 (keyList Z) := fun c a b => mem_keys.2 ⟨a, b⟩
  have fr : ∀ {X l x} {V : List T}, Fits Z (meet X l) → (∀ x ∈ V, x ∈ X) → x ∈ meet X l → x ∉ V →
      V.map (nmT Z X) = V.map (nmT Z (meet X l)) ∧ nmT Z (meet X l) x ∉ V.map (nmT Z (meet X l)) :=
    fun f m a n => ⟨List.map_congr_left fun y h => (nm_ext (meet_pre _) (m y h)).symm, fun h => by
      obtain ⟨y, h, e⟩ := List.mem_map.1 h; exact n (nm_inj f ((meet_pre _).subset (m y h)) a e ▸ h)⟩
  induction g with
  | val x s k ih =>
    rintro X V W C Q Zd n ⟨u, nv, g, d⟩ c m ct
    simp only [T1.named] at ct ⊢; split; swap; trivial
    rename_i f; rw [if_pos f] at ct
    have a := meet_sub (X := X) _ (self_mem u.nw)
    obtain ⟨e, r⟩ := fr f m a nv
    rw [e]; exact ⟨_, (g.ord (.head _)).isKey bl u, r, ct.1, ct.2.1, fun v h => ih v _ _ _ _ _ _ _ (d v h) c.val
      (List.forall_mem_cons.2 ⟨a, fun y h => (meet_pre _).subset (m y h)⟩) (ct.2.2 v h)⟩
  | neq x y k ih =>
    rintro X V W C Q Zd n ⟨⟨u, nv, ne, u'⟩, g, d⟩ c m ct
    simp only [T1.named] at ct ⊢; split; swap; trivial
    rename_i f; rw [if_pos f] at ct
    have c' := c.neq (x := x) (y := y)
    have a := c' x (by simp) (self_mem u.nw)
    obtain ⟨e, r⟩ := fr f m a nv
    have m' := fun z h => (meet_pre (subss [x, y])).subset (m z h)
    rw [e]; refine ⟨⟨_, r, _, .inl ⟨(g.ord (by simp)).isKey bl u, rfl⟩, ?_⟩, ct.1, ?_⟩
    · rcases u' with u' | u'
      · cases y <;> first | exact .inl ⟨_, rfl⟩ | exact u'.elim
      · exact .inr ⟨_, fun e => ne (nm_inj f (c' y (by simp) (self_mem u'.nw)) a e).symm, (g.ord (by simp)).isKey bl u'⟩
    · have := ct.2; split at this
      exacts [ih _ _ _ _ _ _ _ d c' m' this.2, ih _ _ _ _ _ _ _ d c' m' this]
  | _ => intros; trivial

variable (tn : K :: S <:+ keyList Z)
include tn
theorem Ord.isK {x} (o : Ord x) (n : (ann Z X x).name = some K) : (ann Z X x).IsKey S K := by
  obtain ⟨rfl, -⟩ := ann_name n; exact o.kind (turn tn).2.2.2 (nm_kind x).symm (turn tn).2.1
theorem Ord.free : ∀ x, Ord x → (ann Z X x).Free S K := tind (fun _ _ => trivial) (fun _ _ => trivial) fun t a ih o => by
  have ih := fun x m => ih x m (o.sub (.one m))
  cases e : keyOf (.h t a) with
  | none => rw [ann_plain e]; exact frees ih
  | some k =>
    rw [ann_key e]; refine .inr ⟨frees fun x m => ih x (List.mem_of_mem_eraseIdx m), ?_⟩
    by_cases n : (ann Z X k).name = some K
    exacts [.inl ((o.sub (.one (key_mem e))).isK tn n), .inr ⟨n, ih k (key_mem e)⟩]
theorem free_ok (g : T1) : ∀ X V W C, g.Disc V W C → ((g.named Z X).pg b).Free S K := by
  induction g with
  | val x s k ih =>
    rintro X V W C ⟨-, -, g, d⟩; simp only [T1.named]; split; swap; trivial
    exact ⟨Ord.free tn x (g.ord (.head _)), fun v => by
      simp only []; split; exacts [trivial, ih v _ _ _ _ (d v ‹_›)]⟩
  | neq x y k ih =>
    rintro X V W C ⟨-, g, d⟩; simp only [T1.named]; split; swap; trivial
    have ox := g.ord (x := x) (by simp); have oy := g.ord (x := y) (by simp)
    exact ⟨(Classical.em _).imp (fun n => ⟨ox.isK tn n, oy.free tn⟩) fun n => ⟨n, ox.free tn,
      (Classical.em _).imp (oy.isK tn) fun n => ⟨n, oy.free tn⟩⟩, ih _ _ _ _ d⟩
  | _ => intros; trivial

/-! Sep -/
omit tn in
theorem q_key {c f} : ∀ {x : KT Tag (Nm Z)}, x.IsKey S c → x.q H keyPos S K f = .read c f
  | .atom _, e => e ▸ rfl
  | .k .., e => by simp [KT.q, e.2, e.1]
omit tn in
theorem qs_sp {r u : Prop} : ∀ (l : List T), (∀ x ∈ l, ∀ f : Nat → Qt (Nm Z) (Tag × List Nat), (∀ v, (f v).Sp K r u) →
    ((ann Z X x).q H keyPos S K f).Sp K r u) → ∀ f : List Nat → Qt (Nm Z) (Tag × List Nat), (∀ v, (f v).Sp K r u) →
    (KT.qs H keyPos S K (l.map (ann Z X)) f).Sp K r u
  | [], _, _, g => g _
  | x :: l, h, _, g => h x (.head _) _ fun _ => qs_sp l (fun y m => h y (.tail _ m)) _ fun _ => g _
omit tn in
theorem Clear.kind {j ok x} (c : Clear j ok x) (p : 1 ≤ j) : kindT x ≠ j := by
  cases c <;> first | assumption | (simp only [kindT]; omega)
omit tn in
theorem Clear.mono {j} {ok ok' : T → Prop} {x} (h : ∀ k, ok k → ok' k) (c : Clear j ok x) : Clear j ok' x := by
  induction c with
  | w n => exact .w n | atom a => exact .atom a | done a b => exact .done a b
  | args a _ ih => exact .args a ih | key a b c d _ ih => exact .key a b c (h _ d) ih
theorem q_sp {ok : T → Prop} {r u : Prop} (h : ∀ k ∈ X, ok k → nmT Z X k = K → ¬ r ∧ u) {x} (c : Clear K.1 ok x) :
    Ord x → subs x ⊆ X → ∀ f : Nat → Qt (Nm Z) (Tag × List Nat), (∀ v, (f v).Sp K r u) →
    ((ann Z X x).q H keyPos S K f).Sp K r u := by
  obtain ⟨-, p, -, bl⟩ := turn tn
  have ne : ∀ {x}, kindT x ≠ K.1 → nmT Z X x ≠ K := fun n e => n (by rw [← e, nm_kind])
  induction c with
  | w n => exact fun _ _ _ g => g _
  | atom a => exact fun _ _ _ g => .other (ne a) g
  | done a b => exact fun o _ _ g => q_key (o.isKey bl (.inr b)) ▸ .other (ne a) g
  | @args t a n c ih =>
    intro o s f g
    have ih := fun x m => ih x m (o.sub (.one m)) (List.Subset.trans (Sub.one m).subs s)
    cases e : keyOf (.h t a) with
    | none => rw [ann_plain e]; exact qs_sp a ih _ fun _ => g _
    | some k =>
      rw [ann_key e, KT.q]; split
      · exact .other (ne n) g
      · rw [if_neg fun e' => ne ((c k (key_mem e)).kind p) (ann_name e').1.symm]
        exact ih k (key_mem e) _ fun _ => qs_sp _ (fun x m => ih x (List.mem_of_mem_eraseIdx m)) _ fun _ => g _
  | @key t a k n e kd okk _ ih =>
    intro o s f g
    have ih := fun x m => ih x m (o.sub (.one (List.mem_of_mem_eraseIdx m)))
      (List.Subset.trans (Sub.one (List.mem_of_mem_eraseIdx m)).subs s)
    have sk := Sub.one (t := t) (key_mem e)
    have ik := (o.sub sk).kind (X := X) bl kd p
    rw [ann_key e, KT.q]; split
    · exact .other (ne n) g
    · split
      · rename_i e'
        have := h k (s (sk.subs (self_mem (ann_name e').2))) okk (ann_name e').1.symm
        exact qs_sp _ ih _ fun _ => ⟨this.1, fun v => (g v).anti id fun _ => this.2⟩
      · rename_i e'
        rw [q_key ik]; exact .other (fun e2 => e' (e2 ▸ ik.name)) fun _ => qs_sp _ ih _ fun _ => g _
def RdK (K : Nm Z) (X V : List T) : Prop := ∃ y ∈ V, y ∈ X ∧ nmT Z X y = K
def UsK (K : Nm Z) (X V W : List T) : Prop :=
  (∃ x ∈ V ++ W, kindT x ≠ K.1 ∧ ¬ Clear K.1 (fun k => k ∈ X → nmT Z X k ≠ K) x) ∨ RdK K X W
omit tn in
theorem RdK.mono {V'} (p : X <+: X') (s : V ⊆ V') : RdK K X V → RdK K X' V' :=
  fun ⟨y, a, b, c⟩ => ⟨y, s a, p.subset b, by rw [nm_ext p b, c]⟩
omit tn in
theorem UsK.mono {V' W'} (p : X <+: X') (s : V ++ W ⊆ V' ++ W') (s' : W ⊆ W') : UsK K X V W → UsK K X' V' W' :=
  .imp (fun ⟨x, a, b, c⟩ => ⟨x, s a, b, fun d => c (d.mono fun k h m => nm_ext p m ▸ h (p.subset m))⟩) (.mono p s')
theorem excl (g : Good V W C) (f : Fits Z X) (r : RdK K X V) : ¬ UsK K X V W := by
  obtain ⟨-, p, p', -⟩ := turn tn
  obtain ⟨y, a, b, c⟩ := r
  rintro (⟨x, m, n, d⟩ | ⟨y', a', b', c'⟩)
  · exact d (((g.clear x _ m p p').resolve_left n).mono fun k h m e => h (nm_inj f m b (e.trans c.symm) ▸ a))
  · have := g.shown y a (nm_inj f b' b (c'.trans c.symm) ▸ a')
    rw [← nm_kind (Z := Z) (X := X), c] at this; omega
theorem top_sp (g : Good V W C) (f : Fits Z X) (c : Cov X (V ++ W)) {x} (m : x ∈ V ++ W)
    (n : (ann Z X x).name ≠ some K) {k : Nat → Qt (Nm Z) (Tag × List Nat)}
    (h : ∀ v, (k v).Sp K (RdK K X V) (UsK K X V W)) :
    ((ann Z X x).q H keyPos S K k).Sp K (RdK K X V) (UsK K X V W) := by
  obtain ⟨-, p, p', bl⟩ := turn tn
  by_cases e : kindT x = K.1
  · have ik := (g.ord m).kind (X := X) bl e p
    rw [q_key ik]; exact .other (fun e2 => n (e2 ▸ ik.name)) h
  by_cases d : Clear K.1 (fun k => k ∈ X → nmT Z X k ≠ K) x
  · exact q_sp tn (fun k m o e => absurd e (o m)) d (g.ord m) (c x m) _ h
  · have u : UsK K X V W := .inl ⟨x, m, e, d⟩
    exact q_sp tn (fun _ _ _ _ => ⟨fun r => excl tn g f r u, u⟩) ((g.clear x _ m p p').resolve_left e)
      (g.ord m) (c x m) _ h
theorem sep_ok (g : T1) : ∀ X V W C, g.Disc V W C → Cov X (V ++ W) →
    (((g.named Z X).pg b).q H keyPos S K).Sp K (RdK K X V) (UsK K X V W) := by
  induction g with
  | val x s k ih =>
    rintro X V W C ⟨u, -, g, d⟩ c; simp only [T1.named]; split; swap; trivial
    rename_i f
    refine Qt.Sp.anti ?_ (RdK.mono (V' := x :: V) (meet_pre (subs x)) (by simp))
      (UsK.mono (V' := x :: V) (W' := W) (meet_pre (subs x)) (by simp) (by simp))
    have h : ∀ v, (Pg.q H keyPos S K (if v ∈ s then .ret true else ((k v).named Z (meet X (subs x))).pg b)).Sp K
        (RdK K (meet X (subs x)) (x :: V)) (UsK K (meet X (subs x)) (x :: V) W) := fun v => by
      split; exacts [trivial, ih v _ _ _ _ (d v ‹_›) c.val]
    simp only [G1.pg, Pg.q]
    by_cases n : (ann Z (meet X (subs x)) x).name = some K
    · have r : RdK K (meet X (subs x)) (x :: V) := ⟨x, .head _, meet_sub _ (self_mem u.nw), (ann_name n).1.symm⟩
      rw [q_key ((g.ord (.head _)).isK tn n)]
      exact ⟨fun _ => excl tn g f r, fun v => (h v).anti (fun _ => r) id⟩
    · exact top_sp tn g f c.val (.head _) n h
  | neq x y k ih =>
    rintro X V W C ⟨⟨-, -, ne, -⟩, g, d⟩ c; simp only [T1.named]; split; swap; trivial
    rename_i f
    have c' := c.neq (x := x) (y := y)
    refine Qt.Sp.anti ?_ (RdK.mono (V' := V) (meet_pre (subss [x, y])) (by simp))
      (UsK.mono (V' := V) (W' := x :: y :: W) (meet_pre (subss [x, y])) (by intro z; simp; tauto) (by intro z; simp; tauto))
    have h := ih _ _ _ _ d c'
    generalize meet X (subss [x, y]) = X at *
    have ts : ∀ z ∈ x :: y :: W, (ann Z X z).name = some K → ∀ v, (Qt.test v (((k.named Z X).pg b).q H keyPos S K)).Sp K
        (RdK K X V) (UsK K X V (x :: y :: W)) := fun z m n v =>
      have u : UsK K X V (x :: y :: W) :=
        .inr ⟨z, m, c' z (List.mem_append_right _ m) (self_mem (ann_name n).2), (ann_name n).1.symm⟩
      ⟨fun r => excl tn g f r u, h.anti id fun _ => u⟩
    simp only [G1.pg, Pg.q]; split
    · rename_i n
      exact top_sp tn g f c' (by simp) (fun n' => ne (nm_inj f (c' x (by simp) (self_mem (ann_name n).2))
        (c' y (by simp) (self_mem (ann_name n').2)) ((ann_name n).1.symm.trans (ann_name n').1))) (ts x (by simp) n)
    · split
      · exact top_sp tn g f c' (by simp) ‹_› (ts y (by simp) ‹_›)
      · exact top_sp tn g f c' (by simp) ‹_› fun _ => top_sp tn g f c' (by simp) ‹_› fun _ => by
          split; exacts [trivial, h]
  | _ => intros; trivial
end PrunedLedger
