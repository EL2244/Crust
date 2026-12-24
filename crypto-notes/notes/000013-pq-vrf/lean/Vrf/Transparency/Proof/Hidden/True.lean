import Vrf.Transparency.Proof.Hidden.Once
/-! # The server asks for proofs of true statements only -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Vrf.Transparency.Anchored
open Classical Common Vrf.Nizk Vrf.Core Vrf.Early Alternating Function
open scoped ENNReal
variable {X Key S F Sh C Sd Z P K α β ρ : Type} [Field F] [Fintype F] [AddCommGroup Sh] {V : Z → Type} {N : ℕ}
variable [Fintype Key] [Nonempty Key] [Fintype S] [Nonempty S] (c : Cipher Key F Sh) (dig : Placed S F C → F) (le : F → F → Bool)
  (cutA : List (AnchorRow F) → List (List (AnchorRow F))) (cut : List (CarryRow F Sh) → List (List (CarryRow F Sh)))
  (first : ℕ) (hidden : X → Prop) {b : Bool} [Inhabited C]
def sup : Arg X S F Sd → F ⊕ F → Prop | .name _, u => ∃ v, u = .inl v | _, u => ∃ v, u = .inr v
def KS (Post : α → Rec (Arg X S F Sd) (F ⊕ F) F (Pub S F) N → Prop) (p : Server X Key S F Sh C P Sd V N α) (m : Rec (Arg X S F Sd) (F ⊕ F) F (Pub S F) N) : Prop :=
  (order (labelling c.E) c.rel Says.pubs sup V P N).Keeps Post (sealed c p) m
def Le (m m' : Rec (Arg X S F Sd) (F ⊕ F) F (Pub S F) N) : Prop := m'.gens = m.gens ∧ m.us ⊆ m'.us ∧ m.labels ⊆ m'.labels
theorem Le.refl (m : Rec (Arg X S F Sd) (F ⊕ F) F (Pub S F) N) : Le m m := ⟨rfl, fun _ => id, fun _ => id⟩
theorem Le.trans {a b c : Rec (Arg X S F Sd) (F ⊕ F) F (Pub S F) N} (h : Le a b) (h' : Le b c) : Le a c :=
  ⟨h'.1.trans h.1, fun _ i => h'.2.1 (h.2.1 i), fun _ i => h'.2.2 (h.2.2 i)⟩
/-- The argument has the hash `u`. -/
def Hashed (m : Rec (Arg X S F Sd) (F ⊕ F) F (Pub S F) N) (a : Arg X S F Sd) (u : F) : Prop := ∃ w, (a, w) ∈ m.us ∧ w.elim id id = u
theorem Hashed.up {m m' : Rec (Arg X S F Sd) (F ⊕ F) F (Pub S F) N} {a u} (h : Hashed m a u) (l : Le m m') : Hashed m' a u := h.imp fun _ h => ⟨l.2.1 h.1, h.2⟩
section Rules
variable {c} {Post Post' : α → Rec (Arg X S F Sd) (F ⊕ F) F (Pub S F) N → Prop} {p : Server X Key S F Sh C P Sd V N α} {m : Rec (Arg X S F Sd) (F ⊕ F) F (Pub S F) N}
theorem KS.bind {Post₂ : β → Rec (Arg X S F Sd) (F ⊕ F) F (Pub S F) N → Prop} {f : α → Server X Key S F Sh C P Sd V N β} (h : KS c Post p m) (h' : ∀ a m, Post a m → KS c Post₂ (f a) m) :
    KS c Post₂ (p >>= f) m := by unfold KS sealed; rw [via_bind]; exact Order.Keeps.bind h h'
theorem KS.map {Post₂ : β → Rec (Arg X S F Sd) (F ⊕ F) F (Pub S F) N → Prop} {f : α → β} (h : KS c (fun a => Post₂ (f a)) p m) : KS c Post₂ (f <$> p) m :=
  h.bind fun _ _ r => r
theorem KS.mono (h : KS c Post p m) (i : ∀ a m, Post a m → Post' a m) : KS c Post' p m := Order.Keeps.mono h i
theorem KS.loop {f : α → Server X Key S F Sh C P Sd V N β} {D : α → β → Rec (Arg X S F Sd) (F ⊕ F) F (Pub S F) N → Prop} (up : ∀ a b m m', D a b m → Le m m' → D a b m') (l : List α)
    (step : ∀ a ∈ l, ∀ m', Le m m' → KS c (fun b m'' => Le m' m'' ∧ D a b m'') (f a) m') :
    KS c (fun bs m' => Le m m' ∧ List.Forall₂ (fun a b => D a b m') l bs) (l.mapM f) m := by
  unfold KS sealed; rw [via_mapM]
  exact (Order.Keeps.mapM (J := Le m) Le.refl (fun _ _ _ => Le.trans) up l
    (fun a ha m' g => (step a ha m' g).mono fun _ _ e => ⟨g.trans e.1, e⟩) (Le.refl m)).mono fun _ _ e => e.2
theorem KS.hash (a) (m : Rec (Arg X S F Sd) (F ⊕ F) F (Pub S F) N) : KS c (fun u m' => Le m m' ∧ Hashed m' a u) (hashOf a : Server X Key S F Sh C P Sd V N F) m :=
  ⟨trivial, fun w => ⟨⟨rfl, List.subset_cons_self .., fun _ => id⟩, w, List.mem_cons_self, rfl⟩⟩
theorem KS.label {j : Fin N} {l q} (a) (h : m.gens j = some (l, q)) :
    KS c (fun y m' => Le m m' ∧ (j, a, y) ∈ m'.labels) (back' (.label j l a) : Server X Key S F Sh C P Sd V N F) m :=
  ⟨⟨q, h⟩, fun _ => ⟨⟨rfl, fun _ => id, List.subset_cons_self ..⟩, List.mem_cons_self⟩⟩
theorem KS.prove {σ j j' l l' q q'} (h : m.gens j = some (l, q)) (h' : m.gens j' = some (l', q')) (e : l' = false → m.Early)
    (t : m.Holds (labelling (C := C) (P := P) (Sd := Sd) c.E) c.rel sup σ j j' q q') (u : q ∈ σ.pubs ∧ q' ∈ σ.pubs) :
    KS c (fun _ m' => m' = m) (back' (.prove σ j j' l') : Server X Key S F Sh C P Sd V N (Option P)) m := ⟨⟨_, _, _, h, h', e, t, u⟩, fun _ => rfl⟩
theorem KS.proofs {f : α → Server X Key S F Sh C P Sd V N β} (l : List α) (h : ∀ a ∈ l, KS c (fun _ m' => m' = m) (f a) m) : KS c (fun _ m' => m' = m) (l.mapM f) m := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.mapM_cons]
    refine (h a List.mem_cons_self).bind fun _ _ e => ?_
    subst e; exact (ih fun a ha => h a (List.mem_cons_of_mem _ ha)).bind fun _ _ e => e
end Rules
/-- The item was sealed in generation `j`. -/
def Closed (m : Rec (Arg X S F Sd) (F ⊕ F) F (Pub S F) N) (j : Fin N) (p : Pub S F) (a : Item F C) : Prop := Hashed m (.entry (pk p) a.y) (a.h 0) ∧
  ∃ z, (j, .entry (pk p) a.y, z) ∈ m.labels ∧ a.entry.t = c.E (c.cut z) (a.h 1) ∧ a.entry.c = a.takes.2.1 + c.E (c.cut z) (a.h 2) ∧
    a.entry.e = a.takes.2.2 + c.E (c.cut z) (a.h 3) ∧
    a.gives = (c.E (c.cut z) (a.h 4), a.takes.2.1, if a.entry.kind = .carried then a.takes.2.2 else dig (pk p, a.y, a.entry))
def Fact (m : Rec (Arg X S F Sd) (F ⊕ F) F (Pub S F) N) (j : Fin N) (p : Pub S F) (a : Item F C) : Prop := Closed c dig m j p a ∧
  if a.entry.kind = .update then a.takes.1 = a.y else ∃ x, Hashed m (.name x) a.takes.2.1 ∧ (j, .name x, a.y) ∈ m.labels
variable {c dig} in
theorem Closed.up {m m' : Rec (Arg X S F Sd) (F ⊕ F) F (Pub S F) N} {j p} {a : Item F C} (h : Closed c dig m j p a) (l : Le m m') : Closed c dig m' j p a :=
  ⟨h.1.up l, h.2.imp fun _ h => ⟨l.2.2 h.1, h.2⟩⟩
variable {c dig} in
theorem Fact.up {m m' : Rec (Arg X S F Sd) (F ⊕ F) F (Pub S F) N} {j p} {a : Item F C} (h : Fact c dig m j p a) (l : Le m m') : Fact c dig m' j p a := by
  refine ⟨h.1.up l, ?_⟩
  have := h.2; split <;> rename_i e
  · rwa [if_pos e] at this
  · rw [if_neg e] at this; exact this.imp fun _ h => ⟨h.1.up l, l.2.2 h.2⟩
theorem KS.place {m : Rec (Arg X S F Sd) (F ⊕ F) F (Pub S F) N} {j : Fin N} {q} (h : m.gens j = some (decide (first ≤ j), q)) (p x y z kind com e) :
    KS c (fun r m' => Le m m' ∧ Closed c dig m' j p r.1 ∧ r.1.y = y ∧ r.1.takes = z ∧ r.1.entry.kind = kind ∧ r.1.gives.2.1 = z.2.1)
      (place dig first hidden j p x y z kind com e : Server X Key S F Sh C P Sd V N _) m :=
  ⟨trivial, fun _ => ⟨trivial, fun w => ⟨⟨q, h⟩, fun v => ⟨⟨rfl, List.subset_cons_self .., List.subset_cons_self ..⟩,
    ⟨⟨w, List.mem_cons_self, rfl⟩, v, List.mem_cons_self, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩⟩⟩⟩

def valueOf (k : Key) (p : Pub S F) : Arg X S F Sd → F → F | .name _, u => c.E k (p.α * u + p.β) | _, u => c.E k u
section Truth
variable {c dig} {m : Rec (Arg X S F Sd) (F ⊕ F) F (Pub S F) N} {T : Arg X S F Sd → Option (F ⊕ F)} (hs : ∀ x u, T x = some u → sup x u)
  (hT : ∀ r ∈ m.us, T r.1 = some r.2) {j : Fin N} {k : Key} {p : Pub S F} (fair : m.Fair (labelling (C := C) (P := P) (Sd := Sd) c.E) T j k p)
include hs hT fair
theorem value {a u y} (h : Hashed m a u) (l : (j, a, y) ∈ m.labels) :
    y = valueOf c k p a u := by
  obtain ⟨w, i, rfl⟩ := h
  obtain ⟨w', e, rfl⟩ := fair.2.2 _ _ l
  cases Option.some.inj ((hT _ i).symm.trans e)
  cases a <;> obtain ⟨v, rfl⟩ := hs _ _ e <;> rfl
variable (two : ∀ a : F, a + a = 0)
include two
theorem anchor_true {a : Item F C} (h : Fact c dig m j p a) (n : a.entry.kind ≠ .update) : c.anchorOk p k a.anchorRow := by
  obtain ⟨⟨h₀, z, l, e₁, e₂, -⟩, h⟩ := h
  rw [if_neg n] at h; obtain ⟨x, hx, l'⟩ := h
  obtain rfl : z = c.E k (a.h 0) := value hs hT fair h₀ l
  refine ⟨e₁.symm, ?_⟩
  simp only [Item.anchorRow, e₂, Cipher.r, add_assoc, two, add_zero]
  exact (value hs hT fair hx l').symm
theorem row_true {a : Item F C × ℕ} (h : Fact c dig m j p a.1) (γ old) {k' n} {w : Fin n → F × F} (hw : ∀ i, c.E k' (w i).1 = (w i).2)
    (lt : a.2 < n) : c.carryOk γ k k' (carryRow c dig p γ w old a) := by
  obtain ⟨⟨h₀, z, l, e₁, e₂, e₃, e₄⟩, h⟩ := h
  obtain rfl : z = c.E k (a.1.h 0) := value hs hT fair h₀ l
  have lt' : (a.2 + 1) % n < n := Nat.mod_lt _ (by omega)
  refine ⟨e₁.symm, ?_⟩
  simp only [carryRow, Cipher.given, Cipher.taken, Cipher.r, lt, lt', dif_pos, hw, e₂, e₃, add_assoc, two, add_zero]
  congr 2
  · rw [e₄]; by_cases e : a.1.entry.kind = .carried <;> simp [e]
  · cases old; rfl
    by_cases e : a.1.entry.kind = .update
    · rw [if_pos e] at h; simp only [← h, if_true]
    · simp [e]
end Truth

structure Agree (t : Desk X Key S F C N) (m : Rec (Arg X S F Sd) (F ⊕ F) F (Pub S F) N) : Prop where
  before : ∀ j ≤ t.gen, ∃ p, m.gens j = some (decide (first ≤ j), p)
  now : m.gens t.gen = some (decide (first ≤ t.gen), t.pub)
  flags : ∀ j l p, m.gens j = some (l, p) → l = decide (first ≤ j)
  later : t.dead ∨ ∀ j, t.gen < j → m.gens j = none
  items : ∀ a ∈ t.items, Fact c dig m t.gen t.pub a
  slots : ∀ s ∈ t.slots, Hashed m (.name s.x) s.last.2.1
variable {c dig first} in
theorem Agree.up {t : Desk X Key S F C N} {m m' : Rec (Arg X S F Sd) (F ⊕ F) F (Pub S F) N} (a : Agree c dig first t m) (l : Le m m') : Agree c dig first t m' :=
  ⟨l.1 ▸ a.before, l.1 ▸ a.now, l.1 ▸ a.flags, l.1 ▸ a.later, fun x i => (a.items x i).up l, fun x i => (a.slots x i).up l⟩
variable {c dig first} in
theorem Agree.dead {t : Desk X Key S F C N} {m : Rec (Arg X S F Sd) (F ⊕ F) F (Pub S F) N} (a : Agree c dig first t m) : Agree c dig first { t with dead := true } m :=
  ⟨a.before, a.now, a.flags, .inl rfl, a.items, a.slots⟩
theorem early {m : Rec (Arg X S F Sd) (F ⊕ F) F (Pub S F) N} {j : Fin N} (f : ∀ i l p, m.gens i = some (l, p) → l = decide (first ≤ i)) (n : ∀ i, j < i → m.gens i = none)
    (h : decide (first ≤ j) = false) : m.Early := fun i l p e => by
  rw [f i l p e, decide_eq_false_iff_not] at *
  have : i ≤ j := not_lt.1 fun g => by simp [n i g] at e
  omega
theorem known {m : Rec (Arg X S F Sd) (F ⊕ F) F (Pub S F) N} {j p} : m.Holds (labelling (C := C) (P := P) (Sd := Sd) c.E) c.rel sup (.direct p []) j j p p :=
  fun _ _ _ _ _ f _ e => ⟨f.1, e rfl, nofun⟩
variable (set : Setting F Sh) (hA : ∀ l, ∀ s ∈ cutA l, s ⊆ l) (hC : ∀ l, ∀ s ∈ cut l, s ⊆ l)
include set hA hC
theorem server_true (q) (t : Desk X Key S F C N) (m : Rec (Arg X S F Sd) (F ⊕ F) F (Pub S F) N) (h : Agree c dig first t m) :
    KS c (fun r => Agree c dig first r.2) (server (V := V) (P := P) c dig le cutA cut first hidden b q t) m := by
  have two : ∀ a : F, a + a = 0 := have := set.1; CharTwo.add_self_eq_zero
  cases q with
  | pass q =>
    have := Rec.next_pass (S := Says S F Sh) (R := Ora.Ans S F C P Sd) (V := V) (Key := Key) (P := P) q m
    exact ⟨trivial, fun r => h.up ⟨(this r).1, (this r).2.2.2, (this r).2.1 ▸ fun _ => id⟩⟩
  | put new x₀ x₁ com e =>
    rw [server_put]; split; exact h
    generalize (if b then x₁ else x₀) = x
    rcases e' : t.slots.find? _ with _ | s
    · refine (KS.hash _ m).bind fun u m₁ a₁ => (KS.label _ (h.up a₁.1).now).bind fun y m₂ a₂ => ?_
      have h₂ := h.up (a₁.1.trans a₂.1)
      split; exact h₂.dead
      refine .map ((KS.place c dig first hidden h₂.now ..).mono fun r m₃ a₃ => ?_)
      have h₃ := h₂.up a₃.1
      have hu := a₁.2.up (a₂.1.trans a₃.1)
      refine ⟨h₃.before, h₃.now, h₃.flags, h₃.later, fun a i => ?_, fun a i => ?_⟩ <;> rcases List.mem_append.1 i with i | i
      · exact h₃.items a i
      · rw [List.mem_singleton.1 i]
        exact ⟨a₃.2.1, by rw [a₃.2.2.2.2.1, if_neg nofun, a₃.2.2.2.1, a₃.2.2.1]; exact ⟨x, hu, a₃.1.2.2 a₂.2⟩⟩
      · exact h₃.slots a i
      · rw [List.mem_singleton.1 i]; exact a₃.2.2.2.2.2 ▸ hu
    · simp only [Option.elim, renew]; split; exact h.dead
      refine .map ((KS.place c dig first hidden h.now ..).mono fun r m₃ a₃ => ?_)
      have h₃ := h.up a₃.1
      refine ⟨h₃.before, h₃.now, h₃.flags, h₃.later, fun a i => ?_, fun a i => ?_⟩
      · rcases List.mem_append.1 i with i | i
        · exact h₃.items a i
        · rw [List.mem_singleton.1 i]; exact ⟨a₃.2.1, by rw [a₃.2.2.2.2.1, if_pos rfl, a₃.2.2.2.1, a₃.2.2.1]⟩
      · replace i := List.mem_map.1 i; obtain ⟨a, i, rfl⟩ := i
        split
        · exact a₃.2.2.2.2.2 ▸ h₃.slots s (found e').1
        · exact h₃.slots a i
  | audit ys =>
    rw [server]; split; exact h
    rename_i n
    refine .map ((KS.prove h.now h.now (early first h.flags (h.later.resolve_left n)) (fun T k k' hs hT f _ e => ?_)
      (by simp [Says.pubs])).mono fun _ _ e => e ▸ h)
    refine ⟨f.1, e rfl, fun a i => ?_⟩
    replace i := List.mem_map.1 i; obtain ⟨a, i, rfl⟩ := i
    obtain ⟨y, -, i⟩ := List.mem_filterMap.1 i
    exact anchor_true hs hT f two (h.items a (List.mem_of_find?_eq_some i)) (by have := List.find?_some i; exact (of_decide_eq_true this).2)
  | lookup x =>
    rw [server]; split; exact h
    rename_i n
    refine (KS.hash _ m).bind fun u m₁ a₁ => (KS.label _ (h.up a₁.1).now).bind fun y m₂ a₂ => ?_
    have h₂ := h.up (a₁.1.trans a₂.1)
    refine (KS.prove h₂.now h₂.now (early first h₂.flags (h₂.later.resolve_left fun e => n (.inl e)))
      (fun T k k' hs hT f _ e => ?_) (by simp [Says.pubs])).bind fun _ _ e => e ▸ h₂
    refine ⟨f.1, e rfl, fun a i => ?_⟩
    rw [List.mem_singleton.1 i, label, if_neg (by simp [show t.pub.odd = false from f.2.1])]
    exact (value hs hT f (a₁.2.up a₂.1) a₂.2).symm
  | rotate e =>
    rw [server_rotate]; split; swap; exact h
    rename_i g
    have o := h.later.resolve_left g.1
    generalize hj : (⟨_, g.2⟩ : Fin N) = j
    have lt : t.gen < j := hj ▸ Nat.lt_succ_self _
    have nx i (l : i ≤ j) (n : i ≠ j) : i ≤ t.gen := by subst hj; exact Nat.lt_succ_iff.1 (lt_of_le_of_ne l fun e => n (Fin.ext e))
    refine (KS.prove h.now h.now (early first h.flags o) (known c) (by simp [Says.pubs])).bind fun π₀ _ e₉ => e₉ ▸ ?_
    refine KS.bind (Post := fun p m' => m' = { m with gens := update m.gens j (some (decide (first ≤ j), p)) }) ⟨o j lt, fun _ => rfl⟩
      fun p m₀ e₀ => ?_
    have g₁ : m₀.gens j = some (decide (first ≤ j), p) := e₀ ▸ update_self ..
    have g₀ i (n : i ≠ j) : m₀.gens i = m.gens i := e₀ ▸ update_of_ne n ..
    have h₀ : Agree c dig first { t with dead := true } m₀ := ⟨fun i l => (g₀ i (l.trans_lt lt).ne).symm ▸ h.before i l,
      (g₀ _ lt.ne).trans h.now, fun i l q e => by
        by_cases n : i = j
        · subst n; exact ((Prod.mk.inj (Option.some.inj (e.symm.trans g₁))).1)
        · exact h.flags i l q (g₀ i n ▸ e), .inl rfl, e₀ ▸ h.items, e₀ ▸ h.slots⟩
    have none i (l : j < i) : m₀.gens i = none := (g₀ i l.ne').trans (o i (lt.trans l))
    refine (KS.loop (D := fun (s : Slot X Key S F C) (y : F) (m : Rec (Arg X S F Sd) (F ⊕ F) F (Pub S F) N) => (j, Arg.name s.x, y) ∈ m.labels) (fun _ _ _ _ d l => l.2.2 d) t.slots
      fun s _ m l => KS.label _ (l.1 ▸ g₁)).bind fun ys m₁ a₁ => ?_
    split; exact h₀.up a₁.1
    refine (KS.loop (D := fun (s : Slot X Key S F C × F) (r : Slot X Key S F C × Item F C × Opening Key C) (m : Rec (Arg X S F Sd) (F ⊕ F) F (Pub S F) N) => r.1 = s.1 ∧ Fact c dig m j p r.2.1 ∧ r.2.1.entry.kind = .carried ∧
      Hashed m (.name s.1.x) r.2.1.gives.2.1) (fun _ _ _ _ d l => ⟨d.1, d.2.1.up l, d.2.2.1, d.2.2.2.up l⟩) (t.slots.zip ys)
      fun s hs m l => .map ((KS.place c dig first hidden (l.1 ▸ a₁.1.1 ▸ g₁) ..).mono fun r m' a => ?_)).bind fun r m₂ a₂ => ?_
    · have hu := (h₀.slots _ (List.of_mem_zip hs).1).up (a₁.1.trans (l.trans a.1))
      exact ⟨a.1, rfl, ⟨a.2.1, by
        rw [a.2.2.2.2.1, if_neg nofun, a.2.2.2.1, a.2.2.1]; exact ⟨_, hu, (l.trans a.1).2.2 (List.forall₂_zip a₁.2 hs)⟩⟩,
        a.2.2.2.2.1, a.2.2.2.2.2 ▸ hu⟩
    have l₂ := a₁.1.trans a₂.1
    have er m (l : Le m₀ m) := early first (h₀.up l).flags (l.1 ▸ none)
    have new : ∀ a ∈ sorted le (r.map (·.2.1)), Fact c dig m₂ j p a ∧ a.entry.kind = .carried := fun a i => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_mergeSort.1 i)
      obtain ⟨_, _, d⟩ := forall₂_right a₂.2 x hx; exact ⟨d.2.1, d.2.2.1⟩
    rw [carry_eq]
    refine .map ((KS.prove (l₂.1 ▸ g₁) (l₂.1 ▸ g₁) (er _ l₂) (known c) (by simp [Says.pubs])).bind fun _ _ e => e ▸ ⟨trivial, fun γ => ?_⟩)
    change KS c _ (masks .. >>= _) m₂
    have : Inhabited F := ⟨0⟩
    rw [masks, each_eq _ fun i => do let a ← hashOf (.mask γ.2 i); let z : F ← back' (.label j (first ≤ j) (.mask γ.2 i)); pure (a, z)]
    refine KS.bind (Post := fun w m => Le m₂ m ∧ ∀ i : Fin _, Hashed m (.mask γ.2 i) (w i).1 ∧ (j, .mask γ.2 i, (w i).2) ∈ m.labels)
      (.map ((KS.loop (D := fun (i : ℕ) (x : F × F) (m : Rec (Arg X S F Sd) (F ⊕ F) F (Pub S F) N) => Hashed m (.mask γ.2 i) x.1 ∧ (j, Arg.mask γ.2 i, x.2) ∈ m.labels)
        (fun _ _ _ _ d l => ⟨d.1.up l, l.2.2 d.2⟩) _ fun i _ m l => ?_).mono fun w m a => ⟨a.1, fun i => ?_⟩)) fun w m₃ a₃ => ?_
    · exact (KS.hash _ m).bind fun u m' a => (KS.label _ (a.1.1 ▸ l.1 ▸ l₂.1 ▸ g₁)).bind fun y m'' a' => ⟨a.1.trans a'.1, a.2.up a'.1, a'.2⟩
    · have := a.2.length_eq
      have lt : i.val < w.length := by simp [← this]
      simpa [lt] using List.forall₂_iff_get.1 a.2 |>.2 i (by simp) lt
    have l₃ := l₂.trans a₃.1
    have h₃ := h₀.up l₃
    have g₃ : m₃.gens j = _ := l₃.1 ▸ g₁
    refine .map ?_; unfold proofsOf
    refine KS.bind (.proofs _ fun rows hr => .prove h₃.now g₃ (er _ l₃) (fun T k k' hs hT f f' _ => ?_) (by simp [Says.pubs])) fun _ _ e => ?_
    · refine ⟨f.1, f'.1, fun a i => ?_⟩
      replace i := List.mem_map.1 (hC _ _ hr i); obtain ⟨a, i, rfl⟩ := i
      refine row_true hs hT f two (h₃.items _ (List.mem_mergeSort.1 (List.fst_mem_of_mem_zipIdx i))) _ _
        (fun i => (value hs hT f' (a₃.2 i).1 (a₃.2 i).2).symm) ?_
      have := (List.mem_zipIdx' i).1; simp [sorted] at this; omega
    subst e
    refine KS.bind (.proofs _ fun rows hr => .prove g₃ g₃ (er _ l₃) (fun T k k' hs hT f f' _ => ?_) (by simp [Says.pubs])) fun _ _ e => ?_
    · refine ⟨f.1, f'.1, fun a i => ?_⟩
      replace i := List.mem_map.1 (hC _ _ hr i); obtain ⟨a, i, rfl⟩ := i
      refine row_true hs hT f two ((new _ (List.fst_mem_of_mem_zipIdx i)).1.up a₃.1) _ _
        (fun i => (value hs hT f' (a₃.2 i).1 (a₃.2 i).2).symm) ?_
      have := (List.mem_zipIdx i).2.1; simpa [sorted] using this
    subst e
    refine KS.bind (.proofs _ fun rows hr => .prove g₃ g₃ (er _ l₃) (fun T k k' hs hT f _ e => ?_) (by simp [Says.pubs])) fun _ _ e => ?_
    · refine ⟨f.1, e rfl, fun a i => ?_⟩
      replace i := List.mem_map.1 (hA _ _ hr i); obtain ⟨a, i, rfl⟩ := i
      exact anchor_true hs hT f two ((new _ i).1.up a₃.1) (by rw [(new _ i).2]; nofun)
    · subst e
      refine ⟨fun i l => ?_, l₃.1 ▸ g₁, h₃.flags, .inr (l₃.1 ▸ none), fun a i => (new a i).1.up a₃.1, fun s i => ?_⟩
      · by_cases n : i = j
        · exact ⟨p, n ▸ l₃.1 ▸ g₁⟩
        · exact h₃.before i (nx i l n)
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 i
        obtain ⟨_, _, d⟩ := forall₂_right a₂.2 x hx; exact d.1 ▸ d.2.2.2.up a₃.1
  | steal j =>
    rw [server]; split; swap; exact h
    rename_i g
    obtain ⟨p, e⟩ := h.before j g.1
    exact ⟨⟨p, by rwa [decide_eq_false g.2.not_ge] at e⟩, fun _ => ⟨h.before, h.now, h.flags, h.later, h.items, h.slots⟩⟩
theorem run_true [NeZero N] (A : Attacker X Key S F Sh C P Sd V N) :
    Orderly (labelling c.E) c.rel Says.pubs sup (fun _ _ => True) (sealed c (run c dig le cutA cut first hidden b A)) := by
  refine ⟨rfl, fun p => ?_⟩
  change Order.Keeps _ _ (Prog.via _ (Prod.fst <$> _)) _
  rw [via_map, via_serve]
  refine .map ((Order.Keeps.serve (J := Agree c dig first) (server_true c dig le cutA cut first hidden set hA hC) A
    ⟨fun j l => ⟨p, ?_⟩, by simp [Rec.next], fun j l q e => ?_, .inr fun j l => by simp [Rec.next, l.ne', Rec.empty], by simp, by simp⟩).mono
    fun _ _ _ => trivial)
  · rw [show j = 0 from le_antisymm l (Fin.zero_le _)]; simp [Rec.next]
  · by_cases h : j = 0
    · subst h; simp [Rec.next] at e; simp [← e.1]
    · simp [Rec.next, h, Rec.empty] at e
end Vrf.Transparency.Anchored
