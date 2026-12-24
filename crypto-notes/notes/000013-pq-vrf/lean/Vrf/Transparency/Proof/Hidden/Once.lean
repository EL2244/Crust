import Vrf.Transparency.Proof.Hidden.Shares
/-! # Late labels of entries, masks and hidden names are asked for once -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Vrf.Transparency.Anchored
open Classical Common Vrf.Nizk Vrf.Core Vrf.Early Alternating Function
open scoped ENNReal
variable {X Key S F Sh C Sd Z P K α β ρ : Type} [Field F] [Fintype F] [AddCommGroup Sh] {V : Z → Type} {N : ℕ}
variable (c : Cipher Key F Sh) (dig : Placed S F C → F) (le : F → F → Bool)
  (cutA : List (AnchorRow F) → List (List (AnchorRow F))) (cut : List (CarryRow F Sh) → List (List (CarryRow F Sh)))
  (first : ℕ) (hidden : X → Prop) {b : Bool} [Inhabited C]
/-- The late generations that have begun, and the late labels that were asked for. -/
abbrev Used (X S F Sd : Type) (N : ℕ) := List (Fin N) × List (Fin N × Arg X S F Sd)
def okB : BQ X S F Sh C P Sd Z N → Used X S F Sd N → Prop | .label j true a, m => j ∈ m.1 ∧ (once hidden a → (j, a) ∉ m.2) | _, _ => True
def nextB : BQ X S F Sh C P Sd Z N → Used X S F Sd N → (Used X S F Sd N) | .pub j true, m => (j :: m.1, m.2) | .label j true a, m => (m.1, (j, a) :: m.2) | _, m => m
def down : Mid X S F Sh C P Sd Z N → (BQ X S F Sh C P Sd Z N) | .inl q => q | .inr x => .label x.1 x.2.1 (.entry x.2.2.2.1 x.2.2.2.2)
variable (Key V) in
def orderB : Order (BR X Key S F Sh C P Sd V N) (Used X S F Sd N) := ⟨okB hidden, fun q m _ => nextB q m⟩
variable (Key V) in
def orderM : Order (Mid.Ans X Key S F Sh C P Sd V N) (Used X S F Sd N) := ⟨fun q => okB hidden (down q), fun q m _ => nextB (down q) m⟩
def Sub (m' m : Used X S F Sd N) : Prop := m.1 ⊆ m'.1 ∧ m'.2 ⊆ m.2
variable {hidden}
theorem Sub.ok {m' m : Used X S F Sd N} (h : Sub m' m) {q : BQ X S F Sh C P Sd Z N} (o : okB hidden q m) : okB hidden q m' := by
  rcases q with _ | _ | ⟨j, _ | _, a⟩ | _ | _ <;> first | trivial | exact ⟨h.1 o.1, fun e i => o.2 e (h.2 i)⟩
theorem Sub.next {m' m : Used X S F Sd N} (h : Sub m' m) (q : BQ X S F Sh C P Sd Z N) : Sub (nextB q m') (nextB q m) := by
  rcases q with _ | ⟨j, _ | _⟩ | ⟨j, _ | _, a⟩ | _ | _ <;>
    first | exact h | exact ⟨List.cons_subset_cons _ h.1, h.2⟩ | exact ⟨h.1, List.cons_subset_cons _ h.2⟩
theorem Sub.skip {m' m : Used X S F Sd N} (h : Sub m' m) (j l a) : Sub m' (nextB (.label j l a : BQ X S F Sh C P Sd Z N) m) := by
  cases l; exacts [h, ⟨h.1, List.subset_cons_of_subset _ h.2⟩]
theorem keeps_serve {τ} {k : (x : Mid X S F Sh C P Sd Z N) → τ → Below X Key S F Sh C P Sd V N (Mid.Ans X Key S F Sh C P Sd V N x × τ)} (hk : ∀ x t m m', Sub m' m → okB hidden (down x) m →
      (orderB Key V hidden).Keeps (fun _ m'' => Sub m'' (nextB (down x) m)) (k x t) m') {T : Server X Key S F Sh C P Sd V N α} :
    ∀ {m} t m', (orderM Key V hidden).Keeps (fun _ _ => True) T m → Sub m' m → (orderB Key V hidden).Keeps (fun _ _ => True) (T.serve k t) m' := by
  induction T with
  | ret a => intros; trivial
  | draw l f ih => exact fun t m' h s x => ih x t m' (h x) s
  | ask x f ih => exact fun t m' h s => (hk x t _ m' s h.1).bind fun r m'' s' => ih r.1 r.2 m'' (h.2 _) s'
theorem keeps_sealAt {m m' : Used X S F Sd N} (s : Sub m' m) {j l p y} (o : okB hidden (.label j l (.entry p y) : BQ X S F Sh C P Sd Z N) m) (v) :
    (orderB Key V hidden).Keeps (fun _ m'' => Sub m'' (nextB (.label j l (.entry p y) : BQ X S F Sh C P Sd Z N) m)) (sealAt c j l p y v : Below X Key S F Sh C P Sd V N _) m' :=
  ⟨trivial, fun _ => ⟨s.ok o, fun _ => s.next _⟩⟩
theorem keeps_plant (i w) {T : Server X Key S F Sh C P Sd V N α} (h : (orderM Key V hidden).Keeps (fun _ _ => True) T ([], [])) :
    (orderB Key V hidden).Keeps (fun _ _ => True) (Prod.fst <$> T.serve (sow c i w) (0, [], none)) ([], []) := by
  refine .map (keeps_serve (fun x t m m' s o => ?_) _ _ h ⟨fun _ => id, fun _ => id⟩)
  have pt p y : (orderB Key V hidden).Keeps (fun _ m'' => m'' = m') (pts w t.2.2 p y : Below X Key S F Sh C P Sd V N _) m' := by
    unfold pts; split; exacts [rfl, ⟨trivial, fun _ => rfl⟩]
  induction x using cases_mid with
  | h₁ z => exact .map ((pt ..).mono fun _ _ e => e ▸ s)
  | h₂ q o' => rw [plant_other c _ _ o']; exact .map (.call (s.ok o) fun _ => s.next _)
  | h₃ j late hid p y =>
    refine .map ?_; split_ifs
    · exact ⟨trivial, fun _ => ⟨trivial, fun _ _ => s.skip ..⟩⟩
    · exact ⟨trivial, fun _ => s.skip ..⟩
    · exact .map ((pt ..).bind fun _ _ e => e ▸ keeps_sealAt c s o _)
theorem keeps_sealed {T : Server X Key S F Sh C P Sd V N α} : ∀ {m} m', (orderM Key V hidden).Keeps (fun _ _ => True) T m → Sub m' m →
    (orderB Key V hidden).Keeps (fun _ _ => True) (sealed c T) m' := by
  induction T with
  | ret a => intros; trivial
  | draw l f ih => exact fun m' h s x => ih x m' (h x) s
  | ask x f ih =>
    intro m m' h s
    refine Order.Keeps.bind (Post := fun _ m'' => Sub m'' (nextB (down x) m)) ?_ fun r m'' s' => ih r m'' (h.2 _) s'
    rcases x with q | ⟨j, l, _, p, y⟩
    · exact .call (s.ok h.1) fun _ => s.next _
    · exact ⟨trivial, fun _ => keeps_sealAt c s h.1 _⟩

/-! ## The server -/
def Adds (m : Used X S F Sd N) (l : List (Fin N × Arg X S F Sd)) (m' : Used X S F Sd N) : Prop := m'.1 = m.1 ∧ m'.2 ⊆ l ++ m.2
theorem adds_label (j : Fin N) (l : Bool) (a) (m : Used X S F Sd N) : Adds m [(j, a)] (nextB (.label j l a : BQ X S F Sh C P Sd Z N) m) := by
  cases l; exacts [⟨rfl, List.subset_cons_self ..⟩, ⟨rfl, fun _ => id⟩]
theorem ok_label {j : Fin N} {a} {m : Used X S F Sd N} (h : first ≤ j → j ∈ m.1 ∧ (once hidden a → (j, a) ∉ m.2)) :
    okB hidden (.label j (first ≤ j) a : BQ X S F Sh C P Sd Z N) m := by
  by_cases e : first ≤ j
  · rw [decide_eq_true e]; exact h e
  · rw [decide_eq_false e]; trivial
theorem keeps_cells {j : Fin N} {f : α → Server X Key S F Sh C P Sd V N β} (cell : α → Arg X S F Sd)
    (h : ∀ a m, (first ≤ j → j ∈ m.1 ∧ (j, cell a) ∉ m.2) → (orderM Key V hidden).Keeps (fun _ => Adds m [(j, cell a)]) (f a) m) (l : List α) :
    ∀ m, (l.map cell).Nodup → (first ≤ j → j ∈ m.1) → (∀ a ∈ l, (j, cell a) ∉ m.2) →
    (orderM Key V hidden).Keeps (fun _ => Adds m (l.map fun a => (j, cell a))) (l.mapM f) m := by
  induction l with
  | nil => exact fun m _ _ _ => ⟨rfl, fun _ => id⟩
  | cons a l ih =>
    intro m d g n
    rw [List.map_cons, List.nodup_cons] at d
    rw [List.mapM_cons]
    refine (h a m fun e => ⟨g e, n a List.mem_cons_self⟩).bind fun _ m₁ e => (ih m₁ d.2 (e.1 ▸ g) fun x hx i => ?_).bind fun _ m₂ e' =>
      ⟨e'.1.trans e.1, fun x i => ?_⟩
    · rcases List.mem_cons.1 (e.2 i) with i | i
      · exact d.1 (List.mem_map.2 ⟨x, hx, (Prod.mk.inj i).2⟩)
      · exact n x (List.mem_cons_of_mem _ hx) i
    · have := e'.2 i; have := @e.2 x; simp only [List.mem_append, List.map_cons, List.mem_cons] at *; tauto
theorem each_eq {Q : Type} {R : Q → Type} (n : ℕ) [Inhabited α] (f : ℕ → Prog Q R α) :
    each n (fun i => f i) = (fun l i => l[i.val]!) <$> (List.range n).mapM f := by
  induction n generalizing f with
  | zero => exact congrArg Prog.ret (Subsingleton.elim ..)
  | succ n ih =>
    rw [List.range_succ_eq_map, List.mapM_cons, List.mapM_map, each_succ, _root_.map_bind]
    congr 1; funext a
    rw [show (fun i : Fin n => f i.succ) = fun i : Fin n => (f ∘ Nat.succ) i from rfl, ih, bind_map_left, _root_.map_bind]
    congr 1; funext l
    exact congrArg Prog.ret (funext fun i => by cases i using Fin.cases <;> simp)
theorem keeps_proofs {f : α → Says S F Sh} {i j l} (L : List α) (m : Used X S F Sd N) :
    (orderM Key V hidden).Keeps (fun _ m' => m' = m) (L.mapM fun a => (back' (.prove (f a) i j l) : Server X Key S F Sh C P Sd V N (Option P))) m := by
  induction L with
  | nil => rfl
  | cons a L ih => rw [List.mapM_cons]; exact ⟨trivial, fun _ => ih.bind fun _ _ e => e⟩
theorem keeps_label {j : Fin N} {a} {m : Used X S F Sd N} (h : first ≤ j → j ∈ m.1 ∧ (j, a) ∉ m.2) :
    (orderM Key V hidden).Keeps (fun _ => Adds m [(j, a)]) (back' (.label j (first ≤ j) a) : Server X Key S F Sh C P Sd V N F) m :=
  ⟨ok_label first fun g => ⟨(h g).1, fun _ => (h g).2⟩, fun _ => adds_label ..⟩
theorem keeps_masks {j : Fin N} (s : Sd) (n) (m : Used X S F Sd N) (h : first ≤ j → j ∈ m.1) (h' : ∀ i, (j, .mask s i) ∉ m.2) :
    (orderM Key V hidden).Keeps (fun _ => Adds m ((List.range n).map fun i => (j, .mask s i))) (masks first j s n : Server X Key S F Sh C P Sd V N _) m := by
  have : Inhabited F := ⟨0⟩
  rw [masks, each_eq _ fun i => do let a ← hashOf (.mask s i); let z : F ← back' (.label j (first ≤ j) (.mask s i)); pure (a, z)]
  refine .map (keeps_cells first (.mask s) (fun i m h => ?_) _ m
    (List.nodup_range.map fun _ _ e => (Arg.mask.inj e).2) h fun i _ => h' i)
  exact ⟨trivial, fun _ => (keeps_label first h).bind fun _ _ e => e⟩
theorem keeps_rows (i : Fin N) (q j p γ l l' l'') (m : Used X S F Sd N) : (orderM Key V hidden).Keeps (fun _ m' => m' = m) (proofsOf cutA cut first i q j p γ l l' l'' : Server X Key S F Sh C P Sd V N _) m := by
  unfold proofsOf
  iterate 3 (refine (keeps_proofs _ _).bind fun _ _ e => ?_; subst e)
  rfl
def Known (hidden : X → Prop) (t : Desk X Key S F C N) : Arg X S F Sd → Prop
  | .name x => hidden x → x ∈ t.slots.map (·.x) | .entry _ y => y ∈ t.items.map (·.y) | .mask .. => True
def Tidy (first : ℕ) (hidden : X → Prop) (t : Desk X Key S F C N) (m : Used X S F Sd N) : Prop := (first ≤ t.gen → t.gen ∈ m.1) ∧
  (t.dead ∨ ∀ e ∈ m.2, e.1 ≤ t.gen ∧ (e.1 = t.gen → first ≤ t.gen → Known hidden t e.2))
theorem keeps_place {j : Fin N} {p : Pub S F} {x : X} {y z kind com e} {m : Used X S F Sd N} (h : first ≤ j → j ∈ m.1 ∧ (j, .entry (pk p) y) ∉ m.2) :
    (orderM Key V hidden).Keeps (fun r m' => r.1.y = y ∧ Adds m [(j, .entry (pk p) y)] m') (place dig first hidden j p x y z kind com e : Server X Key S F Sh C P Sd V N _) m :=
  ⟨ok_label first fun g => ⟨(h g).1, fun _ => (h g).2⟩, fun _ => ⟨rfl, adds_label ..⟩⟩
theorem server_once (q) (t : Desk X Key S F C N) (m : Used X S F Sd N) (h : Tidy first hidden t m ∧ Neat Sh b t) :
    (orderM Key V hidden).Keeps (fun r => Tidy first hidden r.2) (server (P := P) c dig le cutA cut first hidden b q t) m := by
  obtain ⟨h, hs⟩ := h
  cases q with
  | pass q => exact ⟨trivial, fun _ => h⟩
  | put new x₀ x₁ com e =>
    rw [server_put]; split; exact h
    rename_i rf
    have o := h.2.resolve_left fun e => rf (.inl e)
    generalize (if b then x₁ else x₀) = x
    rcases e' : t.slots.find? _ with _ | s
    · refine ⟨trivial, fun u => ⟨ok_label first fun g => ⟨h.1 g, fun hx i => missing e' ((o _ i).2 rfl g hx)⟩, fun y => ?_⟩⟩
      have a := adds_label (Sh := Sh) (C := C) (Z := Z) (P := P) t.gen (first ≤ t.gen) (.name x) m
      change (orderM Key V hidden).Keeps _ (ite ..) (nextB (.label t.gen (first ≤ t.gen) (.name x) : BQ X S F Sh C P Sd Z N) m); generalize nextB (.label t.gen (first ≤ t.gen) (.name x) : BQ X S F Sh C P Sd Z N) m = m₁ at a
      split; exact ⟨a.1 ▸ h.1, .inl rfl⟩
      rename_i fr
      refine .map ((keeps_place dig first fun g => ⟨a.1 ▸ h.1 g, fun i => ?_⟩).mono fun r m₂ a' => ⟨a'.2.1 ▸ a.1 ▸ h.1, .inr fun z i => ?_⟩)
      · exact (List.mem_cons.1 (a.2 i)).elim nofun fun i => fr ((o _ i).2 rfl g)
      · rcases List.mem_cons.1 (a'.2.2 i) with rfl | i
        · exact ⟨le_rfl, fun _ _ => by simp [Known, joined, a'.1]⟩
        rcases List.mem_cons.1 (a.2 i) with rfl | i
        · exact ⟨le_rfl, fun _ _ => by simp [Known, joined]⟩
        refine ⟨(o _ i).1, fun e g => ?_⟩
        have := (o _ i).2 e g
        rcases z with ⟨_, _ | _ | _⟩ <;> simp_all [Known, joined]
    · simp only [Option.elim, renew]; split; exact ⟨h.1, .inl rfl⟩
      rename_i fr
      refine .map ((keeps_place dig first fun g => ⟨h.1 g, fun i => fr ((o _ i).2 rfl g)⟩).mono fun r m₂ a' =>
        ⟨a'.2.1 ▸ h.1, .inr fun z i => ?_⟩)
      rcases List.mem_cons.1 (a'.2.2 i) with rfl | i
      · exact ⟨le_rfl, fun _ _ => by simp [Known, updated, a'.1]⟩
      refine ⟨(o _ i).1, fun e g => ?_⟩
      have := (o _ i).2 e g
      rcases z with ⟨_, _ | _ | _⟩
      · rw [← (found e').2]; simpa only [Known, updated_names] using this
      · simp only [Known, updated, List.map_append]; exact List.mem_append_left _ this
      · trivial
  | audit ys => rw [server]; split; exacts [h, ⟨trivial, fun _ => h⟩]
  | lookup x =>
    rw [server]; split; exact h
    rename_i n
    refine ⟨trivial, fun u => ⟨ok_label first fun g => ⟨h.1 g, fun hx => (n (.inr ⟨g, hx⟩)).elim⟩, fun y => ⟨trivial, fun _ => ?_⟩⟩⟩
    have a := adds_label (Sh := Sh) (C := C) (Z := Z) (P := P) t.gen (first ≤ t.gen) (.name x) m
    refine ⟨a.1 ▸ h.1, h.2.imp_right fun o z i => ?_⟩
    rcases List.mem_cons.1 (a.2 i) with rfl | i
    · exact ⟨le_rfl, fun _ g hx => (n (.inr ⟨g, hx⟩)).elim⟩
    · exact o _ i
  | rotate e =>
    rw [server_rotate]; split; swap; exact h
    rename_i g
    have o := h.2.resolve_left g.1
    generalize hj : (⟨_, g.2⟩ : Fin N) = j
    have lt : t.gen < j := hj ▸ Nat.lt_succ_self _
    refine Order.Keeps.bind (Post := fun _ m' => m' = m) ⟨trivial, fun _ => rfl⟩ fun π₀ _ e₉ => e₉ ▸ ?_
    refine Order.Keeps.bind (Post := fun _ m' => (first ≤ j → j ∈ m'.1) ∧ m.1 ⊆ m'.1 ∧ m'.2 = m.2) (.call trivial fun p => ?_) fun p m₀ a₀ => ?_
    · by_cases e : first ≤ j
      · rw [decide_eq_true e]; exact ⟨fun _ => List.mem_cons_self, List.subset_cons_self .., rfl⟩
      · rw [decide_eq_false e]; exact ⟨fun g => (e g).elim, fun _ => id, rfl⟩
    have new a : (j, a) ∉ m₀.2 := fun i => (o _ (a₀.2.2 ▸ i)).1.not_gt lt
    refine (Order.Keeps.both (keeps_cells first (j := j) (f := fun s => back' (.label j (first ≤ j) (.name s.x))) (fun s : Slot X Key S F C => .name s.x) (fun s m h => keeps_label first h)
      t.slots m₀ ?_ a₀.1 fun _ _ => new _) (leaves_labels first j t.slots)).bind fun ys m₁ ⟨a₁, len⟩ => ?_
    · exact (List.map_map (f := Slot.x) (g := Arg.name)) ▸ hs.nodup.map fun _ _ => Arg.name.inj
    split; exact ⟨fun g => a₁.1 ▸ a₀.2.1 (h.1 g), .inl rfl⟩
    rename_i cl
    refine (Order.Keeps.both (keeps_cells first (j := j) (fun s : Slot X Key S F C × F => .entry (pk p) s.2) (fun s m h => .map ((keeps_place dig first h).mono fun _ _ e => e.2))
      (t.slots.zip ys) m₁ ?_ (a₁.1 ▸ a₀.1) fun s _ i => ?_) (leaves_anchors dig first hidden j p e _)).bind fun r m₂ ⟨a₂, hr⟩ => ?_
    · rw [show (fun s : Slot X Key S F C × F => (Arg.entry (pk p) s.2 : Arg X S F Sd)) = Arg.entry (pk p) ∘ Prod.snd from rfl, ← List.map_map,
        List.map_snd_zip len.le]
      exact (not_not.1 fun n => cl (.inl n)).map fun _ _ e => (Arg.entry.inj e).2
    · exact (List.mem_append.1 (a₁.2 i)).elim (by simp) (new _)
    rw [carry_eq]
    refine .map ⟨trivial, fun _ => ⟨trivial, fun γ => ?_⟩⟩
    change (orderM Key V hidden).Keeps _ (masks .. >>= _) m₂
    refine (keeps_masks first γ.2 _ m₂ (a₂.1 ▸ a₁.1 ▸ a₀.1) fun s i => ?_).bind fun _ m₃ a₃ =>
      .map ((keeps_rows cutA cut first ..).mono fun _ _ e => e ▸ ⟨a₃.1 ▸ a₂.1 ▸ a₁.1 ▸ a₀.1, .inr fun z i => ?_⟩)
    · exact (List.mem_append.1 (a₂.2 i)).elim (by simp) fun i => (List.mem_append.1 (a₁.2 i)).elim (by simp) (new _)
    rcases List.mem_append.1 (a₃.2 i) with i | i
    · obtain ⟨_, -, rfl⟩ := List.mem_map.1 i; exact ⟨le_rfl, fun _ _ => trivial⟩
    rcases List.mem_append.1 (a₂.2 i) with i | i
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 i
      obtain ⟨a, ha, d⟩ := forall₂_right hr.flip s hs
      exact ⟨le_rfl, fun _ _ => List.mem_map.2 ⟨a.2.1, List.mem_mergeSort.2 (List.mem_map_of_mem ha), d.2.1⟩⟩
    rcases List.mem_append.1 (a₁.2 i) with i | i
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 i
      refine ⟨le_rfl, fun _ _ _ => ?_⟩
      rw [← zip_fst len hr] at hs; obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hs
      exact List.mem_map.2 ⟨_, List.mem_map_of_mem ha, rfl⟩
    · have := (o _ (a₀.2.2 ▸ i)).1
      exact ⟨this.trans lt.le, fun e => absurd (this.trans_lt lt) (by rw [e]; exact lt_irrefl _)⟩
  | steal j => rw [server]; split; exacts [⟨trivial, fun _ => h⟩, h]
theorem run_once [NeZero N] (A : Attacker X Key S F Sh C P Sd V N) :
    (orderM Key V hidden).Keeps (fun _ _ => True) (run c dig le cutA cut first hidden b A) ([], []) := by
  refine ⟨trivial, fun p => Order.Keeps.map ((Order.Keeps.serve (J := fun t m => Tidy first hidden t m ∧ Neat Sh b t)
    (fun q t m h => .both (server_once c dig le cutA cut first q t m h) (server_sound c dig le cutA cut first hidden q t h.2)) A
    (s := ⟨0, p, [], [], fun _ => [], false⟩) ⟨⟨fun g => ?_, .inr ?_⟩, .nil, rfl, by simp⟩).mono fun _ _ _ => trivial)⟩
  · rw [decide_eq_true (show first ≤ 0 from g)]; exact List.mem_cons_self
  · cases decide (first ≤ 0) <;> nofun
end Vrf.Transparency.Anchored
