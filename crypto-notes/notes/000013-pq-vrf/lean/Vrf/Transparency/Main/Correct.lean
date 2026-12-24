import Vrf.Transparency.Proof.Correct.Turn
import Vrf.Transparency.Main.Rotatable
import Vrf.Transparency.Proof.Hidden.Once
/-! # What the honest anchored directory emits passes the audits -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Vrf.Transparency.Anchored
open Classical Common Vrf.Nizk Vrf.Core Vrf.Math Alternating Function
variable {X Key S F Sh C Sd Z P α β : Type} [Field F] [Fintype F] [AddCommGroup Sh] [Inhabited C] [Fintype Key] [Nonempty Key] [Fintype S]
  [Nonempty S] {V : Z → Type} {N : ℕ} (c : Cipher Key F Sh) (H : Hash X S F C Sd)
  (γ : Closing S F C (Option P × Option P) → (Fin 4 → F) × Sd) (z : (x : Z) → V x) (k : Fin N → Key × Pub S F)
abbrev BL (X Key S F Sh C P Sd : Type) [Field F] (V : Z → Type) (N : ℕ) :=
  Backlog (Ora.Ans S F C P Sd) (Arg X S F Sd) (F ⊕ F) F Key (Pub S F) V P (Says S F Sh) N
def Runs' (Post : α → BL X Key S F Sh C P Sd V N → Prop) (p : Server X Key S F Sh C P Sd V N α) (l : BL X Key S F Sh C P Sd V N) : Prop :=
  Along (must c.rel k) (answers (labelling c.E) (tables H γ z) k) Post (sealed c p) l
/-- The statements that were given to the prover. -/
def asked (l : BL X Key S F Sh C P Sd V N) : List (Says S F Sh) := l.proofs.map (·.1)
variable {c H γ z k} {l l' : BL X Key S F Sh C P Sd V N}
theorem asked_mono (s : l ⊆ l') : asked l ⊆ asked l' := List.map_subset _ (List.filterMap_subset _ s)
theorem good {j} {x : Key × Pub S F} (h : Made (labelling c.E) (tables H γ z) j x) : Good c H x := by
  simp only [Made, labelling, fixed_left, Alternating.labelling, fixed_seq, fixed_sample, fixed_call, fixed_pure, PMF.pure_bind,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at h
  obtain ⟨κ, -, s, -, rfl⟩ := h
  exact ⟨rfl, rfl, rfl⟩
section Rules
variable {Post Post' : α → BL X Key S F Sh C P Sd V N → Prop} {Post₂ : β → BL X Key S F Sh C P Sd V N → Prop} {p : Server X Key S F Sh C P Sd V N α}
theorem Runs'.bind {f : α → Server X Key S F Sh C P Sd V N β} (h : Runs' c H γ z k Post p l) (h' : ∀ a l, Post a l → Runs' c H γ z k Post₂ (f a) l) :
    Runs' c H γ z k Post₂ (p >>= f) l := by unfold Runs' sealed; rw [via_bind]; exact Along.bind h h'
theorem Runs'.map {f : α → β} (h : Runs' c H γ z k (fun a => Post₂ (f a)) p l) : Runs' c H γ z k Post₂ (f <$> p) l := h.bind fun _ _ r => r
theorem Runs'.mapM_eq {f : α → Server X Key S F Sh C P Sd V N β} (v : α → β) (xs : List α)
    (step : ∀ a ∈ xs, ∀ l', l ⊆ l' → Runs' c H γ z k (fun b l'' => l' ⊆ l'' ∧ b = v a) (f a) l') :
    Runs' c H γ z k (fun bs l' => l ⊆ l' ∧ bs = xs.map v) (xs.mapM f) l := by unfold Runs' sealed; rw [via_mapM]; exact Along.mapM_eq v xs step
theorem Runs'.prove {σ j j' f} (h : Begun j l) (h' : Begun j' l) (r : c.rel σ ((k j).1, (k j').1)) :
    Runs' c H γ z k (fun π l' => l ⊆ l' ∧ σ ∈ asked l' ∧ (σ, π) ∈ l'.proofs) (back' (.prove σ j j' f)) l :=
  ⟨⟨h, h', r⟩, fun _ _ => ⟨List.subset_cons_self .., List.mem_cons_self, List.mem_cons_self⟩⟩
theorem Runs'.proofs {cut : List α → List (List α)} (hc : ∀ l a, a ∈ l ↔ ∃ s ∈ cut l, a ∈ s) {σ : List α → Says S F Sh} {j j' f} (xs)
    (h : Begun j l) (h' : Begun j' l) (r : ∀ s ⊆ xs, c.rel (σ s) ((k j).1, (k j').1)) :
    Runs' c H γ z k (fun _ l' => l ⊆ l' ∧ ∀ a ∈ xs, ∃ s, σ s ∈ asked l' ∧ a ∈ s) ((cut xs).mapM fun s => back' (.prove (σ s) j j' f)) l := by
  unfold Runs' sealed; rw [via_mapM]
  refine (Along.mapM (D := fun s _ l => σ s ∈ asked l) (fun _ _ _ _ i s => asked_mono s i) _ fun s hs l' u =>
    Along.mono (Runs'.prove (h.up u) (h'.up u) (r s fun a i => (hc _ a).2 ⟨s, hs, i⟩)) fun _ _ e => ⟨e.1, e.2.1⟩).mono fun _ _ e => ⟨e.1, fun a i => ?_⟩
  obtain ⟨s, hs, i⟩ := (hc _ a).1 i
  obtain ⟨_, -, d⟩ := forall₂_right e.2.flip s hs
  exact ⟨s, d, i⟩
theorem Runs'.name {j f} (x) (h : Begun j l) {g : F → F → Server X Key S F Sh C P Sd V N β}
    (h' : ∀ l', l ⊆ l' → Runs' c H γ z k Post₂ (g (H.name x) (spot c H (k j) x)) l') :
    Runs' c H γ z k Post₂ (do let u ← hashOf (.name x); let y : F ← back' (.label j f (.name x)); g u y) l :=
  ⟨trivial, fun _ e => ⟨h.up (List.subset_cons_self ..), fun _ e' => by
    cases e; cases e'; exact h' _ (List.subset_cons_of_subset _ (List.subset_cons_self ..))⟩⟩
theorem Runs'.place {j : Fin N} (h : Begun j l) (first hidden x y w kind com e) :
    Runs' c H γ z k (fun r l' => l ⊆ l' ∧ r = minted c H (k j) y w kind com e) (place H.digest first hidden j (k j).2 x y w kind com e) l :=
  ⟨trivial, fun _ e => ⟨trivial, fun _ e' => ⟨h.up (List.subset_cons_of_subset _ (List.subset_cons_self ..)), fun _ e'' =>
    ⟨List.subset_cons_of_subset _ (List.subset_cons_of_subset _ (List.subset_cons_self ..)), by
      cases e; cases e'; cases e''
      exact Prod.ext (congrArg (Item.mk _ _ · _ _) (Fin.cons_self_tail (H.points (pk (k j).2) y))) rfl⟩⟩⟩⟩
end Rules

variable (c H γ k) (le : F → F → Bool) (b : Bool) (p : Pub S F)
def Past (m : Calls X Key S F Sh C P Sd V N) (n : ℕ) (l : BL X Key S F Sh C P Sd V N) : Prop :=
  (∀ m' x a π, (⟨.lookup x, some (a, π)⟩ :: m') <:+ m → Stands c H (view le b p m') (view le b p m) (asked l) x a) ∧
  ∀ i < n, pok H id (closing ((view le b p m).g i) ((view le b p m).g (i + 1))) ⊆ l.proofs
structure Keeps (m : Calls X Key S F Sh C P Sd V N) (t : Desk X Key S F C N) (l : BL X Key S F Sh C P Sd V N) : Prop where
  (pub : t.pub = (k t.gen).2) (older : ∀ j ≤ t.gen, Begun j l) (grown : Grown c H γ k le (view le b p m) t.gen t.items (asked l))
  names : Names c H b (view le b p m) t
  looks : Past c H le b p m (view le b p m).n l
variable {c H γ k le b p} {m : Calls X Key S F Sh C P Sd V N} {t : Desk X Key S F C N}
theorem Keeps.begun (h : Keeps c H γ k le b p m t l) : Begun t.gen l := h.older _ le_rfl
theorem Keeps.up (h : Keeps c H γ k le b p m t l) (s : l ⊆ l') : ∀ j ≤ t.gen, Begun j l' := fun j i => (h.older j i).up s
theorem Keeps.next (h : Keeps c H γ k le b p m t l) {q} (s : l ⊆ l') (st : Step (view le b p m) (view le b p (q :: m)))
    (n : ∀ x a π, q = ⟨.lookup x, some (a, π)⟩ → Stands c H (view le b p m) (view le b p m) (asked l') x a := by nofun) :
    Past c H le b p (q :: m) (view le b p m).n l' :=
  ⟨fun m' x a π i => (List.suffix_cons_iff.1 i).elim (fun e => by cases e; exact n _ _ _ rfl) fun i => (h.looks.1 m' x a π i).step st (asked_mono s),
    fun i lt => by
      rw [st.old i lt, (st.alike (i := i + 1) lt).closing_eq]; exact List.Subset.trans (h.looks.2 i lt) (List.filterMap_subset _ s)⟩
theorem Keeps.same (h : Keeps c H γ k le b p m t l) {q} (s : l ⊆ l') (d : Bool) (e : view le b p (q :: m) = view le b p m := by rfl)
    (n : ∀ x a π, q = ⟨.lookup x, some (a, π)⟩ → Stands c H (view le b p m) (view le b p m) (asked l') x a := by nofun) :
    Keeps c H γ k le b p (q :: m) { t with dead := d } l' :=
  ⟨h.pub, h.up s, e ▸ h.grown.mono (asked_mono s), e ▸ ⟨⟨h.names.1.1, h.names.1.2, h.names.1.3⟩, h.names.2, h.names.3, h.names.4⟩,
    e ▸ h.next s (e ▸ .refl _) n⟩
variable {cutA : List (AnchorRow F) → List (List (AnchorRow F))} {cut : List (CarryRow F Sh) → List (List (CarryRow F Sh))}
  (set : Setting F Sh) (tr : ∀ x y z, le x y → le y z → le x z) (tot : ∀ x y, le x y || le y x)
  (hA : ∀ l a, a ∈ l ↔ ∃ s ∈ cutA l, a ∈ s) (hC : ∀ l a, a ∈ l ↔ ∃ s ∈ cut l, a ∈ s) (first : ℕ) (hidden : X → Prop)
include set tr tot hA hC
theorem server_runs (q) (m) (t : Desk X Key S F C N) (l) (h : Keeps c H γ k le b p m t l) : Runs' c H γ z k
    (fun r => Keeps c H γ k le b p (⟨q, r.1⟩ :: m) r.2) (server c H.digest le cutA cut first hidden b q t) l := by
  have two : ∀ a : F, a + a = 0 := have := set.1; CharTwo.add_self_eq_zero
  have gd := h.grown.good
  have op : c.opens t.pub (k t.gen).1 := h.pub ▸ gd.2.2
  cases q with
  | pass q => exact ⟨trivial, fun _ _ => h.same (List.subset_cons_self ..) _⟩
  | steal j => rw [server]; split; exacts [⟨h.older j (And.left ‹_›), fun _ _ => h.same (List.subset_cons_self ..) _⟩, h.same (.refl _) _]
  | put new x₀ x₁ com e =>
    rw [server_put]; split; exact h.same (.refl _) _
    rcases f : t.slots.find? _ with _ | s
    · refine .name _ h.begun fun l₁ s₁ => ?_
      by_cases n : spot c H (k t.gen) (if b then x₁ else x₀) ∈ t.items.map (·.y)
      · rw [if_pos n]; exact h.same s₁ true
      rw [if_neg n, h.pub]
      refine .map (Along.mono (Runs'.place (h.begun.up s₁) ..) fun r l₂ ⟨s₂, e⟩ => ?_)
      subst e
      have s := List.Subset.trans s₁ s₂
      exact ⟨h.pub, h.up s, (h.grown.mono (asked_mono s)).put (a := (minted ..).1) _ ⟨rfl, _, rfl, rfl⟩ n nofun, h.names.join h.pub h.grown.pk (missing f),
        h.next s (step_put _ _ (minted ..).1.ent nofun)⟩
    · simp only [Option.elim, renew]; split; exact h.same (.refl _) _
      rename_i n
      obtain ⟨hs, e₀⟩ := found f
      rw [h.pub]
      refine .map (Along.mono (Runs'.place h.begun ..) fun r l₂ ⟨s₂, e'⟩ => ?_)
      subst e'
      exact ⟨h.pub, h.up s₂, (h.grown.mono (asked_mono s₂)).put (a := (minted ..).1) _ ⟨rfl, rfl⟩ n nofun, by
        have := h.names.renew (com := com) (e := e) h.pub h.grown.pk hs; rw [e₀] at this; exact this, h.next s₂ (step_put _ _ (minted ..).1.ent nofun)⟩
  | audit ys =>
    rw [server]; split; exact h.same (.refl _) _
    refine .map (Along.mono (Runs'.prove h.begun h.begun ⟨op, rfl, fun a i => ?_⟩) fun π l' e => ?_)
    · replace i := List.mem_map.1 i; obtain ⟨a, i, rfl⟩ := i
      obtain ⟨y, -, f⟩ := List.mem_filterMap.1 i
      have g := List.find?_some f
      exact h.pub ▸ (h.grown.sealed a (List.mem_of_find?_eq_some f)).anchor two (of_decide_eq_true g).2
    · exact ⟨h.pub, h.up e.1, h.grown.audit ys (asked_mono e.1) (h.pub ▸ e.2.1), ⟨h.names.1, h.names.2, h.names.3, h.names.4⟩,
        h.next e.1 (step_audit ..)⟩
  | lookup x =>
    rw [server]; split; exact h.same (.refl _) _
    refine .name _ h.begun fun l₁ s₁ => Runs'.bind (Runs'.prove (h.begun.up s₁) (h.begun.up s₁) ?_) fun π l₂ e => ?_
    · refine ⟨op, rfl, fun a i => ?_⟩
      rw [List.mem_singleton.1 i, label, h.pub, if_neg (by simp [gd.2.1])]; rfl
    · have s := List.Subset.trans s₁ e.1
      exact h.same s _ rfl fun _ _ _ d => by cases d; exact (h.grown.mono (asked_mono s)).stands h.names h.pub x e.2.1
  | rotate e =>
    rw [server_rotate]; split; swap; exact h.same (.refl _) _
    rename_i g
    have hj : ((⟨_, g.2⟩ : Fin N) : ℕ) = t.gen + 1 := rfl
    generalize (⟨_, g.2⟩ : Fin N) = j at hj ⊢
    refine Runs'.bind (Runs'.prove h.begun h.begun (by exact ⟨op, rfl, nofun⟩)) fun π₀ l₀ ⟨s₀, _, k₀⟩ => ⟨trivial, fun p' ⟨e', md⟩ => ?_⟩
    subst e'
    have gd' := good md
    obtain ⟨l₁, s₁, t₁, bg, e₁⟩ : ∃ l₁, l ⊆ l₁ ∧ l₀ ⊆ l₁ ∧ Begun j l₁ ∧ ⟨.pub j (decide (first ≤ j)), (k j).2⟩ :: l₀ = l₁ :=
      ⟨_, List.subset_cons_of_subset _ s₀, List.subset_cons_self .., ⟨_, _, List.mem_cons_self⟩, rfl⟩
    change Runs' c H γ z k _ (labels first j t.slots >>= _) (_ :: l₀)
    rw [e₁]
    refine (Runs'.mapM_eq (fun s => spot c H (k j) s.x) _ fun a _ l' s => ?_).bind fun ys l₂ ⟨s₂, e⟩ => ?_
    · exact ⟨bg.up s, fun _ e => ⟨List.subset_cons_self .., e⟩⟩
    subst e
    split; exact h.same (List.Subset.trans s₁ s₂) _
    rename_i cl
    refine (Runs'.mapM_eq (fun s : Slot X Key S F C × F => (s.1, minted c H (k j) s.2 s.1.last .carried default e)) _ fun a _ l' s =>
      .map (Along.mono (Runs'.place ((bg.up s₂).up s) ..) fun _ _ e => ⟨e.1, congrArg _ e.2⟩)).bind fun r l₃ ⟨s₃, e'⟩ => ?_
    obtain rfl : r = renewed c H (k j) e t.slots := by
      rw [e', show t.slots.zip _ = t.slots.map fun s => (s, spot c H (k j) s.x) by simpa using List.zip_map' (f := id), List.map_map]; rfl
    have b₃ := (bg.up s₂).up s₃
    have u₃ := List.Subset.trans (List.Subset.trans s₁ s₂) s₃
    rw [carry_eq]
    refine .map (Runs'.bind (Runs'.prove b₃ b₃ (by exact ⟨gd'.2.2, rfl, nofun⟩)) fun π₁ l₄ ⟨s₄, _, k₁⟩ => ⟨trivial, fun w₀ ew => ?_⟩)
    obtain ⟨l₅, s₅, e₅, t₅⟩ : ∃ l₅, l₃ ⊆ l₅ ∧ _ :: l₄ = l₅ ∧ l₄ ⊆ l₅ := ⟨_, List.subset_cons_of_subset _ s₄, rfl, List.subset_cons_self ..⟩
    change Runs' c H γ z k _ (masks .. >>= _) (_ :: l₄)
    rw [e₅]
    refine Runs'.bind (Post := fun w l' => l₅ ⊆ l' ∧ w = pads c H (k j).1 w₀.2 _) (by
      unfold Runs' sealed masks; rw [via_each]
      exact Along.each_eq _ fun i l' s => ⟨trivial, fun _ e => ⟨((b₃.up s₅).up s).up (List.subset_cons_self ..), fun _ e' =>
        ⟨List.subset_cons_of_subset _ (List.subset_cons_self ..), by cases e; cases e'; rfl⟩⟩⟩) fun w l₆ ⟨s₆, e⟩ => .map ?_
    subst e ew
    have b₆ := (b₃.up s₅).up s₆
    have u₆ := List.Subset.trans (List.Subset.trans u₃ s₅) s₆
    have sn a (i : a ∈ sorted le ((renewed c H (k j) e t.slots).map (·.2.1))) : Shut c H (k j) a ∧ a.entry.kind = .carried := by
      obtain ⟨s, hs, rfl⟩ : ∃ s ∈ t.slots, (minted c H (k j) (spot c H (k j) s.x) s.last .carried default e).1 = a := by
        simpa [renewed, sorted] using i
      exact ⟨⟨rfl, _, (h.names.kept s hs).name, rfl⟩, rfl⟩
    refine Runs'.bind (Runs'.proofs hC _ (h.begun.up u₆) b₆ fun s i => ?_) fun π₂ l₇ ⟨s₇, p₁⟩ =>
      Runs'.bind (Runs'.proofs hC _ (b₆.up s₇) (b₆.up s₇) fun s i => ?_) fun π₃ l₈ ⟨s₈, p₂⟩ =>
      Runs'.bind (Runs'.proofs hA _ ((b₆.up s₇).up s₈) ((b₆.up s₇).up s₈) fun s i => ?_) fun π₄ l₉ ⟨s₉, p₃⟩ => ?_
    · refine ⟨op, gd'.2.2, fun a u => ?_⟩
      replace i := List.mem_map.1 (i u); obtain ⟨a, i, rfl⟩ := i
      refine h.pub ▸ (h.grown.sealed _ (List.mem_mergeSort.1 (List.fst_mem_of_mem_zipIdx i))).row two _ _ (fun _ => rfl) ?_
      have := (List.mem_zipIdx' i).1; simp [sorted] at this; omega
    · refine ⟨gd'.2.2, gd'.2.2, fun a u => ?_⟩
      replace i := List.mem_map.1 (i u); obtain ⟨a, i, rfl⟩ := i
      refine (sn _ (List.fst_mem_of_mem_zipIdx i)).1.row two _ _ (fun _ => rfl) ?_
      simpa [sorted] using (List.mem_zipIdx i).2.1
    · refine ⟨gd'.2.2, rfl, fun a u => ?_⟩
      replace i := List.mem_map.1 (i u); obtain ⟨a, i, rfl⟩ := i
      exact (sn a i).1.anchor two (by rw [(sn a i).2]; nofun)
    have u₉ := List.Subset.trans (List.Subset.trans (List.Subset.trans u₆ s₇) s₈) s₉
    have := h.grown.turn tr tot set h.names h.pub hj gd' e (π₀, π₁) (π₂ ++ π₃ ++ π₄) cl (asked_mono u₉)
      (fun a i => (p₁ a i).imp fun _ x => ⟨asked_mono s₉ (asked_mono s₈ x.1), x.2⟩) (fun a i => (p₂ a i).imp fun _ x => ⟨asked_mono s₉ x.1, x.2⟩) p₃
    have st := h.grown.step_turn tr tot
    refine (fun nx : Past c H le b p (⟨.rotate e, some _⟩ :: m) _ l₉ => ⟨rfl, fun i d => d.eq_or_lt.elim (· ▸ ((b₆.up s₇).up s₈).up s₉)
      fun d => h.up u₉ i (Nat.lt_succ_iff.1 (lt_of_lt_of_eq d hj)), this.1, this.2, nx.1, fun i lt => ?_⟩) (h.next u₉ (st ..))
    rcases Nat.lt_succ_iff_lt_or_eq.1 lt with lt | rfl
    · exact nx.2 i lt
    have f {a b : BL X Key S F Sh C P Sd V N} (s : a ⊆ b) : a.proofs ⊆ b.proofs := List.filterMap_subset _ s
    simp only [pok, closing, view, update_self, update_of_ne (Nat.succ_ne_self _).symm, h.grown.pk, gd.1, gd'.1, List.cons_subset]
    rw [← h.pub]
    exact ⟨f s₉ (f s₈ (f s₇ (f s₆ (f s₅ (f s₃ (f s₂ (f t₁ k₀))))))), f s₉ (f s₈ (f s₇ (f s₆ (f t₅ k₁)))), List.nil_subset _⟩
theorem emits_runs [NeZero N] (A : Attacker X Key S F Sh C P Sd V N) : Runs' c H γ z k
    (fun a l => ∃ k t, Keeps c H γ k le b a.2.1 a.2.2 t l) (emits c H.digest le cutA cut first hidden b A) [] := ⟨trivial, fun p ⟨e, md⟩ => by
  change Along _ _ _ (Prog.via _ (_ <$> _)) _
  rw [via_map, via_serve]
  refine .map ((Along.serve (J := Keeps c H γ k le b p) (server_runs set tr tot hA hC first hidden) A ?_).mono fun r _ h => ⟨k, r.2, h⟩)
  exact ⟨e, fun _ d => Fin.le_zero_iff'.1 d ▸ ⟨_, _, List.mem_cons_self⟩, ⟨rfl, good md, congrArg pk e, rfl, .nil, nofun, nofun, rfl,
    List.mem_cons_self, nofun, .nil, nofun, nofun, fun _ => .nil⟩, ⟨⟨.nil, rfl, by simp⟩, rfl, nofun, fun _ _ => rfl⟩,
    fun _ _ _ _ i => (nomatch List.suffix_nil.1 i), nofun⟩⟩
omit set tr tot hA hC

theorem correct : Correct := by
  intro X Key S F Sh C Sd Z P K _ _ _ _ _ _ _ _ V N _ c Γ H γ z le cutA cut first hidden b A T
  refine ⟨?_, fun set tr tot hA hC r hr => ?_⟩
  · simp only [T, emits, run, _root_.map_bind, Functor.map_map]
    congr 1; funext p
    conv_rhs => rw [← record_fst A [], serve_map, Functor.map_map]
  obtain ⟨pr, k, t, h⟩ := real_ends (labelling c.E) (tables H γ z) Γ (fun _ => emits_runs set tr tot hA hC first hidden A) r hr
  refine ⟨pr, fun i => h.looks.2 i i.2, fun all tm => ?_⟩
  have e : statements (Backlog.proofs r.2) = asked r.2 :=
    congrArg _ (List.filter_eq_self.2 fun a i => Option.isSome_iff_ne_none.2 (all a i))
  rw [e]
  refine ⟨fun d top ht => h.grown.passes tm d ht, fun l x a π e i he => ?_⟩
  obtain ⟨le', -, s⟩ := h.looks.1 l x a π i
  obtain ⟨a₁, a₂, a₃⟩ := s tm e he
  exact ⟨⟨_, Nat.lt_succ_of_le le'⟩, rfl, ⟨a₁, fun i lt => a₂ i lt (Nat.le_of_lt_succ i.2)⟩, a₃⟩
theorem onTables : OnTables := by
  intro X S F C Sd Z P α _ _ _ _ V ν dig p a ha
  obtain ⟨g, hg, ha⟩ := Transparency.onTables _ _ _ _ _ _ _ _ _ _ p a ha
  refine ⟨⟨fun x => (g (.inl (.inr (.name x)))).elim id id, fun t => g (.inl (.inl (.inl (.inl t)))),
    fun q => g (.inl (.inl (.inl (.inr ((q.odd, q.seed), q.c))))), fun q y => Fin.cons ((g (.inl (.inr (.entry q y)))).elim id id)
      (g (.inl (.inl (.inr (.inl (q, y)))))), dig, fun s i => (g (.inl (.inr (.mask s i)))).elim id id⟩,
    fun x => g (.inl (.inl (.inr (.inr x)))), fun x => g (.inr x), rfl, ?_⟩
  convert ha
  funext q
  rcases q with (((_ | _) | _ | _) | x) | _ <;> try rfl
  have := hg x
  cases x <;> obtain ⟨v, -, e⟩ := (PMF.mem_support_map_iff ..).1 this <;> simp [tables, ← e]
end Vrf.Transparency.Anchored
