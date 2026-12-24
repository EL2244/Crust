import Vrf.Transparency.Proof.Hidden.Shares
/-! # The last step: one simulator for both bits -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Vrf.Transparency.Anchored
open Classical Common Vrf.Nizk Vrf.Core Vrf.Early Alternating Function
open scoped ENNReal
variable {X Key S F Sh C Sd Z P K α β ρ : Type} [Field F] [Fintype F] [AddCommGroup Sh] {V : Z → Type} {N : ℕ}
variable {ω : Type} (c : Cipher Key F Sh) (dig : Placed S F C → F) (le : F → F → Bool)
  (cutA : List (AnchorRow F) → List (List (AnchorRow F))) (cut : List (CarryRow F Sh) → List (List (CarryRow F Sh)))
  (first : ℕ) (hidden : X → Prop) [Inhabited C] (k : Key)

def Slot.blank (s : Slot X Key S F C) : Slot X Key S F C := if h : hidden s.x then ⟨Classical.choose ⟨s.x, h⟩, 0, 0, [], [], [], 0⟩ else s
theorem blank_hidden (s : Slot X Key S F C) : hidden (s.blank hidden).x ↔ hidden s.x := by
  unfold Slot.blank; split <;> rename_i h
  · exact iff_of_true (Classical.choose_spec (⟨s.x, h⟩ : ∃ x, hidden x)) h
  · rfl
theorem blank_open {s : Slot X Key S F C} (h : ¬ hidden s.x) : s.blank hidden = s := dif_neg h
theorem blank_same {s s' : Slot X Key S F C} (h : hidden s.x) (h' : hidden s'.x) : s.blank hidden = s'.blank hidden := by simp [Slot.blank, h, h']
theorem blank_blank (s : Slot X Key S F C) : (s.blank hidden).blank hidden = s.blank hidden := by
  by_cases h : hidden s.x
  · exact blank_same _ ((blank_hidden ..).2 h) h
  · rw [blank_open _ h, blank_open _ h]
/-- What the simulator keeps of the desk. -/
def Desk.blank (t : Desk X Key S F C N) : Desk X Key S F C N :=
  if first ≤ t.gen then { t with items := t.items.map (·.blank), slots := t.slots.map (·.blank hidden) } else t
theorem blank_eq (t : Desk X Key S F C N) : ∃ l l', t.blank first hidden = { t with items := l, slots := l' } ∧ l.map (·.blank) = t.items.map (·.blank) ∧
    List.Forall₂ (fun s s' => (hidden s.x ↔ hidden s'.x) ∧ (¬ (first ≤ t.gen ∧ hidden s.x) → s = s')) t.slots l' := by
  unfold Desk.blank; split <;> rename_i h
  · exact ⟨_, _, rfl, List.map_map, List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun s _ =>
      ⟨(blank_hidden ..).symm, fun n => (blank_open _ fun e => n ⟨h, e⟩).symm⟩)⟩
  · exact ⟨_, _, rfl, rfl, List.forall₂_same.2 fun s _ => ⟨Iff.rfl, fun _ => rfl⟩⟩
def fill (t : Desk X Key S F C N) (cl : List F) : Desk X Key S F C N := { t with slots := List.zipWith (fun s y => { s with last := (y, s.last.2) }) t.slots cl }
def fake (t : Desk X Key S F C N) (new : Bool) (x₀ x₁ : X) (com : C) (e : ℕ) (y : F) (r : Key × (Fin 5 → F) × (Fin 4 → F)) : Option (F × Entry F C) × Desk X Key S F C N :=
  let a : Entry F C := ⟨r.2.2 0, r.2.2 1, r.2.2 2, if new then .registered else .update, com, e⟩
  (some (y, a), { t with
    items := t.items ++ [⟨y, a, r.2.1, 0, 0⟩], names := if new then fun b => (if b then x₁ else x₀) :: t.names b else t.names
    slots := if new then t.slots ++ [Slot.blank hidden ⟨x₀, 0, 0, [], [], [], 0⟩] else t.slots })
/-- The simulator. It draws hidden labels when they are shown. -/
def sim : (q : Call (All X S F C P Sd Z) X F C N) → Desk X Key S F C N → Server X Key S F Sh C P Sd V N (q.Reply (All.Ans X S F C P Sd V) Key S F Sh C P × Desk X Key S F C N)
  | .put new x₀ x₁ com e, t =>
    if ¬ Refused first hidden t new x₀ x₁ ∧ first ≤ t.gen ∧ hidden x₀ ∧ hidden x₁ then do
      let y ← sample (unif F)
      if y ∈ t.items.map (·.y) then pure (none, { t with dead := true }) else fake hidden t new x₀ x₁ com e y <$> rnd k (pk t.pub) y
    else (fun r => (r.1, r.2.blank first hidden)) <$> server c dig le cutA cut first hidden false (.put new x₀ x₁ com e) t
  | .rotate e, t => if h : (¬ t.dead ∧ t.gen.val + 1 < N) ∧ first ≤ t.gen.val + 1 then do
      let cl ← t.slots.mapM fun s => if first ≤ t.gen ∧ hidden s.x then sample (unif F) else pure s.last.1
      (fun r => (r.1, r.2.blank first hidden)) <$> (turn c.flat dig le cutA cut first hidden (fill t cl) ⟨_, h.1.2⟩ e).via (inline k)
    else server c dig le cutA cut first hidden false (.rotate e) t
  | q, t => server c dig le cutA cut first hidden false q t
/-- The desk `t` is behind the simulator's, and `π` gives its hidden pointers. -/
structure Rel (Sh : Type) [AddCommGroup Sh] (first : ℕ) (hidden : X → Prop) (b : Bool) (D : List X) (π : X → F) (t σ : Desk X Key S F C N) : Prop where
  eq : t.blank first hidden = σ
  sound : Neat Sh b t
  ptr : first ≤ t.gen ∧ ¬ t.dead → ∀ s ∈ t.slots, hidden s.x → s.x ∈ D ∧ s.last.1 = π s.x
theorem blank_dead (t : Desk X Key S F C N) : Desk.blank first hidden { t with dead := true } = { t.blank first hidden with dead := true } := by
  unfold Desk.blank; dsimp only; split <;> rfl
variable {first hidden} {b : Bool} {D : List X} {π : X → F}
theorem Rel.dead {t σ : Desk X Key S F C N} {π'} (h : Rel Sh first hidden b D π t σ) : Rel Sh first hidden b D π' { t with dead := true } { σ with dead := true } :=
  ⟨h.eq ▸ blank_dead .., ⟨h.sound.1, h.sound.2, h.sound.3⟩, fun e => (e.2 rfl).elim⟩
theorem map_y {l l' : List (Item F C)} (e : l.map (·.blank) = l'.map (·.blank)) {f : Item F C → α} (h : ∀ a, f a.blank = f a) :
    l.map f = l'.map f := by
  have := congrArg (List.map f) e
  simpa only [List.map_map, comp_def, h] using this

variable (first hidden) in
/-- Calls that touch nothing hidden. -/
def Plain : Call (All X S F C P Sd Z) X F C N → Desk X Key S F C N → Prop
  | .put new x₀ x₁ .., t => ¬ (¬ Refused first hidden t new x₀ x₁ ∧ first ≤ t.gen ∧ hidden x₀ ∧ hidden x₁)
  | .rotate _, t => ¬ ((¬ t.dead ∧ t.gen.val + 1 < N) ∧ first ≤ t.gen.val + 1)
  | _, _ => True
theorem plain_step {t σ : Desk X Key S F C N} (h : Rel Sh first hidden b D π t σ) (q)
    (hq : Plain (P := P) (Sd := Sd) (Z := Z) first hidden q t) :
    Twin (fun r r' => r.1 = r'.1 ∧ Rel Sh first hidden b D π r.2 r'.2)
      (server (V := V) (P := P) (Sd := Sd) c dig le cutA cut first hidden b q t) (sim c dig le cutA cut first hidden k q σ) := by
  suffices Twin (fun r r' => r.1 = r'.1 ∧ r.2.blank first hidden = r'.2 ∧
      (first ≤ r.2.gen ∧ ¬ r.2.dead → ∀ s ∈ r.2.slots, hidden s.x → s.x ∈ D ∧ s.last.1 = π s.x))
      (server (V := V) (P := P) (Sd := Sd) c dig le cutA cut first hidden b q t) (sim c dig le cutA cut first hidden k q σ) from
    (this.leaves (server_sound c dig le cutA cut first hidden q t h.sound) (Hop.leaves_true _)).mono fun r r' e =>
      ⟨e.1.1, e.1.2.1, e.2.1, e.1.2.2⟩
  obtain ⟨l, l', e, e₁, e₂⟩ := blank_eq first hidden t
  obtain rfl := e.symm.trans h.eq
  have fd x (n : ¬ (first ≤ t.gen ∧ hidden x)) : l'.find? (·.x = x) = t.slots.find? (·.x = x) := by
    have := find_rel (f := (·.x = x)) (g := (·.x = x)) e₂ fun s s' d => by
      by_cases e : first ≤ t.gen ∧ hidden s.x
      · rw [decide_eq_false fun e' : s.x = x => n (e' ▸ e), decide_eq_false fun e' : s'.x = x => n ⟨e.1, e' ▸ d.1.1 e.2⟩]
      · rw [d.2 e]
    generalize e₁ : List.find? _ t.slots = o, List.find? _ l' = o' at this
    cases this with
    | none => rfl
    | some d => rw [d.2 ((found e₁).2 ▸ n)]
  cases q with
  | pass q => exact .maps _ fun _ => ⟨rfl, e, h.ptr⟩
  | put new x₀ x₁ com ep =>
    rw [sim]; split
    · exact absurd ‹_› hq
    rw [server_put, server_put]
    have twice : Desk.blank first hidden { t with items := l, slots := l' } = { t with items := l, slots := l' } := by
      rw [← e]; unfold Desk.blank; split <;> simp [*, blank_blank, Item.blank]
    by_cases rf : Refused first hidden t new x₀ x₁
    · rw [if_pos rf, if_pos (show Refused first hidden { t with items := l, slots := l' } new x₀ x₁ from rf)]; exact .pure ⟨rfl, e.trans twice.symm, h.ptr⟩
    rw [if_neg rf, if_neg (show ¬ Refused first hidden { t with items := l, slots := l' } new x₀ x₁ from rf)]
    have hx : x₀ = x₁ := by_contra fun ne => rf (.inr (.inl fun o => o.elim ne fun e => hq ⟨rf, e⟩))
    subst hx
    have n : ¬ (first ≤ t.gen ∧ hidden x₀) := fun e => hq ⟨rf, e.1, e.2, e.2⟩
    have dead : Desk.blank first hidden { t with dead := true } =
        Desk.blank first hidden { t with items := l, slots := l', dead := true } := by
      rw [blank_dead, e]; exact ((blank_dead first hidden _).trans (by rw [twice])).symm
    simp only [ite_self, fd x₀ n]
    rcases e' : t.slots.find? _ with _ | s
    · simp only [Option.elim, join, _root_.map_bind, map_y e₁ (f := (·.y)) fun _ => rfl]
      refine .binds _ fun u => .binds _ fun y => ?_
      split
      · exact .pure ⟨rfl, dead, fun e => (e.2 rfl).elim⟩
      rw [Functor.map_map]
      refine .maps _ fun r => ⟨rfl, ?_, fun g s hs hd => ?_⟩
      · rw [← e]; unfold Desk.blank joined; split <;> simp [*, blank_blank, Item.blank]
      · rcases List.mem_append.1 hs with hs | hs
        · exact h.ptr g s hs hd
        · rw [List.mem_singleton.1 hs] at hd; exact (n ⟨g.1, hd⟩).elim
    · simp only [Option.elim, renew, map_y e₁ (f := (·.y)) fun _ => rfl]
      split
      · exact .pure ⟨rfl, dead, fun e => (e.2 rfl).elim⟩
      rw [Functor.map_map]
      refine .maps _ fun r => ⟨rfl, ?_, fun g s' hs hd => ?_⟩
      · rw [← e]; unfold Desk.blank updated; split <;> rename_i g
        · simp only [List.map_append, List.map_map, Desk.mk.injEq, true_and, and_true]
          refine ⟨rfl, List.map_congr_left fun a _ => ?_⟩
          by_cases ha : hidden a.x
          · have := (blank_hidden hidden a).2 ha
            simp only [comp, show a.x ≠ x₀ from fun e => n ⟨g, e ▸ ha⟩, show (a.blank hidden).x ≠ x₀ from fun e => n ⟨g, e ▸ this⟩,
              if_false, blank_blank]
          · simp only [comp, blank_open _ ha]
        · simp
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hs
        split at hd
        · exact (n ⟨g.1, (found e').2 ▸ hd⟩).elim
        · rw [if_neg ‹_›]; exact h.ptr g a ha hd
  | audit ys =>
    simp only [sim, server]
    have (l : List (Item F C)) : (ys.filterMap fun y => l.find? fun a => a.y = y ∧ a.entry.kind ≠ .update).map (·.anchorRow) =
        (ys.filterMap fun y => (l.map (·.blank)).find? fun a => a.y = y ∧ a.entry.kind ≠ .update).map (·.anchorRow) := by
      simp only [List.map_filterMap, List.find?_map, Option.map_map]; rfl
    rw [this l, this t.items, e₁]
    exact ite_rel Iff.rfl (.pure ⟨rfl, e, h.ptr⟩) (.maps _ fun _ => ⟨rfl, e, h.ptr⟩)
  | lookup x =>
    simp only [sim, server]; split
    · exact .pure ⟨rfl, e, h.ptr⟩
    rename_i n
    rw [fd x fun e => n (.inr e)]
    exact .binds _ fun u => .binds _ fun y => .binds _ fun π => .pure ⟨rfl, e, h.ptr⟩
  | rotate ep =>
    rw [sim]; split
    · exact absurd ‹_› hq
    rw [server_rotate, server_rotate]; dsimp only
    split; swap; exact .pure ⟨rfl, e, h.ptr⟩
    rename_i g
    have n : ¬ first ≤ t.gen.val + 1 := fun e => hq ⟨g, e⟩
    have early (t' : Desk X Key S F C N) (e : t'.gen.val ≤ t.gen.val + 1) : t'.blank first hidden = t' ∧
        (first ≤ t'.gen ∧ ¬ t'.dead → ∀ s ∈ t'.slots, hidden s.x → s.x ∈ D ∧ s.last.1 = π s.x) := ⟨if_neg (by omega), fun e => by omega⟩
    have := e.symm.trans (early t (by omega)).1
    obtain rfl : l = t.items := congrArg Desk.items this
    obtain rfl : l' = t.slots := congrArg Desk.slots this
    refine .same (Hop.leaves_bind (Hop.leaves_true _) fun _ _ => Hop.leaves_bind (Hop.leaves_true _) fun p _ =>
      Hop.leaves_bind (Hop.leaves_true _) fun ys _ => ?_)
    split
    · exact ⟨rfl, early _ (Nat.le_succ _)⟩
    · exact Hop.leaves_bind (Hop.leaves_true _) fun r _ => leaves_mono (leaves_carry c dig le cutA cut first _ t _ p r) fun a e =>
        ⟨rfl, early _ (by rw [show a.2 = _ from e]; exact le_rfl)⟩
  | steal j => simp only [sim, server]; exact ite_rel Iff.rfl (.maps _ fun _ => ⟨rfl, e, h.ptr⟩) (.pure ⟨rfl, e, h.ptr⟩)

variable {k} {H : Host (Mid.Ans X Key S F Sh C P Sd V N) ω} {seen : ω → List (Pk S F × F)} (nice : Nice hidden k H seen)
/-- A test of the real desks is at most the test of the simulator's desk. -/
def AtMost (Sh : Type) [AddCommGroup Sh] (first : ℕ) (hidden : X → Prop) (b : Bool) (ψ ψ' : (α × Desk X Key S F C N) × ω → ℝ≥0∞) : Prop :=
  ∀ D a (s : (X → F) → Desk X Key S F C N) σ u, (∀ π, Rel Sh first hidden b D π (s π) σ) → mean (scatter F D) (fun π => ψ ((a, s π), u)) ≤ ψ' ((a, σ), u)
theorem Rel.late {t σ : Desk X Key S F C N} (h : Rel Sh first hidden b D π t σ) (g : first ≤ σ.gen) :
    σ = { t with items := t.items.map (·.blank), slots := t.slots.map (·.blank hidden) } := by
  obtain ⟨l, l', e, -⟩ := blank_eq first hidden t
  have : first ≤ t.gen := by rwa [← h.eq, e] at g
  exact h.eq.symm.trans (if_pos this)
theorem Rel.ys {t σ : Desk X Key S F C N} (h : Rel Sh first hidden b D π t σ) : t.items.map (·.y) = σ.items.map (·.y) ∧ t.gen = σ.gen ∧ t.pub = σ.pub ∧
    t.names = σ.names ∧ t.dead = σ.dead := by
  obtain ⟨l, l', e, e₁, -⟩ := blank_eq first hidden t
  rw [← h.eq, e]; exact ⟨(map_y e₁ fun _ => rfl).symm, rfl, rfl, rfl, rfl⟩
theorem Rel.dead' {t σ : Desk X Key S F C N} {π'} (h : Rel Sh first hidden b D π t σ) :
    Rel Sh first hidden b D π' { t with gen := σ.gen, pub := σ.pub, dead := true } { σ with dead := true } := by
  have := h.dead (π' := π'); rwa [h.ys.2.1, h.ys.2.2.1] at this
include nice
/-- The end of a request on a hidden name `x`, at a uniform label. -/
theorem hidden_place {ψ ψ' : ((Option (F × Entry F C)) × Desk X Key S F C N) × ω → ℝ≥0∞} (h1 : ∀ r, ψ r ≤ 1) (hψ : AtMost Sh first hidden b ψ ψ')
    {σ : Desk X Key S F C N} (g : first ≤ σ.gen) {x} (hx : hidden x) (u kind com e) (s : F → (X → F) → Desk X Key S F C N) (z : F → (X → F) → Link F)
    (f : F → (X → F) → Item F C × Opening Key C → Desk X Key S F C N) (f' : F → _ → Option (F × Entry F C) × Desk X Key S F C N)
    (dead : ∀ y, mean (scatter F D) (fun π => ψ ((none, s y π), u)) ≤ ψ' ((none, { σ with dead := true }), u))
    (hf : ∀ y r v π, Rel Sh first hidden b (x :: D) π (f y (update π x v) (item dig σ.pub y (z y (update π x v)) kind com e r (π x))) (f' y r).2)
    (hf' : ∀ y r, (f' y r).1 = some (y, ⟨r.2.2 0, r.2.2 1, r.2.2 2, kind, com, e⟩)) :
    mean (unif F) (fun y => mean (scatter F D) fun π => mean (lawWith H (if y ∈ σ.items.map (·.y) then pure (none, s y π) else
      (fun r => (some (y, r.1.entry), f y π r)) <$> place dig first hidden σ.gen σ.pub x y (z y π) kind com e) u) ψ) ≤
    mean (unif F) (fun y => mean (lawWith H (if y ∈ σ.items.map (·.y) then pure (none, { σ with dead := true }) else
      f' y <$> rnd k (pk σ.pub) y) u) ψ') + (seen u).length / Fintype.card F := by
  refine (mean_le_add_bad _ (fun y => mean_le_one _ fun _ => mean_le_one _ h1) fun y _ n => ?_).trans (add_le_add_right (hit_le (pk σ.pub) _) _)
  split
  · simpa only [mean_lawWith_pure] using dead y
  simp only [mean_lawWith_map, mean_place dig first nice g hx _ n]
  rw [mean_comm]
  refine mean_mono _ fun r _ => (spread_cons D x _).trans (iSup_le fun v => ?_)
  rw [show f' y r.1 = ((f' y r.1).1, (f' y r.1).2) from rfl, hf']
  exact le_trans (by exact le_rfl) (hψ _ _ _ _ _ (hf y r.1 v))
theorem put_step {ψ ψ' : ((Option (F × Entry F C)) × Desk X Key S F C N) × ω → ℝ≥0∞} (h1 : ∀ r, ψ r ≤ 1) (hψ : AtMost Sh first hidden b ψ ψ')
    (calm' : ∀ x a u, mean (H (.inl (.pass (.inl (.inr (.name x))))) u) (fun r => ψ' (a, r.2)) = ψ' (a, u))
    {s : (X → F) → Desk X Key S F C N} {σ} (h : ∀ π, Rel Sh first hidden b D π (s π) σ) {new x₀ x₁} (com e u)
    (hq : ¬ Refused first hidden σ new x₀ x₁ ∧ first ≤ σ.gen ∧ hidden x₀ ∧ hidden x₁) :
    mean (scatter F D) (fun π => mean (lawWith H (server c dig le cutA cut first hidden b (.put new x₀ x₁ com e) (s π)) u) ψ) ≤
    mean (lawWith H (sim c dig le cutA cut first hidden k (.put new x₀ x₁ com e) σ) u) ψ' + (seen u).length / Fintype.card F := by
  have rf π : ¬ Refused first hidden (s π) new x₀ x₁ := by
    have := hq.1; unfold Refused at this ⊢; rwa [(h π).ys.2.1, (h π).ys.2.2.2.1, (h π).ys.2.2.2.2]
  simp only [server_put, rf, if_false, sim, if_pos hq]
  set x := if b then x₁ else x₀ with hx
  have hid : hidden x := by rw [hx]; split; exacts [hq.2.2.2, hq.2.2.1]
  have known π : x ∈ (s π).slots.map (·.x) ↔ new = false := by
    have := rf π; simp only [Refused, not_or] at this
    rw [(h π).sound.names, List.mem_reverse, hx]; cases b <;> cases new <;> simp_all
  have g π : first ≤ (s π).gen := (h π).ys.2.1 ▸ hq.2.1
  have g' π : first ≤ (s π).gen ∧ ¬ (s π).dead := ⟨g π, fun e => rf π (.inl e)⟩
  cases new
  · choose sl e₁ using fun π => show ∃ a, (s π).slots.find? (·.x = x) = some a from
      Option.ne_none_iff_exists'.1 fun e => missing e ((known π).2 rfl)
    have p π := (h π).ptr (g' π) _ (found (e₁ π)).1 ((found (e₁ π)).2 ▸ hid)
    simp only [(found (e₁ _)).2] at p
    simp only [e₁, Option.elim, renew, mean_lawWith_sample_seq, (h _).ys.1, (h _).ys.2.1, (h _).ys.2.2.1]
    rw [spread_again (p 0).1, mean_comm]
    simp only [(p _).2, update_self]
    refine hidden_place dig nice h1 hψ hq.2.1 hid u .update com e _
      (fun y π => (sl (update π x y)).last) (fun y π => updated (s (update π x y)) x (sl (update π x y))) (fake hidden σ false x₀ x₁ com e) (fun y => ?_) ?_ fun _ _ => rfl
    · exact hψ _ _ _ _ _ fun π => (h _).dead'
    · intro y r v π
      simp only [update_idem]
      set π' := update π x y
      have e := (found (e₁ π')).2
      refine ⟨?_, e ▸ (h π').sound.updated (found (e₁ π')).1 rfl rfl, fun _ a ha hd => ?_⟩
      · rw [(h π').late hq.2.1]
        simp only [Desk.blank, updated, g, if_true, fake, List.map_append, List.map_map, Bool.false_eq_true, if_false, Desk.mk.injEq,
          true_and, and_true]
        refine ⟨rfl, List.map_congr_left fun a _ => ?_⟩
        dsimp only [comp]; split
        · exact blank_same _ (show hidden (sl π').x from e ▸ hid) (‹a.x = x› ▸ hid)
        · rfl
      · replace ha := List.mem_map.1 ha; obtain ⟨a, ha, rfl⟩ := ha
        split at hd <;> rename_i n
        · rw [if_pos n]; exact ⟨by simp [Slot.next, e], by simp [Slot.next, e, item]⟩
        · rw [if_neg n]
          have := (h π').ptr (g' _) a ha hd
          exact ⟨List.mem_cons_of_mem _ this.1, this.2.trans (update_of_ne n ..)⟩
  · have e₁ π : (s π).slots.find? (·.x = x) = none := by
      rcases e : (s π).slots.find? (·.x = x) with _ | a
      · exact e
      · exact absurd ((known π).1 (List.mem_map.2 ⟨a, found e⟩)) (by simp)
    simp only [e₁, Option.elim, join, (h _).ys.1, (h _).ys.2.1, (h _).ys.2.2.1]
    have lab π u : H (.inl (.label (s π).gen (first ≤ (s π).gen) (.name x))) u = (unif F).map (·, u) := by
      rw [decide_eq_true (g π)]; exact nice.lab _ (.name x) _ hid
    rw [← calm (nice.calm x) _ (calm' x), ← mean_add_const]
    simp only [hashOf, back', mean_lawWith_seq, mean_lawWith_map, lawWith_call, lab, mean_map, mean_lawWith_sample]
    rw [mean_comm]
    refine mean_mono _ fun r hr => ?_
    rw [mean_comm, ← show seen r.2 = seen u from nice.grow (.inl (.pass (.inl (.inr (.name x))))) u r hr]
    refine hidden_place dig nice h1 hψ hq.2.1 hid r.2 .registered com e _
      (fun y π => (y, r.1.elim id id, 0)) (fun y π => joined (s π) x₀ x₁ x y) (fake hidden σ true x₀ x₁ com e)
      (fun y => hψ _ _ _ _ _ fun π => (h π).dead') ?_ fun _ _ => rfl
    intro y r v π
    set π' := update π x v
    refine ⟨?_, (h π').sound.joined (missing (e₁ _)) rfl, fun _ a ha hd => ?_⟩
    · rw [(h π').late hq.2.1]
      simp only [Desk.blank, joined, g, if_true, fake, List.map_append, List.map_cons, List.map_nil, Desk.mk.injEq, true_and, and_true]
      exact ⟨rfl, by rw [blank_same _ (s' := ⟨x₀, 0, 0, [], [], [], 0⟩) hid hq.2.2.1]⟩
    · rcases List.mem_append.1 ha with ha | ha
      · have := (h π').ptr (g' _) a ha hd
        exact ⟨List.mem_cons_of_mem _ this.1, this.2.trans (update_of_ne (fun e => missing (e₁ π') (List.mem_map.2 ⟨a, ha, e⟩)) ..)⟩
      · rw [List.mem_singleton.1 ha]; exact ⟨List.mem_cons_self, rfl⟩
theorem turn_like (set : Setting F Sh) {ψ ψ' : (Option (Turn S F Sh C P) × Desk X Key S F C N) × ω → ℝ≥0∞} (h1 : ∀ r, ψ r ≤ 1)
    (hψ : AtMost Sh first hidden b ψ ψ') {t : Desk X Key S F C N} (h : Neat Sh b t) {l l'} (e₁ : l.map (·.blank) = t.items.map (·.blank))
    (e₂ : List.Forall₂ (Like hidden) t.slots l')
    (e₃ : t.blank first hidden = Desk.blank first hidden { t with items := l, slots := l' }) {j : Fin N} (hj : first ≤ j) (e u) :
    mean (lawWith H (turn c dig le cutA cut first hidden t j e) u) ψ ≤ mean (lawWith H ((fun r => (r.1, r.2.blank first hidden)) <$>
      (turn c.flat dig le cutA cut first hidden { t with items := l, slots := l' } j e).via (inline k)) u) ψ' +
      t.slots.length * ((seen u).length / Fintype.card F) := by
  have w : ∀ q, inline (X := X) (S := S) (F := F) (Sh := Sh) (C := C) (V := V) (P := P) (Sd := Sd) (N := N) k (.inl q) = call (Sum.inl q) :=
    fun _ => rfl
  simp only [turn, via_bind, via_back w, via_labels first w, via_ite, via_carry c.flat dig le cutA cut first w, mean_lawWith_map,
    mean_lawWith_seq]
  rw [← mean_add_const]
  refine mean_mono _ fun π₀ h₀ => ?_
  rw [← show seen π₀.2 = seen u from nice.grow (.inl (.prove ..)) u π₀ (by rwa [back', lawWith_call] at h₀), ← mean_add_const]
  refine mean_mono _ fun p hp => ?_
  rw [← show seen p.2 = seen π₀.2 from nice.grow (.inl (.pub j _)) _ p (by rwa [back', lawWith_call] at hp)]
  have c₁ := labels_like first nice hj (pk p.1) e₂ p.2
  refine (le_of_eq (mean_congr _ fun y hy => if_pos (lawWith_leaves (leaves_labels first j t.slots) _ y hy)).symm).trans
    ((c₁ (fun y => if y.1.length = t.slots.length then _ else 0) _ (fun y => ?_) ?_).trans (by rw [one_mul]))
  · split; exacts [mean_le_one _ h1, zero_le]
  rintro ⟨ys, u⟩ _ ⟨rfl, es, far⟩
  split; swap; exact zero_le
  rename_i len
  have cl : Clash { t with items := l, slots := l' } ys ↔ Clash t ys := by
    simp only [Clash, map_rel e₂ (f := (·.last.1)) (g := (·.last.1)) fun _ _ d => d.2.1, map_y e₁ (f := (·.y)) fun _ => rfl]
  simp only [cl]; split <;> rename_i ok
  · simp only [via_pure, mean_lawWith_pure]
    simpa using hψ [] none (fun _ => { t with dead := true }) _ u fun π =>
      ⟨by rw [blank_dead, e₃, ← blank_dead], ⟨h.1, h.2, h.3⟩, fun e => (e.2 rfl).elim⟩
  simp only [mean_lawWith_seq]
  have fst : (t.slots.zip ys).map (·.1) = t.slots := List.map_fst_zip len.ge
  refine anchors_like dig first nice hj p.1 e (t.slots.map (·.x)) (zip_rel e₂ ys) ?_ ?_ u _ _ (fun s hs hd => ?_) fun r r' u hr => ?_
  · rw [show (fun s : Slot X Key S F C × F => s.1.x) = (·.x) ∘ (·.1) from rfl, ← List.map_map, fst]; exact h.nodup
  · rw [List.map_snd_zip len.le]; exact not_not.1 fun n => ok (.inl n)
  · exact ⟨List.mem_map_of_mem (List.of_mem_zip hs).1, es ▸ List.forall₂_zip far hs hd⟩
  have z π : (r π).map (·.2.1.takes) = t.slots.map (·.last) := by
    rw [← fst, ← (hr π).2, List.map_map]
    exact List.map_congr_left fun a ha => by obtain ⟨_, _, o⟩ := forall₂_right (hr π).1.flip a ha; exact o.2.2.2.2.1
  have bare π : (r π).map (·.2.1.bare) = r'.map (·.2.1.bare) := map_rel (hr π).1 fun a a' o => by
    simp only [Item.bare, o.2.1, o.2.2.1, o.2.2.2.1, o.2.2.2.2.1, o.2.2.2.2.2.1, o.1.2.1]
  simp only [fun π => carry_law c dig le cutA cut first nice set hj h (l' := l') π₀.1 p.1 e₁.symm (bare π) (z π)]
  rw [mean_comm]
  refine mean_mono _ fun x hx => ?_
  rw [show x.1.2 = _ from lawWith_leaves (leaves_carry c.flat dig le cutA cut first _ _ j p.1 r') _ x hx]
  refine hψ _ _ _ _ _ fun π => ⟨?_, h.turned le ((hr π).2.trans fst) fun a ha => ?_, fun _ s hs hd => ?_⟩
  · simp only [Desk.blank, turned, hj, if_true, Desk.mk.injEq, true_and, and_true, List.map_map]
    constructor
    · refine (sorted_map le Item.blank (fun _ => rfl) _).trans (Eq.trans (congrArg _ ?_) (sorted_map le Item.blank (fun _ => rfl) _).symm)
      have := congrArg (List.map Item.blank) (bare π)
      simp only [List.map_map] at this ⊢; exact this
    · refine map_rel (hr π).1 fun a a' o => ?_
      by_cases hd : hidden a.1.x
      · exact blank_same _ hd (o.1.1.1 hd)
      · rw [o.2.2.2.2.2.2.2.2 hd]
  · obtain ⟨_, _, o⟩ := forall₂_right (hr π).1.flip a ha; exact o.2.2.2.2.2.2.1
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hs
    obtain ⟨_, _, o⟩ := forall₂_right (hr π).1.flip a ha
    refine ⟨?_, o.2.2.2.2.2.2.2.1 hd⟩
    rw [← fst, ← (hr π).2, List.map_map]; exact List.mem_map_of_mem ha
omit nice in
theorem fill_like {late : Prop} {a l : List (Slot X Key S F C)}
    (h : List.Forall₂ (fun s s' => (hidden s.x ↔ hidden s'.x) ∧ (¬ (late ∧ hidden s.x) → s = s')) a l) :
    List.Forall₂ (fun s s' => Like hidden s s' ∧ (¬ late → s = s')) a
      (List.zipWith (fun s y => { s with last := (y, s.last.2) }) l (a.map (·.last.1))) := by
  induction h with
  | nil => exact .nil
  | cons d _ ih => exact .cons ⟨⟨d.1, rfl, fun n => by cases d.2 fun e => n e.2; rfl⟩, fun n => by cases d.2 fun e => n e.1; rfl⟩ ih
omit nice in
theorem map_three {A B E G : Type} {D : A → B → Prop} {x : A → E} {f g : A → G} {a a' l} (h : List.Forall₂ D a l) (h' : List.Forall₂ D a' l)
    (e : a.map x = a'.map x) (i : ∀ s ∈ a, ∀ s' z, D s z → D s' z → x s = x s' → f s = g s') : a.map f = a'.map g := by
  induction h generalizing a' with
  | nil => cases h'; rfl
  | cons d _ ih =>
    cases h' with | cons d' h' =>
    simp only [List.map_cons, List.cons.injEq] at e ⊢
    exact ⟨i _ List.mem_cons_self _ _ d d' e.1, ih h' e.2 fun s hs => i s (List.mem_cons_of_mem _ hs)⟩
theorem rotate_step (set : Setting F Sh) {ψ ψ' : (Option (Turn S F Sh C P) × Desk X Key S F C N) × ω → ℝ≥0∞} (h1 : ∀ r, ψ r ≤ 1)
    (hψ : AtMost Sh first hidden b ψ ψ') {s : (X → F) → Desk X Key S F C N} {σ} (h : ∀ π, Rel Sh first hidden b D π (s π) σ) (e u)
    (hq : (¬ σ.dead ∧ σ.gen.val + 1 < N) ∧ first ≤ σ.gen.val + 1) :
    mean (scatter F D) (fun π => mean (lawWith H (server c dig le cutA cut first hidden b (.rotate e) (s π)) u) ψ) ≤
    mean (lawWith H (sim c dig le cutA cut first hidden k (.rotate e) σ) u) ψ' + σ.slots.length * ((seen u).length / Fintype.card F) := by
  have two π : List.Forall₂ (fun s s' : Slot X Key S F C => (hidden s.x ↔ hidden s'.x) ∧ (¬ (first ≤ σ.gen ∧ hidden s.x) → s = s')) (s π).slots σ.slots := by
    obtain ⟨l, l', e, -, e₂⟩ := blank_eq first hidden (s π)
    rw [← (h π).eq, e]; exact e₂
  have ptr π := (h π).ptr
  simp only [(h _).ys.2.1, (h _).ys.2.2.2.2] at ptr
  rw [sim, dif_pos hq, mean_lawWith_seq, ← spread_show H u (D := D) (·.x) (fun s : Slot X Key S F C => first ≤ σ.gen ∧ hidden s.x) (·.last.1)
    (fun s : Slot X Key S F C => first ≤ σ.gen ∧ hidden s.x) (·.last.1)
    (List.forall₂_of_mem (two 0) fun a ha a' d => ⟨and_congr_right fun _ => d.1, fun g => (ptr 0 ⟨g.1, hq.1.1⟩ a ha g.2).1,
      fun n => by rw [d.2 n]⟩) (h 0).sound.nodup, ← mean_add_const]
  refine mean_mono _ fun π _ => ?_
  rw [← map_three (f := (·.last.1)) (two π) (two 0) (by rw [(h π).sound.names, (h 0).sound.names, (h π).ys.2.2.2.1, (h 0).ys.2.2.2.1])
    fun a ha a' z d d' e => ?_]
  swap
  · split <;> rename_i g
    · rw [← e] at g ⊢; exact (ptr π ⟨g.1, hq.1.1⟩ a ha g.2).2
    · rw [d'.2 g, d.2 (e ▸ g)]
  have like := fill_like (two π)
  rw [← (two π).length_eq]
  have hr := h π
  generalize s π = t at *
  obtain ⟨l, l', e', e₁, -⟩ := blank_eq first hidden t
  obtain rfl := e'.symm.trans hr.eq
  rw [server_rotate, dif_pos hq.1]
  refine turn_like c dig le cutA cut nice set h1 hψ hr.sound e₁ (like.imp fun _ _ d => d.1) ?_ hq.2 e u
  unfold Desk.blank at e' ⊢; split <;> rename_i g
  · rw [e₁, map_rel like (f := (·.blank hidden)) (g := (·.blank hidden)) fun a a' d => ?_]
    by_cases hd : hidden a.x
    · exact blank_same _ hd (d.1.1.1 hd)
    · rw [d.1.2.2 hd]
  · rw [if_neg g] at e'
    have := like.imp fun _ _ d => d.2 g
    rw [List.forall₂_eq_eq_eq] at this
    rw [← this, ← show t.items = l from congrArg Desk.items e']
end Vrf.Transparency.Anchored
