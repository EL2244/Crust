import Vrf.Transparency.Proof.Hidden.Steps
import Vrf.Transparency.Proof.Hidden.Tools
import Vrf.Transparency.Proof.Order
/-! # What the server keeps true, and the keys that it never reads -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Vrf.Transparency.Anchored
open Classical Common Vrf.Nizk Vrf.Core Vrf.Early Alternating Function
open scoped ENNReal
variable {X Key S F Sh C Sd Z P K α β ρ : Type} [Field F] [Fintype F] [AddCommGroup Sh] {V : Z → Type} {N : ℕ}
variable (c : Cipher Key F Sh) (dig : Placed S F C → F) (le : F → F → Bool)
  (cutA : List (AnchorRow F) → List (List (AnchorRow F))) (cut : List (CarryRow F Sh) → List (List (CarryRow F Sh)))
  (first : ℕ) (hidden : X → Prop) (b : Bool) [Inhabited C]

/-- The desk after a rotation. -/
def turned (t : Desk X Key S F C N) (j : Fin N) (p : Pub S F) (r : List (Slot X Key S F C × Item F C × Opening Key C)) : Desk X Key S F C N := { t with
  gen := j, pub := p, items := (r.map (·.2.1)).mergeSort fun a a' => le a.y a'.y
  slots := r.map fun s => ⟨s.1.x, s.2.1.y, s.1.last.2.2, [s.2.2], s.1.all, s.1.all, s.2.1.gives⟩ }
def joined (t : Desk X Key S F C N) (x₀ x₁ x : X) (y : F) (r : Item F C × Opening Key C) : Desk X Key S F C N := { t with
  items := t.items ++ [r.1], names := fun b => (if b then x₁ else x₀) :: t.names b
  slots := t.slots ++ [⟨x, y, 0, [r.2], [], [(pk t.pub, y, 0, r.2)], r.1.gives⟩] }
def Slot.next (s : Slot X Key S F C) (p : Pub S F) (r : Item F C × Opening Key C) : Slot X Key S F C :=
  { s with chain := s.chain ++ [r.2], all := (pk p, s.last.1, s.last.2.2, r.2) :: s.all, last := r.1.gives }
def updated (t : Desk X Key S F C N) (x : X) (s : Slot X Key S F C) (r : Item F C × Opening Key C) : Desk X Key S F C N := { t with
  items := t.items ++ [r.1], slots := t.slots.map fun s' => if s'.x = x then s.next t.pub r else s' }
def Refused (t : Desk X Key S F C N) (new : Bool) (x₀ x₁ : X) : Prop :=
  t.dead ∨ ¬ (x₀ = x₁ ∨ first ≤ t.gen ∧ hidden x₀ ∧ hidden x₁) ∨ (x₀ ∈ t.names false ↔ new) ∨ (x₁ ∈ t.names true ↔ new)
def join (t : Desk X Key S F C N) (x₀ x₁ x : X) (com : C) (e : ℕ) : Server X Key S F Sh C P Sd V N (Option (F × Entry F C) × Desk X Key S F C N) := do
  let u ← hashOf (.name x); let y : F ← back' (.label t.gen (first ≤ t.gen) (.name x))
  if y ∈ t.items.map (·.y) then pure (none, { t with dead := true }) else
  (fun r => (some (y, r.1.entry), joined t x₀ x₁ x y r)) <$> place dig first hidden t.gen t.pub x y (y, u, 0) .registered com e
def renew (t : Desk X Key S F C N) (x : X) (s : Slot X Key S F C) (com : C) (e : ℕ) : Server X Key S F Sh C P Sd V N (Option (F × Entry F C) × Desk X Key S F C N) :=
  if s.last.1 ∈ t.items.map (·.y) then pure (none, { t with dead := true }) else
  (fun r => (some (s.last.1, r.1.entry), updated t x s r)) <$> place dig first hidden t.gen t.pub x s.last.1 s.last .update com e
theorem server_put (t : Desk X Key S F C N) (new x₀ x₁ com e) :
    server (V := V) (P := P) (Sd := Sd) c dig le cutA cut first hidden b (.put new x₀ x₁ com e) t =
    if Refused first hidden t new x₀ x₁ then pure (none, t) else
      (t.slots.find? (·.x = if b then x₁ else x₀)).elim (join dig first hidden t x₀ x₁ (if b then x₁ else x₀) com e)
        fun s => renew dig first hidden t (if b then x₁ else x₀) s com e := by
  rw [server]; unfold Refused
  split_ifs <;> first | rfl | (dsimp only; split <;> rename_i h <;> rw [h] <;> rfl)
def Clash (t : Desk X Key S F C N) (ys : List F) : Prop :=
  ¬ ys.Nodup ∨ ¬ (t.slots.map (·.last.1)).Nodup ∨ ∃ y ∈ t.slots.map (·.last.1), y ∈ t.items.map (·.y)
def labels (j : Fin N) (l : List (Slot X Key S F C)) : Server X Key S F Sh C P Sd V N (List F) := l.mapM fun s => back' (.label j (first ≤ j) (.name s.x))
def anchors (j : Fin N) (p : Pub S F) (e : ℕ) (l : List (Slot X Key S F C × F)) :
    Server X Key S F Sh C P Sd V N (List (Slot X Key S F C × Item F C × Opening Key C)) :=
  l.mapM fun s => (s.1, ·) <$> place dig first hidden j p s.1.x s.2 s.1.last .carried default e
def turn (t : Desk X Key S F C N) (j : Fin N) (e : ℕ) : Server X Key S F Sh C P Sd V N (Option (Turn S F Sh C P) × Desk X Key S F C N) := do
  let π₀ ← back' (.prove (.direct t.pub []) t.gen t.gen (first ≤ t.gen))
  let p : Pub S F ← back' (.pub j (first ≤ j))
  let ys ← labels first j t.slots
  if Clash t ys then pure (none, { t with dead := true }) else
    anchors dig first hidden j p e (t.slots.zip ys) >>= carry c dig le cutA cut first π₀ t j p
theorem server_rotate (t : Desk X Key S F C N) (e) :
    server (V := V) (P := P) (Sd := Sd) c dig le cutA cut first hidden b (.rotate e) t =
    if h : ¬ t.dead ∧ t.gen.val + 1 < N then turn c dig le cutA cut first hidden t ⟨_, h.2⟩ e else pure (none, t) := by
  rw [server]; split
  · unfold turn Clash labels anchors; congr! 6; dsimp only; congr
  · rfl

theorem leaves_mapM {Q : Type} {R : Q → Type} {f : α → Prog Q R β} {D : α → β → Prop} (h : ∀ a, Leaves (D a) (f a)) (l : List α) :
    Leaves (List.Forall₂ D l) (l.mapM f) := by
  induction l with
  | nil => exact .nil
  | cons a l ih => rw [List.mapM_cons]; exact Hop.leaves_bind (h a) fun _ e => Hop.leaves_bind ih fun _ e' => .cons e e'
theorem leaves_carry (π₀) (t : Desk X Key S F C N) (j p r) : Leaves (·.2 = turned le t j p r)
    (carry (V := V) (P := P) (Sd := Sd) c dig le cutA cut first π₀ t j p r) := by
  unfold carry
  repeat refine Hop.leaves_bind (Hop.leaves_true _) fun _ _ => ?_
  rfl
theorem leaves_labels (j : Fin N) (l : List (Slot X Key S F C)) :
    Leaves (·.length = l.length) (labels (V := V) (Sh := Sh) (P := P) (Sd := Sd) first j l) :=
  leaves_mono (leaves_mapM (D := fun _ _ => True) (fun _ => Hop.leaves_true _) l) fun _ h => h.length_eq.symm
theorem leaves_anchors (j : Fin N) (p e) (l : List (Slot X Key S F C × F)) :
    Leaves (List.Forall₂ (fun s r => r.1 = s.1 ∧ r.2.1.y = s.2 ∧ r.2.1.takes = s.1.last ∧ r.2.1.entry.kind = .carried) l)
      (anchors (V := V) (Sh := Sh) (P := P) (Sd := Sd) dig first hidden j p e l) :=
  leaves_mapM (fun _ _ => ⟨rfl, rfl, rfl, rfl⟩) l

/-- Names are distinct and are those of the bit, and the links given are the links taken or held. -/
structure Neat (Sh : Type) [AddCommGroup Sh] (b : Bool) (t : Desk X Key S F C N) : Prop where
  nodup : (t.slots.map (·.x)).Nodup
  names : t.slots.map (·.x) = (t.names b).reverse
  links : ∀ g : Link F → Sh, (t.items.map fun a => g a.gives).sum =
    (t.items.map fun a => if a.entry.kind = .update then g a.takes else 0).sum + (t.slots.map fun s => g s.last).sum
variable {b}
theorem Neat.joined {t : Desk X Key S F C N} (h : Neat Sh b t) {x₀ x₁ y r} (n : (if b then x₁ else x₀) ∉ t.slots.map (·.x))
    (k : r.1.entry.kind = .registered) : Neat Sh b (joined t x₀ x₁ (if b then x₁ else x₀) y r) := by
  refine ⟨?_, ?_, fun g => ?_⟩
  · simpa [Anchored.joined, List.nodup_append, h.nodup] using fun s hs e => n (List.mem_map.2 ⟨s, hs, e⟩)
  · simp [Anchored.joined, h.names]
  · simp [Anchored.joined, h.links g, k, add_assoc]
theorem sum_swap {l : List (Slot X Key S F C)} (d : (l.map (·.x)).Nodup) {s s' : Slot X Key S F C} (hs : s ∈ l) (g : Slot X Key S F C → Sh) :
    ((l.map fun a => if a.x = s.x then s' else a).map g).sum + g s = (l.map g).sum + g s' := by
  induction l with
  | nil => cases hs
  | cons a l ih =>
    rw [List.map_cons, List.nodup_cons] at d
    rcases List.mem_cons.1 hs with rfl | hs
    · have : (l.map fun a => if a.x = s.x then s' else a) = l.map id :=
        List.map_congr_left fun a ha => if_neg fun e => d.1 (List.mem_map.2 ⟨a, ha, e⟩)
      rw [List.map_cons, if_pos rfl, this]; simp; abel
    · have : a.x ≠ s.x := fun e => d.1 (e ▸ List.mem_map_of_mem hs)
      simp only [List.map_cons, this, if_false, List.sum_cons, add_assoc, ih d.2 hs]
theorem updated_names (t : Desk X Key S F C N) (s r) : (updated t s.x s r).slots.map (·.x) = t.slots.map (·.x) := by
  simp only [updated, List.map_map]
  exact List.map_congr_left fun a _ => by dsimp only [comp]; split <;> simp [Slot.next, *]
theorem Neat.updated {t : Desk X Key S F C N} (h : Neat Sh b t) {s r} (hs : s ∈ t.slots) (k : r.1.entry.kind = .update) (z : r.1.takes = s.last) :
    Neat Sh b (updated t s.x s r) := by
  refine ⟨updated_names t s r ▸ h.nodup, (updated_names t s r).trans h.names, fun g => ?_⟩
  have := sum_swap h.nodup (s' := s.next t.pub r) hs fun s => g s.last
  simp only [Anchored.updated, List.map_append, List.sum_append, h.links g, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, k, z,
    if_true, add_zero]
  rw [add_assoc, add_assoc, add_comm (g s.last), this]; rfl
theorem Neat.turned {t : Desk X Key S F C N} (h : Neat Sh b t) {j p r} (e : r.map (·.1) = t.slots) (k : ∀ a ∈ r, a.2.1.entry.kind = .carried) :
    Neat Sh b (turned le t j p r) := by
  have n : (Anchored.turned le t j p r).slots.map (·.x) = t.slots.map (·.x) := by simp [Anchored.turned, ← e]
  refine ⟨n ▸ h.nodup, n.trans h.names, fun g => ?_⟩
  have s (f : Item F C → Sh) := ((List.mergeSort_perm (r.map (·.2.1)) fun a a' => le a.y a'.y).map f).sum_eq
  simp only [Anchored.turned, s, List.map_map]
  refine Eq.trans ?_ (congrArg (· + _) (List.sum_eq_zero ?_).symm)
  · rw [zero_add]; rfl
  · simp only [List.mem_map]; rintro _ ⟨a, ha, rfl⟩; simp [k a ha]
theorem found {l : List (Slot X Key S F C)} {x s} (e : l.find? (·.x = x) = some s) : s ∈ l ∧ s.x = x :=
  ⟨List.mem_of_find?_eq_some e, by simpa using List.find?_some e⟩
theorem missing {l : List (Slot X Key S F C)} {x} (e : l.find? (·.x = x) = none) : x ∉ l.map (·.x) := by simpa using e
theorem zip_fst {l : List (Slot X Key S F C)} {ys : List F} (e : ys.length = l.length) {r : List (Slot X Key S F C × β)}
    {D : _ → _ → Prop} (h : List.Forall₂ (fun s r => r.1 = s.1 ∧ D s r) (l.zip ys) r) : r.map (·.1) = l := by
  rw [← List.map_fst_zip e.ge]
  generalize l.zip ys = z at h
  induction h with
  | nil => rfl
  | cons a _ ih => simp [a.1, ih]
theorem server_sound (q) (t : Desk X Key S F C N) (h : Neat Sh b t) : Leaves (fun r => Neat Sh b r.2)
    (server (V := V) (P := P) (Sd := Sd) c dig le cutA cut first hidden b q t) := by
  have dead : Neat Sh b { t with dead := true } := ⟨h.1, h.2, h.3⟩
  cases q with
  | pass q => exact Hop.leaves_map _ fun _ => h
  | put new x₀ x₁ com e =>
    rw [server_put]; split
    · exact h
    rcases e' : t.slots.find? _ with _ | s
    · refine Hop.leaves_bind (Hop.leaves_true _) fun _ _ => Hop.leaves_bind (Hop.leaves_true _) fun _ _ => ?_
      split
      · exact dead
      · exact fun _ => h.joined (missing e') rfl
    · simp only [Option.elim, renew]; split
      · exact dead
      · obtain ⟨hs, e⟩ := found e'; rw [← e]; exact fun _ => h.updated hs rfl rfl
  | audit ys => rw [server]; split; exacts [h, Hop.leaves_map _ fun _ => h]
  | lookup x =>
    rw [server]; split; exact h
    repeat refine Hop.leaves_bind (Hop.leaves_true _) fun _ _ => ?_
    exact h
  | rotate e =>
    rw [server_rotate]; split; swap; exact h
    refine Hop.leaves_bind (Hop.leaves_true _) fun _ _ => Hop.leaves_bind (Hop.leaves_true _) fun p _ => Hop.leaves_bind (leaves_labels first _ t.slots) fun ys hy => ?_
    split; exact dead
    refine Hop.leaves_bind (leaves_anchors dig first hidden _ p e _) fun r hr =>
      leaves_mono (leaves_carry c dig le cutA cut first _ t _ p r) fun a e => ?_
    refine (show a.2 = _ from e) ▸ h.turned le (zip_fst hy hr) fun a ha => ?_
    obtain ⟨_, _, d⟩ := forall₂_right hr a ha; exact d.2.2.2
  | steal j => rw [server]; split; exacts [Hop.leaves_map _ fun _ => h, h]

/-! ## Hosts that pass the calls to the back on -/
theorem via_mapM {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (g : (x : Q) → Prog Q' R' (R x)) (f : α → Prog Q R β) (l : List α) :
    (l.mapM f).via g = l.mapM fun a => (f a).via g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.mapM_cons, via_bind, via_pure, ih]
section Via
variable {g : (x : Mid X S F Sh C P Sd Z N) → Server X Key S F Sh C P Sd V N (Mid.Ans X Key S F Sh C P Sd V N x)}
  (hg : ∀ q, g (.inl q) = call (Sum.inl q))
include hg
theorem via_back (q) : (back' q : Server X Key S F Sh C P Sd V N _).via g = back' q := (via_call ..).trans (hg q)
theorem via_hashOf (a) : (hashOf a : Server X Key S F Sh C P Sd V N _).via g = hashOf a := by rw [hashOf, via_map, via_back hg]
theorem via_labels (j l) : (labels first j l : Server X Key S F Sh C P Sd V N _).via g = labels first j l := by simp only [labels, via_mapM, via_back hg]
theorem via_carry (π₀ t j p r) :
    (carry c dig le cutA cut first π₀ t j p r : Server X Key S F Sh C P Sd V N _).via g = carry c dig le cutA cut first π₀ t j p r := by
  simp only [carry, via_bind, via_back hg, via_each, via_hashOf hg, via_mapM, via_pure]
end Via

/-! ## The keys of late hidden entries are never read -/
theorem via_place (j : Fin N) (p : Pub S F) (x : X) (y z kind com e) :
    (place dig first hidden j p x y z kind com e : Server X Key S F Sh C P Sd V N _).via (wipe c) =
    (fun r => (r.1, { r.2 with r := if first ≤ j ∧ hidden x then c.cut 0 else r.2.r })) <$> place dig first hidden j p x y z kind com e := by
  simp [place, wipe, blind]
def Slot.Kin (j : Fin N) (s s' : Slot X Key S F C) : Prop :=
  s.x = s'.x ∧ s.last = s'.last ∧ (¬ (first ≤ j ∧ hidden s.x) → s = s')
def Kin (t t' : Desk X Key S F C N) : Prop := ∃ l, t' = { t with slots := l } ∧ List.Forall₂ (Slot.Kin first hidden t.gen) t.slots l
theorem find_rel {A B : Type} {D : A → B → Prop} {f : A → Bool} {g : B → Bool} {l l'} (h : List.Forall₂ D l l')
    (e : ∀ a b, D a b → f a = g b) : Option.Rel D (l.find? f) (l'.find? g) := by
  induction h with
  | nil => exact .none
  | cons d _ ih => simp only [List.find?_cons, ← e _ _ d]; split; exacts [.some d, ih]
theorem map_rel {A B E : Type} {D : A → B → Prop} {f : A → E} {g : B → E} {l l'} (h : List.Forall₂ D l l')
    (e : ∀ a b, D a b → f a = g b) : l.map f = l'.map g := by
  induction h with
  | nil => rfl
  | cons d _ ih => simp [e _ _ d, ih]
theorem twin_mapM {Q : Type} {R : Q → Type} {A B A' B' : Type} {D : A → B → Prop} {D' : A' → B' → Prop} {f : A → Prog Q R A'}
    {g : B → Prog Q R B'} {l l'} (h : List.Forall₂ D l l') (e : ∀ a b, D a b → Twin D' (f a) (g b)) :
    Twin (List.Forall₂ D') (l.mapM f) (l'.mapM g) := by
  induction h with
  | nil => exact .pure .nil
  | cons d _ ih => simp only [List.mapM_cons]; exact (e _ _ d).bind fun _ _ a => ih.bind fun _ _ b => .pure (.cons a b)
theorem zip_rel {A B E : Type} {D : A → B → Prop} {l l'} (h : List.Forall₂ D l l') (ys : List E) :
    List.Forall₂ (fun a b => D a.1 b.1 ∧ a.2 = b.2) (l.zip ys) (l'.zip ys) := by
  induction h generalizing ys with
  | nil => exact .nil
  | cons d _ ih => cases ys; exacts [.nil, .cons ⟨d, rfl⟩ (ih _)]
theorem carry_twin {t : Desk X Key S F C N} (π₀) (l) (j p) {r r' : List (Slot X Key S F C × Item F C × Opening Key C)} (e : r.map (·.2.1) = r'.map (·.2.1)) :
    Twin (fun a a' => a.1 = a'.1 ∧ a.2 = turned le t j p r ∧ a'.2 = turned le { t with slots := l } j p r')
    (carry (V := V) (P := P) (Sd := Sd) c dig le cutA cut first π₀ t j p r) (carry c dig le cutA cut first π₀ { t with slots := l } j p r') := by
  refine Twin.leaves (Rel := fun a a' => a.1 = a'.1) ?_ (leaves_carry c dig le cutA cut first _ t j p r)
    (leaves_carry c dig le cutA cut first _ _ j p r')
  unfold carry; rw [e]
  repeat refine .binds _ fun _ => ?_
  exact .pure rfl
theorem labels_congr (j : Fin N) {l l' : List (Slot X Key S F C)} (e : l.map (·.x) = l'.map (·.x)) :
    (labels first j l : Server X Key S F Sh C P Sd V N _) = labels first j l' := by
  have (l : List (Slot X Key S F C)) : (labels first j l : Server X Key S F Sh C P Sd V N _) = (l.map (·.x)).mapM fun x => back' (.label j (first ≤ j) (.name x)) := by
    rw [List.mapM_map]; rfl
  rw [this, this, e]
theorem wipe_step (q) (t t' : Desk X Key S F C N) (h : Kin first hidden t t') : Twin (fun r r' => r.1 = r'.1 ∧ Kin first hidden r.2 r'.2)
    ((server (V := V) (P := P) (Sd := Sd) c dig le cutA cut first hidden b q t).via (wipe c))
    (server c dig le cutA cut first hidden b q t') := by
  obtain ⟨l, rfl, h⟩ := h
  have w : ∀ q, wipe (X := X) (S := S) (C := C) (V := V) (P := P) (Sd := Sd) (N := N) c (.inl q) = call (Sum.inl q) := fun _ => rfl
  have same : Kin first hidden t { t with slots := l } := ⟨l, rfl, h⟩
  have dead : Kin first hidden { t with dead := true } { t with slots := l, dead := true } := ⟨l, rfl, h⟩
  have fd x := find_rel h (f := (·.x = x)) (g := (·.x = x)) fun _ _ d => by rw [d.1]
  cases q with
  | pass q => simp only [server, via_map, via_back w]; exact .maps _ fun _ => ⟨rfl, same⟩
  | put new x₀ x₁ com e =>
    simp only [server_put, via_ite]
    refine ite_rel Iff.rfl (.pure ⟨rfl, same⟩) ?_
    generalize (if b then x₁ else x₀) = x
    have := fd x
    generalize e₁ : List.find? _ t.slots = o, List.find? _ l = o' at this
    cases this with
    | none =>
      simp only [Option.elim, join, via_bind, via_hashOf w, via_back w, via_ite, via_map, via_place, Functor.map_map]
      refine .binds _ fun u => .binds _ fun y => ite_rel Iff.rfl (.pure ⟨rfl, dead⟩) (.maps _ fun r => ⟨rfl, _, rfl, ?_⟩)
      exact List.rel_append h (.cons ⟨rfl, rfl, fun n => by dsimp only [joined] at n; simp only [n, if_false]⟩ .nil)
    | @some s s' d =>
      simp only [Option.elim, renew, via_ite, via_map, via_place, Functor.map_map, ← d.2.1]
      refine ite_rel Iff.rfl (.pure ⟨rfl, dead⟩) (.maps _ fun r => ⟨rfl, _, rfl, ?_⟩)
      simp only [updated, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      refine h.imp fun a a' k => ?_
      rw [← k.1]; split
      · have x := (found e₁).2
        exact ⟨d.1, rfl, fun n => by cases d.2.2 n; simp only [Slot.next, x] at n; simp only [n, if_false]⟩
      · exact k
  | audit ys => simp only [server, via_ite, via_map, via_back w]; exact ite_rel Iff.rfl (.pure ⟨rfl, same⟩) (.maps _ fun _ => ⟨rfl, same⟩)
  | lookup x =>
    simp only [server]; split
    · exact .pure ⟨rfl, same⟩
    rename_i n
    simp only [via_bind, via_hashOf w, via_back w, via_pure]
    refine .binds _ fun u => .binds _ fun y => .binds _ fun π => .pure ⟨?_, same⟩
    have := fd x
    generalize e₁ : List.find? _ t.slots = o, List.find? _ l = o' at this
    cases this with
    | none => rfl
    | some d => cases d.2.2 (by rw [(found e₁).2]; exact fun e => n (.inr e)); rfl
  | rotate e =>
    simp only [server_rotate]; split; swap; exact .pure ⟨rfl, same⟩
    simp only [turn, via_bind, via_back w, via_labels first w, via_ite, via_carry c dig le cutA cut first w]
    rw [labels_congr first _ (map_rel h fun _ _ d => d.1)]
    refine .binds _ fun _ => .binds _ fun p => .binds _ fun ys => ite_rel (D := Twin _) ?_ (.pure ⟨rfl, dead⟩) ?_
    · simp only [Clash, map_rel h (f := (·.last.1)) (g := (·.last.1)) fun _ _ d => by rw [d.2.1]]
    rename_i h'
    refine (Twin.bind (Rel := List.Forall₂ fun r r' => Slot.Kin first hidden t.gen r.1 r'.1 ∧ r.2.1 = r'.2.1 ∧
      (¬ (first ≤ t.gen.val + 1 ∧ hidden r.1.x) → r.2.2 = r'.2.2)) ?_ fun r r' d => ?_)
    · simp only [anchors, via_mapM, via_map, via_place, Functor.map_map]
      refine twin_mapM (zip_rel h ys) fun a a' d => ?_
      rw [← d.2, ← d.1.1, ← d.1.2.1]
      exact .maps _ fun r => ⟨d.1, rfl, fun n => by simp only [n, if_false]⟩
    · have e := map_rel d (f := (·.2.1)) (g := (·.2.1)) fun _ _ d => d.2.1
      refine (carry_twin c dig le cutA cut first _ l _ p e).mono fun a a' k => ⟨k.1, ?_⟩
      rw [k.2.1, k.2.2]
      refine ⟨_, by simp only [turned, e]; rfl, ?_⟩
      simp only [turned, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      refine d.imp fun a a' k => ⟨k.1.1, by rw [k.2.1], fun n => ?_⟩
      rw [k.1.2.2 fun e => n ⟨by have := e.1; dsimp only; omega, e.2⟩, k.2.1, k.2.2 n]
  | steal j => simp only [server, via_ite, via_map, via_back w]; exact ite_rel Iff.rfl (.maps _ fun _ => ⟨rfl, same⟩) (.pure ⟨rfl, same⟩)
theorem wipe_run [NeZero N] (A : Attacker X Key S F Sh C P Sd V N) :
    (run c dig le cutA cut first hidden b A).via (wipe c) = run c dig le cutA cut first hidden b A := by
  simp only [run, via_bind, via_back (g := wipe c) fun _ => rfl, via_map, via_serve]
  congr 1; funext p
  refine twin_eq (Twin.map ((Twin.serve (wipe_step c dig le cutA cut first hidden) A ⟨_, rfl, .nil⟩).mono fun _ _ e => e.1))
end Vrf.Transparency.Anchored
