import Vrf.Transparency.Proof.Rounds
/-! # With ideal generations from the first challenge on, the bit changes only the names of the challenged inputs -/
noncomputable section
namespace Vrf.Transparency
open Classical Common Vrf.Nizk Vrf.Core Function
variable {G X U Y Key Pub Z P K S α β τ : Type} {R : G → Type} {V : Z → Type} {N : ℕ}

section Loops
variable {Q Q' σ σ' α' β' : Type} {A : Q → Type} {A' : Q' → Type}
theorem Twin.mapM {h : (x : Q) → σ → Prog Q' A' (A x × σ)} {h' : (x : Q) → σ' → Prog Q' A' (A x × σ')} {f : α → Prog Q A β}
    {f' : α' → Prog Q A β'} {Inv : List α → List α' → σ → σ' → Prop} {D : β → β' → Prop}
    (step : ∀ a l a' l' s s', Inv (a :: l) (a' :: l') s s' →
      Twin (fun r r' => D r.1 r'.1 ∧ Inv l l' r.2 r'.2) ((f a).serve h s) ((f' a').serve h' s'))
    {l : List α} {l' : List α'} (e : l.length = l'.length) {s s'} (i : Inv l l' s s') :
    Twin (fun r r' => List.Forall₂ D r.1 r'.1 ∧ Inv [] [] r.2 r'.2) ((l.mapM f).serve h s) ((l'.mapM f').serve h' s') := by
  induction l generalizing l' s s' with
  | nil => cases l' <;> cases e; exact .pure ⟨.nil, i⟩
  | cons a l ih =>
    cases l' with
    | nil => cases e
    | cons a' l' =>
      simp only [List.mapM_cons, serve_seq]
      exact (step _ _ _ _ _ _ i).bind fun r r' d => (ih (Nat.succ.inj e) d.2).bind fun _ _ d' => .pure ⟨.cons d.1 d'.1, d'.2⟩
theorem leaves_mapM {f : α → Prog Q A β} {g : β → α'} {g' : α → α'} (h : ∀ a, Leaves (fun b => g b = g' a) (f a)) (l : List α) :
    Leaves (fun r => r.map g = l.map g') (l.mapM f) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.mapM_cons]
    exact Hop.leaves_bind (h a) fun b e => Hop.leaves_bind ih fun r e' => by simp [leaves_pure, e, e']
theorem forall₂_eq {l l' : List α} (h : List.Forall₂ Eq l l') : l = l' := List.forall₂_eq_eq_eq (α := α) ▸ h
end Loops

/-- Equal labels, at equal inputs or at barred ones. -/
def Renamed (bar : List X) : List (X × β) → List (X × β) → Prop :=
  List.Forall₂ fun a b => a.2 = b.2 ∧ (a.1 = b.1 ∨ a.1 ∈ bar ∧ b.1 ∈ bar)
namespace Renamed
variable {bar bar' : List X} {T T' : List (X × β)} (h : Renamed bar T T')
include h
theorem snd : T.map (·.2) = T'.map (·.2) := by induction h <;> simp_all
theorem mono (s : bar ⊆ bar') : Renamed bar' T T' := h.imp fun _ _ e => ⟨e.1, e.2.imp_right fun m => ⟨s m.1, s m.2⟩⟩
theorem find {x : X} (n : x ∉ bar) : (T.find? (·.1 = x)).map (·.2) = (T'.find? (·.1 = x)).map (·.2) := by
  induction h with
  | nil => rfl
  | @cons a b _ _ e _ ih =>
    have : a.1 = x ↔ b.1 = x := e.2.elim (fun e => by rw [e]) fun m => ⟨fun e => absurd (e ▸ m.1) n, fun e => absurd (e ▸ m.2) n⟩
    by_cases c : b.1 = x <;> simp [this, c, ih, e.1]
theorem mem {x : X} (n : x ∉ bar) : x ∈ T.map (·.1) ↔ x ∈ T'.map (·.1) := by
  have := congrArg Option.isSome (h.find n)
  rw [Option.isSome_map, Option.isSome_map, Bool.eq_iff_iff] at this
  simpa using this
end Renamed
theorem find_none {T : List (X × Y)} {x : X} (n : x ∉ T.map (·.1)) : T.find? (·.1 = x) = none := by
  simpa using fun a b m e => n (List.mem_map.2 ⟨(a, b), m, e⟩)

namespace Labelling
variable (L : Labelling R U Y Key Pub) {rel : S → Key × Key → Prop} (Γ : System rel V P K) (a : Plan N) (lo : Low V S (Key × Key) P τ)
/-- Two states of the back that differ in their tables. -/
structure Pair (j : Fin N) (D : List (X × Y) → List (X × Y) → Prop) (u u' : Held X Y Key Pub N × Γ.σ × τ) : Prop where
  (low : u.2 = u'.2) (keys : u.1.keys = u'.1.keys) (fakes : u.1.fakes = u'.1.fakes)
  later : ∀ i, j < i → u.1.tables i = [] ∧ u'.1.tables i = []
  now : D (u.1.tables j) (u'.1.tables j)
variable {Γ} {j : Fin N} {D D' : List (X × Y) → List (X × Y) → Prop} {u u' : Held X Y Key Pub N × Γ.σ × τ}
theorem Pair.mono (h : Pair Γ j D u u') (i : D (u.1.tables j) (u'.1.tables j) → D' (u.1.tables j) (u'.1.tables j)) : Pair Γ j D' u u' :=
  ⟨h.low, h.keys, h.fakes, h.later, i h.now⟩
theorem other_twin (h : Pair Γ j D u u') (c : Back ((G ⊕ X) ⊕ Z) X S N) (hc : ¬ c matches .label ..) :
    Twin (fun r r' => r.1 = r'.1 ∧ Pair Γ j D r.2 r'.2) (L.uni Γ a lo c u) (L.uni Γ a lo c u') := by
  rcases c with ((c | z) | ⟨i, l⟩ | ⟨i, l, x⟩ | i | ⟨σ, i, j', l⟩) <;> simp only [uni, keyOf, Held.wit, pubOf, h.low, h.keys, h.fakes]
  case label => simp at hc
  case key => exact .pure ⟨rfl, h⟩
  case pub =>
    split <;> simp only [left_map, Functor.map_map] <;>
      exact .maps _ fun _ => ⟨rfl, rfl, by simp, by simp, by simpa using h.later, by simpa using h.now⟩
  case pass.inl => exact .maps _ fun _ => ⟨rfl, h⟩
  all_goals exact .maps _ fun _ => ⟨rfl, rfl, h.keys, h.fakes, h.later, h.now⟩
theorem label_twin (h : Pair Γ j D u u') (l : Bool) {x x' : X} (e : ¬ a.ideal j l → x = x')
    (hD : ∀ T T', D T T' → T.map (·.2) = T'.map (·.2) ∧ (T.find? (·.1 = x)).map (·.2) = (T'.find? (·.1 = x')).map (·.2) ∧ D' T T' ∧
      ∀ y, D' ((x, y) :: T) ((x', y) :: T')) :
    Twin (fun r r' => r.1 = r'.1 ∧ Pair Γ j D' r.2 r'.2) (L.uni Γ a lo (.label j l x) u) (L.uni Γ a lo (.label j l x') u') := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hD _ _ h.now
  simp only [uni, labelOf, h.keys, h.fakes]
  split <;> simp only [left_map, left_bind, _root_.map_bind, Functor.map_map, left_draw]
  · refine .binds _ fun p => ?_
    have later (T T' : List (X × Y)) i (hi : j < i) : update u.1.tables j T i = [] ∧ update u'.1.tables j T' i = [] := by
      simpa [hi.ne'] using h.later i hi
    unfold draw
    cases e₁ : (u.1.tables j).find? (·.1 = x) <;> cases e₂ : (u'.1.tables j).find? (·.1 = x') <;> simp [e₁, e₂] at h₂
    · simp only [Functor.map_map, h₁]
      exact .maps _ fun y => ⟨rfl, h.low, rfl, rfl, later _ _, by simpa using h₄ y⟩
    · exact .pure ⟨h₂, h.low, rfl, rfl, later _ _, by simpa using h₃⟩
  · cases e ‹_›
    exact .binds _ fun _ => .maps _ fun _ => ⟨rfl, h.mono fun _ => h₃⟩

/-- Renamed tables whose inputs lie in `I` and `I'`. -/
def Within (bar : List X) (I I' : X → Prop) (T T' : List (X × Y)) : Prop :=
  Renamed bar T T' ∧ (∀ x ∈ T.map (·.1), I x) ∧ ∀ x ∈ T'.map (·.1), I' x
theorem Within.mono {bar bar' : List X} {I I' J J' : X → Prop} {T T' : List (X × Y)} (h : Within bar I I' T T') (s : bar ⊆ bar')
    (i : ∀ x, I x → J x) (i' : ∀ x, I' x → J' x) : Within bar' J J' T T' :=
  ⟨h.1.mono s, fun x m => i x (h.2.1 x m), fun x m => i' x (h.2.2 x m)⟩
theorem Within.cons {bar : List X} {I I' : X → Prop} {T T' : List (X × Y)} (h : Within bar I I' T T') {x x' : X} (y : Y)
    (r : x = x' ∨ x ∈ bar ∧ x' ∈ bar) (i : I x) (i' : I' x') : Within bar I I' ((x, y) :: T) ((x', y) :: T') :=
  ⟨.cons ⟨rfl, r⟩ h.1, List.forall_mem_cons.2 ⟨i, h.2.1⟩, List.forall_mem_cons.2 ⟨i', h.2.2⟩⟩
variable (Γ) (o : Option (Fin N))
structure Masked (t : Books X Y Pub N) (e' : List (X × Y)) (u u' : Held X Y Key Pub N × Γ.σ × τ) : Prop where
  entries : Renamed t.barred t.entries e'
  (nodup : (t.entries.map (·.1)).Nodup) (nodup' : (e'.map (·.1)).Nodup)
  back : Pair Γ t.gen (Within t.barred (fun x => x ∈ t.looked ∨ x ∈ t.entries.map (·.1)) fun x => x ∈ t.looked ∨ x ∈ e'.map (·.1)) u u'
  phase : t.first = none ∧ t.barred = [] ∧ t.late = false ∨ t.first = o ∧ o.isSome ∧ a.ideal t.gen t.late
variable (ha : ∀ t ∈ o, a.ideal t false ∧ ∀ j, a.ideal j true) (cut : List (Y × Y) → List (List (Y × Y))) (b b' : Bool)
  {Γ : System L.rel V P K} (lo : Low V (Says U Y Pub) (Key × Key) P τ)
include ha in
theorem front_twin (c : Call ((G ⊕ X) ⊕ Z) X N) {t : Books X Y Pub N} {e' : List (X × Y)} {u u' : Held X Y Key Pub N × Γ.σ × τ}
    (h : Masked Γ a o t e' u u') :
    Twin (fun r r' => r.1.1 = r'.1.1 ∧ ∃ e', r'.1.2 = { r.1.2 with entries := e' } ∧ Masked Γ a o r.1.2 e' r.2 r'.2)
      ((front cut b c t).serve (L.uni Γ a lo) u) ((front cut b' c { t with entries := e' }).serve (L.uni Γ a lo) u') ∨
    Leaves (fun r => r.1.2.first.isSome ∧ r.1.2.first ≠ o) ((front cut b c t).serve (L.uni Γ a lo) u) := by
  cases c with
  | pass c =>
    simp only [front, serve_map, serve_call]
    exact .inl ((L.other_twin a lo h.back (.pass c) (by simp)).mono fun r r' e =>
      ⟨e.1, e', rfl, h.entries, h.nodup, h.nodup', e.2, h.phase⟩).map
  | insert x =>
    refine .inl ?_
    by_cases n : x ∈ t.barred
    · simp only [front, n, true_or, if_true]; exact .pure ⟨rfl, e', rfl, h⟩
    simp only [front, n, false_or, ← h.entries.mem n]
    split
    · exact .pure ⟨rfl, e', rfl, h⟩
    rename_i m
    simp only [serve_map, serve_call]
    refine ((L.label_twin a lo (D' := Within t.barred (fun z => z ∈ t.looked ∨ z ∈ t.entries.map (·.1) ++ [x])
      fun z => z ∈ t.looked ∨ z ∈ e'.map (·.1) ++ [x]) h.back t.late (fun _ => rfl) fun T T' w => ?_).mono fun r r' e =>
      ⟨by rw [e.1], e' ++ [(x, r'.1)], rfl, ?_, ?_, ?_, by simpa using e.2, h.phase⟩).map
    · have w' := w.mono (fun _ => id) (J := fun z => z ∈ t.looked ∨ z ∈ t.entries.map (·.1) ++ [x])
        (J' := fun z => z ∈ t.looked ∨ z ∈ e'.map (·.1) ++ [x]) (fun _ => .imp_right (List.mem_append_left _))
        (fun _ => .imp_right (List.mem_append_left _))
      exact ⟨w.1.snd, w.1.find n, w', fun y => w'.cons y (.inl rfl) (by simp) (by simp)⟩
    · exact List.rel_append h.entries (.cons ⟨e.1, .inl rfl⟩ .nil)
    · simpa [List.nodup_append_comm] using ⟨by simpa using m, h.nodup⟩
    · simpa [List.nodup_append_comm] using ⟨by simpa using mt (h.entries.mem n).2 m, h.nodup'⟩
  | lookup xs =>
    refine .inl ?_
    simp only [front]
    split
    · exact .pure ⟨rfl, e', rfl, h⟩
    rename_i n
    simp only [serve_seq, serve_call, serve_pure]
    refine (Twin.mapM (D := Eq) (Inv := fun l l' u u' => l = l' ∧ l ⊆ xs ∧ Pair Γ t.gen (Within t.barred
      (fun x => x ∈ xs ++ t.looked ∨ x ∈ t.entries.map (·.1)) fun x => x ∈ xs ++ t.looked ∨ x ∈ e'.map (·.1)) u u') ?_ rfl
      ⟨rfl, fun _ => id, h.back.mono fun w => w.mono (fun _ => id) (fun _ => .imp_left (List.mem_append_right _))
        fun _ => .imp_left (List.mem_append_right _)⟩).bind fun r r' e => ?_
    · rintro x l _ _ s s' ⟨⟨⟩, sub, p⟩
      have m : x ∈ xs := sub List.mem_cons_self
      simp only [serve_seq, serve_call, serve_pure]
      refine (L.other_twin a lo p _ (by simp)).bind fun r r' e => (L.label_twin a lo e.2 t.late (fun _ => rfl) fun T T' w =>
        ⟨w.1.snd, w.1.find fun i => n ⟨x, m, i⟩, w, fun y => w.cons y (.inl rfl) (by simp [m]) (by simp [m])⟩).bind fun _ _ e' => ?_
      exact .pure ⟨by rw [e.1, e'.1], trivial, fun _ i => sub (List.mem_cons_of_mem _ i), e'.2⟩
    · rw [← forall₂_eq e.1]
      exact (L.other_twin a lo e.2.2.2 _ (by simp)).bind fun _ _ e₁ =>
        .pure ⟨by rw [e₁.1], e', rfl, h.entries, h.nodup, h.nodup', e₁.2, h.phase⟩
  | rotate =>
    refine .inl ?_
    simp only [front]
    split
    swap; · exact .pure ⟨rfl, e', rfl, h⟩
    rename_i lt
    set j : Fin N := ⟨_, lt⟩
    have lt : t.gen < j := Nat.lt_succ_self _
    simp only [serve_seq, serve_call, serve_pure]
    have p₀ : Pair Γ j (fun T T' => T = [] ∧ T' = []) u u' :=
      ⟨h.back.low, h.back.keys, h.back.fakes, fun i l => h.back.later i (lt.trans l), h.back.later j lt⟩
    refine (L.other_twin a lo p₀ _ (by simp)).bind fun p p' e₀ => ?_
    rw [← e₀.1]
    have keys (l : List (X × Y)) s := leaves_served (leaves_mapM (g := Prod.fst) (g' := Prod.fst) (f := fun e : X × Y => do
      let y : Y ← call (R := Back.Reply (S := Says U Y Pub) (Hashes R X U V) Y Key Pub P) (Back.label j t.first.isSome e.1)
      pure (e.1, e.2, y)) (fun _ _ => rfl) l) (L.uni Γ a lo) s
    refine ((Twin.mapM (D := fun r r' : X × Y × Y => r.2 = r'.2 ∧ (r.1 = r'.1 ∨ r.1 ∈ t.barred ∧ r'.1 ∈ t.barred))
      (Inv := fun l l' u u' => Renamed t.barred l l' ∧ (l.map (·.1)).Nodup ∧ (l'.map (·.1)).Nodup ∧ l ⊆ t.entries ∧ l' ⊆ e' ∧
        Pair Γ j (Within t.barred (fun x => x ∈ t.entries.map (·.1) ∧ x ∉ l.map (·.1)) fun x => x ∈ e'.map (·.1) ∧ x ∉ l'.map (·.1)) u u')
      ?_ h.entries.length_eq ⟨h.entries, h.nodup, h.nodup', fun _ => id, fun _ => id, e₀.2.mono fun w => by
        rw [w.1, w.2]; exact ⟨.nil, nofun, nofun⟩⟩).leaves (keys _ _) (keys _ _)).bind fun l l' ⟨⟨e₁, e₂⟩, k, k'⟩ => ?_
    · rintro x l x' l' s s' ⟨r, n, n', sub, sub', p⟩
      obtain ⟨r, r'⟩ := List.forall₂_cons.1 r
      rw [List.map_cons, List.nodup_cons] at n n'
      simp only [serve_seq, serve_call, serve_pure]
      refine (L.label_twin a lo p _ (fun i => r.2.elim id fun m => ?_) fun T T' w => ?_).bind fun _ _ e =>
        .pure ⟨⟨by rw [r.1, e.1], r.2⟩, r', n.2, n'.2, fun _ i => sub (List.mem_cons_of_mem _ i),
          fun _ i => sub' (List.mem_cons_of_mem _ i), e.2⟩
      · rcases h.phase with f | f
        · simp [f.2.1] at m
        · obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1 f.2.1
          exact absurd (by simpa [f.1, hg] using (ha g hg).2 j) i
      · have w' := w.mono (fun _ => id) (J := fun z => z ∈ t.entries.map (·.1) ∧ z ∉ l.map (·.1))
          (J' := fun z => z ∈ e'.map (·.1) ∧ z ∉ l'.map (·.1)) (fun _ => .imp_right (mt (List.mem_cons_of_mem _)))
          (fun _ => .imp_right (mt (List.mem_cons_of_mem _)))
        refine ⟨w.1.snd, ?_, w', fun y => w'.cons y r.2 ⟨List.mem_map_of_mem (sub List.mem_cons_self), n.1⟩
          ⟨List.mem_map_of_mem (sub' List.mem_cons_self), n'.1⟩⟩
        rw [find_none fun i => (w.2.1 _ i).2 List.mem_cons_self, find_none fun i => (w.2.2 _ i).2 List.mem_cons_self]
    have ren : Renamed t.barred l.1 l'.1 := e₁
    rw [← ren.snd]
    refine (Twin.mapM (D := Eq) (Inv := fun l l' u u' => l = l' ∧ Pair Γ j (Within t.barred (· ∈ t.entries.map (·.1))
      (· ∈ e'.map (·.1))) u u') ?_ rfl ⟨rfl, e₂.2.2.2.2.2.mono fun w => w.mono (fun _ => id) (fun _ => And.left) fun _ => And.left⟩).bind
      fun r r' e => ?_
    · rintro x l _ _ s s' ⟨⟨⟩, p⟩
      simp only [serve_call]
      exact (L.other_twin a lo p (.prove _ t.gen j _) (by simp)).mono fun _ _ e => ⟨e.1, trivial, e.2⟩
    have k₁ : (l.1.map fun e => (e.1, e.2.2)).map (·.1) = t.entries.map (·.1) := by rw [List.map_map]; exact k
    have k₂ : (l'.1.map fun e => (e.1, e.2.2)).map (·.1) = e'.map (·.1) := by rw [List.map_map]; exact k'
    refine .pure ⟨by rw [← forall₂_eq e.1], _, rfl, ?_, k₁ ▸ h.nodup, k₂ ▸ h.nodup', ?_, ?_⟩
    · exact List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (e₁.imp fun _ _ e => ⟨by rw [e.1], e.2⟩))
    · exact e.2.2.mono fun w => w.mono (fun _ => id) (fun _ i => .inr (k₁ ▸ i)) fun _ i => .inr (k₂ ▸ i)
    · refine h.phase.imp (fun f => ⟨f.1, f.2.1, by simp [f.1]⟩) fun f => ⟨f.1, f.2.1, ?_⟩
      obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1 f.2.1
      simpa [f.1, hg] using (ha g hg).2 j
  | steal j =>
    refine .inl ?_
    simp only [front]
    split
    swap; · exact .pure ⟨rfl, e', rfl, h⟩
    simp only [serve_map, serve_call]
    exact ((L.other_twin a lo h.back (.key j) (by simp)).mono fun r r' e =>
      ⟨e.1, e', rfl, h.entries, h.nodup, h.nodup', e.2, h.phase⟩).map
  | challenge x₀ x₁ =>
    have same : (∃ x ∈ [x₀, x₁], x ∈ t.barred ∨ x ∈ t.looked ∨ x ∈ e'.map (·.1)) ↔
        ∃ x ∈ [x₀, x₁], x ∈ t.barred ∨ x ∈ t.looked ∨ x ∈ t.entries.map (·.1) :=
      exists_congr fun x => and_congr_right fun _ => by
        by_cases n : x ∈ t.barred
        · simp [n]
        · rw [h.entries.mem n]
    simp only [front, same]
    split
    · exact .inl (.pure ⟨rfl, e', rfl, h⟩)
    rename_i n
    simp only [serve_map, serve_call]
    by_cases d : t.first.or (some t.gen) = o
    swap; · exact .inr (Hop.leaves_map _ fun _ => ⟨by cases t.first <;> rfl, d⟩)
    have os : o.isSome := by rw [← d]; cases t.first <;> rfl
    have id : a.ideal t.gen t.late := h.phase.elim (fun f => f.2.2 ▸ (ha t.gen (by simp [← d, f.1])).1) (·.2.2)
    have new (c : Bool) : (if c then x₁ else x₀) ∈ x₀ :: x₁ :: t.barred ∧ (if c then x₁ else x₀) ∉ t.looked ∧
        (if c then x₁ else x₀) ∉ t.entries.map (·.1) ∧ (if c then x₁ else x₀) ∉ e'.map (·.1) := by
      have m : (if c then x₁ else x₀) ∈ [x₀, x₁] := by cases c <;> simp
      exact ⟨by cases c <;> simp, fun i => n (.inr ⟨_, m, .inr (.inl i)⟩), fun i => n (.inr ⟨_, m, .inr (.inr i)⟩),
        fun i => n (.inr (same.1 ⟨_, m, .inr (.inr i)⟩))⟩
    have sub : t.barred ⊆ x₀ :: x₁ :: t.barred := fun _ i => by simp [i]
    generalize (if b then x₁ else x₀) = x, (if b' then x₁ else x₀) = x', new b = m, new b' = m'
    refine .inl ((L.label_twin a lo (D' := Within (x₀ :: x₁ :: t.barred) (fun z => z ∈ t.looked ∨ z ∈ t.entries.map (·.1) ++ [x])
      fun z => z ∈ t.looked ∨ z ∈ e'.map (·.1) ++ [x']) h.back t.late (absurd id) fun T T' w => ?_).mono fun r r' e =>
      ⟨by rw [e.1], e' ++ [(x', r'.1)], rfl, ?_, ?_, ?_, by simpa using e.2, .inr ⟨d, os, id⟩⟩).map
    · have w' := w.mono sub (J := fun z => z ∈ t.looked ∨ z ∈ t.entries.map (·.1) ++ [x])
        (J' := fun z => z ∈ t.looked ∨ z ∈ e'.map (·.1) ++ [x']) (fun _ => .imp_right (List.mem_append_left _))
        (fun _ => .imp_right (List.mem_append_left _))
      refine ⟨w.1.snd, ?_, w', fun y => w'.cons y (.inr ⟨m.1, m'.1⟩) (by simp) (by simp)⟩
      rw [find_none fun i => (w.2.1 _ i).elim m.2.1 m.2.2.1, find_none fun i => (w.2.2 _ i).elim m'.2.1 m'.2.2.2]
    · exact List.rel_append (h.entries.mono sub) (.cons ⟨e.1, .inr ⟨m.1, m'.1⟩⟩ .nil)
    · simpa [List.nodup_append_comm] using ⟨by simpa using m.2.2.1, h.nodup⟩
    · simpa [List.nodup_append_comm] using ⟨by simpa using m'.2.2.2, h.nodup'⟩
theorem front_first (c : Call ((G ⊕ X) ⊕ Z) X N) (t : Books X Y Pub N) (h : t.first.isSome) :
    Leaves (fun r => r.2.first = t.first) (front (R := R) (U := U) (Key := Key) (V := V) (P := P) cut b c t) := by
  cases c <;> simp only [front] <;> (try split) <;> (try rfl)
  · exact Hop.leaves_map _ fun _ => rfl
  · exact Hop.leaves_map _ fun _ => rfl
  · exact Hop.leaves_bind (Hop.leaves_true _) fun _ _ _ => rfl
  · iterate 3 refine Hop.leaves_bind (Hop.leaves_true _) fun _ _ => ?_
    rfl
  · exact Hop.leaves_map _ fun _ => rfl
  · exact Hop.leaves_map _ fun _ => by cases e : t.first <;> simp_all
include ha in
/-- On the event that the first challenge is at `o`, the bit does not count. -/
theorem bits_below [NeZero N] (A : Attacker R X U Y Key Pub V P N) (t : τ) :
    (Prod.fst <$> L.game Γ a lo t ((fun r => r.1 ∧ r.2 = o) <$> run cut b A)).Below
      (Prod.fst <$> L.game Γ a lo t ((fun r => r.1 ∧ r.2 = o) <$> run cut b' A)) := by
  simp only [game, run, serve_map, serve_seq, serve_call, Functor.map_map, _root_.map_bind, serve_serve_pair]
  have p₀ : Pair Γ (0 : Fin N) (fun T T' => T = [] ∧ T' = []) (Held.empty (X := X) (Y := Y) (Key := Key) (Pub := Pub), Γ.start, t)
      (Held.empty, Γ.start, t) := ⟨rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl⟩, rfl, rfl⟩
  refine (L.other_twin a lo p₀ _ (by simp)).below_bind fun p p' e => ?_
  refine Order.Keeps.below (Inv := fun _ (s s' : Books X Y Pub N × Held X Y Key Pub N × Γ.σ × τ) =>
    ∃ e', s'.1 = { s.1 with entries := e' } ∧ Masked Γ a o s.1 e' s.2 s'.2) (Dead := fun _ s => s.1.first.isSome ∧ s.1.first ≠ o)
    ?_ (fun c _ s _ d => ?_) ?_ (fun _ _ _ _ d h => d.2 h.2) (Order.keeps_free A) ⟨[], by rw [e.1], .nil, .nil, .nil,
      e.2.mono fun w => by rw [w.1, w.2]; exact ⟨.nil, nofun, nofun⟩, .inl ⟨rfl, rfl, rfl⟩⟩
  · rintro c _ ⟨s, u⟩ ⟨_, u'⟩ - ⟨e', rfl, h⟩
    exact (L.front_twin a o ha cut b b' lo c h).imp (·.map) leaves_map_iff.2
  · exact leaves_map_iff.2 (leaves_mono (leaves_served (front_first cut b c s.1 d.1) _ _) fun r e => e ▸ d)
  · rintro _ _ _ ⟨_, _⟩ - ⟨_, rfl, -⟩; exact id
include ha in
theorem bits_eq [NeZero N] (A : Attacker R X U Y Key Pub V P N) (t : τ) (W : Env _ (Hashes R X U V)) :
    W.Pr (Prod.fst <$> L.game Γ a lo t ((fun r => r.1 ∧ r.2 = o) <$> run cut b A)) =
      W.Pr (Prod.fst <$> L.game Γ a lo t ((fun r => r.1 ∧ r.2 = o) <$> run cut b' A)) :=
  le_antisymm ((L.bits_below a o ha cut b b' lo A t).pr W) ((L.bits_below a o ha cut b' b lo A t).pr W)
end Labelling
end Vrf.Transparency
