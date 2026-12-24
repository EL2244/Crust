import Vrf.Transparency.Quantum.Proof.Teller
/-! # All proofs are simulated in one step -/
noncomputable section
namespace Vrf.Transparency.Post
open Classical Common Vrf.Nizk Vrf.Core Function Labelling
variable {G X U Y Key Pub Z P K S α β τ ω : Type} {R : G → Type} {V : Z → Type} {N : ℕ}
  (L : Labelling R U Y Key Pub) {rel : S → Key × Key → Prop} {pubs : S → List Pub} {sup : X → U → Prop}
  (Γ : System rel V P K) (T : Tester S (Key × Key) P V)

/-- A statement has one witness at most if its public keys have one key each. -/
def Pins (rel : S → Key × Key → Prop) (pubs : S → List Pub) : Prop :=
  ∀ σ w w', rel σ w → rel σ w' → (∀ p ∈ pubs σ, ¬ Double L.opens p) → w = w'
def Good (pubs : S → List Pub) (l : List S) : Prop := ∀ p ∈ l.flatMap pubs, ¬ Double L.opens p
theorem real_zero (j : Fin N) (l) : ¬ (asking false 0 False).ideal j l := plan_zero j l
theorem real_twin (F : Front R X U Y Key Pub V P S N α) : Twin Eq (L.real Γ F) (Prod.fst <$> play L rel false 0 False (raw Γ False) () F) := by
  refine ((Twin.serve (Inv := fun s (u : Held X Y Key Pub N × Unit × Unit) => s = u.1.keys) ?_ F
    (t := (Held.empty, (), ())) rfl).mono fun _ _ h => h.1).map
  rintro c _ ⟨s, ⟨⟩, ⟨⟩⟩ rfl
  show Twin _ _ (step L rel false 0 False _ _ _)
  rcases c with ((c | z) | ⟨j, l⟩ | ⟨j, l, x⟩ | j | ⟨σ, j, j', l⟩) <;> simp only [step_hash, step_prove] <;>
    simp only [realBack, uni, pubOf, labelOf, if_neg (real_zero _ _), left_map, left_bind,
      Functor.map_map, _root_.map_bind, own_map, own_call, left_call, bind_pure_comp, raw]
  · exact .maps _ fun _ => ⟨rfl, rfl⟩
  · exact .maps _ fun _ => ⟨rfl, rfl⟩
  · exact .maps _ fun _ => by simp
  · exact .binds _ fun _ => .maps _ fun _ => ⟨rfl, rfl⟩
  · exact .pure (by simp [keyOf, plan, asking])
  · cases e : s.keys j <;> cases e' : s.keys j' <;> simp [Held.wit, e, e'] <;>
      first | exact .pure ⟨rfl, rfl⟩ | exact .maps _ fun _ => ⟨rfl, rfl⟩
theorem ask_keys {h : (c : Ask (G ⊕ X) Z S Unit) → ω → World (Pubs R X U) V (c.Reply (Pubs R X U) V P × ω)}
    (ho : ∀ g w, h (.other g) w = (·, w) <$> call (Sum.inl g)) (p : Prog G R α) (w) :
    (p.via fun g => call (R := Ask.Reply (Pubs R X U) V P) (Ask.other (Sum.inl g))).serve h w = (·, w) <$> left (left p) := by
  rw [serve_via, left, left, via_via, ← serve_still]; simp [ho]
theorem ask_twin {h : (c : Ask (G ⊕ X) Z S Unit) → ω → World (Pubs R X U) V (c.Reply (Pubs R X U) V P × ω)}
    (ho : ∀ g w, h (.other g) w = (·, w) <$> call (Sum.inl g)) {lo : Low V S (Key × Key) P τ} {Rl : ω → τ → Prop}
    (hh : ∀ z w u, Rl w u → Twin (fun r r' => r.1 = r'.1 ∧ Rl r.2 r'.2) (h (.hash z) w) (own (lo.hash z u)))
    (hp : ∀ σ k w u, Rl w u → Twin (fun r r' => r.1 = r'.1 ∧ Rl r.2 r'.2) (h (.prove σ ()) w) (own (lo.prove σ k u)))
    (F : Front R X U Y Key Pub V P S N α) {w u} (i : Rl w u) :
    Twin Eq ((·.1.1) <$> (F.serve (askBack L) fun _ => none).serve h w) (Prod.fst <$> play L rel false 0 False lo u F) := by
  rw [serve_serve_pair, Functor.map_map]
  refine ((Twin.serve (Inv := fun (s : (Fin N → Option (Key × Pub)) × ω) (u : Held X Y Key Pub N × Unit × τ) => s.1 = u.1.keys ∧ Rl s.2 u.2.2)
    ?_ F (s := (fun _ => none, w)) (t := (Held.empty, (), u)) ⟨rfl, i⟩).mono fun _ _ h => h.1).map
  rintro c ⟨_, w⟩ ⟨s, ⟨⟩, u⟩ ⟨rfl, i⟩
  show Twin _ _ (step L rel false 0 False _ _ _)
  rcases c with ((c | z) | ⟨j, l⟩ | ⟨j, l, x⟩ | j | ⟨σ, j, j', l⟩) <;> simp only [step_hash, step_prove] <;>
    simp only [askBack, uni, pubOf, labelOf, if_neg (real_zero _ _), left_map, left_bind, serve_map, serve_seq, serve_call, ask_keys ho, ho,
      Functor.map_map, _root_.map_bind, left_call, bind_pure_comp, bind_map_left, serve_pure]
  · exact .maps _ fun _ => ⟨rfl, rfl, i⟩
  · exact ((hh z w u i).mono fun _ _ e => ⟨e.1, rfl, e.2⟩).map
  · exact .maps _ fun _ => by simpa using i
  · exact .binds _ fun _ => .maps _ fun _ => ⟨rfl, rfl, i⟩
  · exact .pure (by simpa [keyOf, plan, asking] using i)
  · exact ((hp σ _ w u i).mono fun _ _ e => ⟨e.1, rfl, e.2⟩).map
theorem kept_ask (keep) (f : α → β) (F : Front R X U Y Key Pub V P S N α) :
    kept keep ((fun r => f r.1) <$> F.serve (askBack L) fun _ => none) =
      (fun r => f r.1) <$> (stored keep F).serve (askBack L) fun _ => none := by
  cases keep; rfl
  have := serve_abs (Prod.swap : (Fin N → Option (Key × Pub)) × List (S × Option P) → _)
      (h := fun x u => (fun r => (r.1.1, r.1.2, r.2)) <$> (askBack L x u.1).serve Vole.remember u.2)
      (h' := fun x u => (fun r => (r.1.1, r.1.2, r.2)) <$> (store x u.1).serve (askBack L) u.2) (fun c u => ?_) F (fun _ => none, [])
  · simp only [kept, if_true, stored_true, serve_map, serve_serve_pair, Functor.map_map]
    refine .trans ?_ (congrArg ((fun r => f r.1) <$> ·) this)
    simp only [Functor.map_map]
  have pass (p : Prog G R (Key × Pub)) (l : List (S × Option P)) : (p.via fun g => call (R := Ask.Reply (S := S) (W := Unit) (Pubs R X U) V P)
      (Ask.other (Sum.inl g))).serve Vole.remember l = (·, l) <$> p.via fun g => call (Ask.other (Sum.inl g)) := by
    rw [serve_via, ← serve_still]; simp [Vole.remember]
  rcases c with ((c | z) | ⟨j, l⟩ | ⟨j, l, x⟩ | j | ⟨σ, j, j', l⟩)
  case prove => cases e : u.2.find? (·.1 = σ) <;> simp [store, askBack, Vole.remember, e, Prod.swap]
  all_goals simp [store, askBack, Vole.remember, pass, Prod.swap]

variable (E : Env G R) (νX : X → PMF U) (E₀ : Env Z V) (hs : ∀ x, ∀ u ∈ (νX x).support, sup x u) (pins : Pins L rel pubs)
  {F : Front R X U Y Key Pub V P S N Prop} {Po} (hF : Orderly L rel pubs sup Po F) (keep : Bool)
include hs pins hF
theorem lone_eq (lo : Low V S (Key × Key) P τ) (s : τ) :
    (world E νX E₀).Pr ((fun r => r.1.1 ∧ Good L pubs r.1.2) <$> play L rel false 0 False lo s (stored keep (noting F))) =
    (world E νX E₀).Pr ((fun r => r.1.1 ∧ Good L pubs r.1.2) <$> play L rel false 0 False (lone rel lo) s (stored keep (noting F))) := by
  let lo' : Low V S (Key × Key) P τ := ⟨lo.hash, fun σ w u => if Transparency.Sound rel σ w then lo.prove σ w u else (lone rel lo).prove σ w u⟩
  rw [pr_congr (checked L _ _ lo lo' E νX E₀ hs (fun _ _ _ _ _ _ => ⟨real_zero _ _, real_zero _ _⟩) rfl (fun σ w u h => (if_pos h).symm)
    (orderly_stored L rel (orderly_noting L rel hF) keep) s)]
  have same c m u : step (X := X) (N := N) L rel false 0 False lo' c u = step L rel false 0 False (lone rel lo) c u ∨
      ∀ r, ¬ Good L pubs ((notes (R := R) (U := U) (V := V) (Y := Y) (Key := Key) (Pub := Pub) (P := P)).next c m r) := by
    rcases c with ((c | z) | ⟨j, l⟩ | ⟨j, l, x⟩ | j | ⟨σ, j, j', l⟩)
    case prove =>
      refine or_iff_not_imp_right.2 fun g => ?_
      obtain ⟨_, g⟩ := not_forall.1 g
      simp only [step_prove, lo']
      split
      swap; rfl
      obtain ⟨w, e, h⟩ := ‹Transparency.Sound ..›
      have u1 : ∃! w, rel σ w := ⟨w, h, fun w' h' => pins σ _ _ h' h fun p i => not_not.1 g p (by simp [notes, i])⟩
      have : only rel σ = some w := by rw [only, dif_pos u1, u1.unique u1.choose_spec.1 h]
      rw [show u.1.wit j j' = some w from e]; simp [lone, this]
    all_goals exact .inl rfl
  have stay (c : Back ((G ⊕ X) ⊕ Z) X S N) (m : List S) r (d : ¬ Good L pubs m) :
      ¬ Good L pubs ((notes (R := R) (U := U) (V := V) (Y := Y) (Key := Key) (Pub := Pub) (P := P)).next c m r) := fun g => d fun p i => g p (by
    cases c <;> first | exact i | exact List.mem_append_right _ i)
  have dead (a : Prop × List S) (m : List S) (i : m ⊆ a.2) (d : ¬ Good L pubs m) : ¬ (a.1 ∧ Good L pubs a.2) := fun g =>
    d fun p j => g.2 p (by simp only [List.mem_flatMap] at j ⊢; exact j.imp fun _ h => ⟨i h.1, h.2⟩)
  apply le_antisymm <;>
    refine (Order.Keeps.below (Inv := fun _ u u' => u = u') (Dead := fun m _ => ¬ Good L pubs m) (fun c m u _ _ e => ?_)
      (fun c m _ _ d => leaves_mono (Hop.leaves_true _) fun r _ => stay c m _ d) (fun _ _ _ _ _ _ => id) (fun a m _ i d => dead a m i d)
      (notes_kept keep F) rfl).pr _ <;> subst e <;> refine (same c m u).imp (fun e => ?_) fun d => leaves_mono (Hop.leaves_true _) fun r _ => d _
  all_goals unfold step at e; rw [e]; exact (Twin.refl _).mono fun _ _ e => e ▸ ⟨rfl, rfl⟩
/-- **The step to simulated proofs,** on one side. -/
theorem simulate_all : (world E νX E₀).Pr (L.real Γ (stored keep F)) ≤
    (world E νX E₀).Pr (Prod.fst <$> play L rel false 0 False (tested T) (T.start, []) (stored keep F)) +
    gap Γ T (world E νX E₀) (only rel) (kept keep (asker L pubs F)) + doubles L.opens (world E νX E₀) (namer L Γ pubs keep F) := by
  set W := world E νX E₀
  set H := stored keep (noting F) with hH
  let f : Prop × List S → Prop := fun r => r.1 ∧ Good L pubs r.2
  have e : stored keep F = Prod.fst <$> H := by rw [hH, ← stored_map, noting_fst]
  have ask : kept keep (asker L pubs F) = (fun r => f r.1) <$> H.serve (askBack L) fun _ => none := kept_ask L keep f _
  have tw {p q : World (Pubs R X U) V (Prop × List S)} (h : Twin Eq p q) : W.Pr (f <$> p) = W.Pr (f <$> q) :=
    (h.mono fun _ _ e => e ▸ .rfl).pr_eq W
  have a : W.Pr (L.real Γ (stored keep F)) ≤ W.Pr (f <$> L.real Γ H) + doubles L.opens W (namer L Γ pubs keep F) := by
    rw [e, real, serve_map, Functor.map_map, doubles, namer, Functor.map_map, real, Functor.map_map, Functor.map_map]
    refine W.pr_le_add_of_imp _ fun r _ h => ?_
    by_cases g : Good L pubs r.1.2
    exacts [.inl ⟨h, g⟩, .inr (by simpa only [Good, not_forall, not_not, exists_prop] using g)]
  have b : W.Pr (f <$> L.real Γ H) = W.Pr ((kept keep (asker L pubs F)).via (proving Γ (only rel))) := by
    have := ask_twin L (rel := rel) (h := fun c u => (·, u) <$> proving Γ (only rel) c) (fun _ _ => rfl) (lo := lone rel (raw Γ False))
      (Rl := fun _ _ => True) (fun z _ _ _ => by simp only [proving, lone, raw, own_map, own_call]; exact .maps _ fun _ => ⟨rfl, trivial⟩)
      (fun σ _ _ _ _ => by
        simp only [proving, lone, raw]; cases only rel σ <;> simp
        exacts [.pure rfl, .maps _ fun _ => rfl]) H (w := ()) (u := ()) trivial
    rw [tw (real_twin L Γ H), Functor.map_map, lone_eq L E νX E₀ hs pins hF keep, ask, via_map]
    have := tw this
    rw [serve_still] at this
    simpa only [Functor.map_map] using this.symm
  have c : W.Pr (Prod.fst <$> (kept keep (asker L pubs F)).serve (T.host (only rel)) (T.start, [])) ≤
      W.Pr (Prod.fst <$> play L rel false 0 False (tested T) (T.start, []) (stored keep F)) := by
    have := ask_twin L (rel := rel) (h := T.host (only rel)) (fun _ _ => rfl) (lo := lone rel (tested T))
      (Rl := fun w u => w.1 = u.1 ∧ (∀ s, s ∈ w.2 ↔ s ∈ u.2.map (·.1)) ∧ ∀ x ∈ u.2, x.2 = only rel x.1) (fun z w u i => ?_) (fun σ _ w u i => ?_) H
      (w := (T.start, [])) (u := (T.start, [])) ⟨rfl, fun _ => .rfl, nofun⟩
    · have := tw this
      rw [ask, serve_map, Functor.map_map, e, play, game_map, Functor.map_map]
      simp only [Functor.map_map] at this
      rw [this, ← lone_eq L E νX E₀ hs pins hF keep]
      exact W.pr_mono_map _ fun _ _ h => h.1
    · obtain ⟨w, l₀⟩ := w; obtain ⟨_, l⟩ := u; obtain ⟨rfl, i₀, i⟩ := i
      have : ∀ x : S × Key × Key, (x.1 ∈ l₀ ∧ only rel x.1 = some x.2) ↔ (l.find? (·.1 = x.1)).any (·.2 = some x.2) := fun x => by
        simp only [i₀]
        cases e : l.find? (·.1 = x.1) with
        | none => simpa using fun b m => absurd (List.find?_eq_none.1 e _ m) (by simp)
        | some y =>
          have := List.find?_some e; have m := List.mem_of_find?_eq_some e
          simp only [decide_eq_true_eq] at this
          rw [Option.any_some, i y m, this, decide_eq_true_eq]
          exact and_iff_right (this ▸ List.mem_map_of_mem m)
      simp only [Tester.host, lone, tested, own_map, this, Bool.decide_eq_true]
      exact .maps _ fun _ => ⟨rfl, rfl, i₀, i⟩
    · obtain ⟨w, l₀⟩ := w; obtain ⟨_, l⟩ := u; obtain ⟨rfl, i₀, i⟩ := i
      simp only [Tester.host, lone, tested]
      split
      · simp only [own_map]; exact .maps _ fun _ => ⟨rfl, rfl, by simp [i₀, or_comm], List.forall_mem_append.2 ⟨i, by simp⟩⟩
      · exact .pure ⟨rfl, rfl, i₀, i⟩
  have := le_abs_self (W.Pr ((kept keep (asker L pubs F)).via (proving Γ (only rel))) -
    W.Pr (Prod.fst <$> (kept keep (asker L pubs F)).serve (T.host (only rel)) (T.start, [])))
  rw [gap]; linarith
end Vrf.Transparency.Post
