import Vrf.Transparency.Proof.Teller
import Vrf.Transparency.Statement.Intruder
/-! # The distinguisher of the privacy proof plants early -/
noncomputable section
namespace Vrf.Transparency
open Classical Common Vrf.Nizk Vrf.Core Function Labelling
variable {G X U Y Key Pub Z P K S α β : Type} {R : G → Type} {V : Z → Type} {N : ℕ}

namespace Order
variable {Q Q' σ M M' W : Type} {A : Q → Type} {A' : Q' → Type} {O : Order A M} {O' : Order A' M'} {Post : α → M → Prop}
  {p : Prog Q A α} {m : M}
theorem Keeps.through {h : (x : Q) → σ → Prog Q' A' (A x × σ)} {J : M → σ → M' → Prop}
    (step : ∀ x m s m', O.ok x m → J m s m' → O'.Keeps (fun r => J (O.next x m r.1) r.2) (h x s) m') (hp : O.Keeps Post p m)
    {s m'} (j : J m s m') : O'.Keeps (fun _ _ => True) (p.serve h s) m' := by
  induction p generalizing m s m' with
  | ret a => trivial
  | draw l k ih => exact fun c => ih c (hp c) j
  | ask x k ih => exact (step x m s m' hp.1 j).bind fun r _ e => ih r.1 (hp.2 _) e
theorem Keeps.via {O' : Order A' M} {g : (x : Q) → Prog Q' A' (A x)}
    (step : ∀ x m, O.ok x m → O'.Keeps (fun r m' => m' = O.next x m r) (g x) m) (hp : O.Keeps Post p m) :
    O'.Keeps Post (p.via g) m := by
  induction p generalizing m with
  | ret a => exact hp
  | draw l k ih => exact fun c => ih c (hp c)
  | ask x k ih => exact (step x m hp.1).bind fun r _ e => e ▸ ih r (hp.2 _)
/-- Calls that the order lets pass. -/
theorem still {g : (x : Q) → Prog Q' A' (A x)} {m : M'} (h : ∀ x, O'.Keeps (fun _ m' => m' = m) (g x) m) (p : Prog Q A α) :
    O'.Keeps (fun _ m' => m' = m) (p.via g) m := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact ih
  | ask x k ih => exact (h x).bind fun r _ e => e ▸ ih r
def left (O : Order A M) (A' : Q' → Type) : Order (Two A A') M :=
  ⟨fun | .inl c, m => O.ok c m | _, _ => True, fun | .inl c, m, r => O.next c m r | .inr _, m, _ => m⟩
def tries (O : Order A M) (V : Z → Type) (S W P K : Type) : Order (Try.Reply (S := S) (P := P) A V W K) M :=
  ⟨fun | .other c, m => O.ok c m | _, _ => True, fun
    | .other c, m, r => O.next c m r | .hash _, m, _ | .simulate _, m, _ | .check .., m, _ | .guesses, m, _ => m⟩
theorem Keeps.ideal {rel : S → W → Prop} (Γ : System rel V P K) (watch : Bool) {B : Trier A V S W P K α}
    (h : (O.tries V S W P K).Keeps Post B m) : (O.left V).Keeps (fun _ _ => True) (Γ.ideal watch B) m := by
  have own {β} (p : Prog Z V β) m : (O.left V).Keeps (fun _ m' => m' = m) (own p : World A V β) m :=
    still (fun _ => by exact ⟨trivial, fun _ => rfl⟩) p
  refine h.through (J := fun m _ m' => m' = m) ?_ rfl
  rintro c m u _ ok rfl
  cases c with
  | other x => exact .map ⟨ok, fun _ => rfl⟩
  | hash z => exact own ..
  | simulate s => exact .map (own ..)
  | check s p => exact .map (own ..)
  | guesses => rfl
end Order

/-! ## The order of `Early` -/
def telling (R : G → Type) (X U Y Pub : Type) (V : Z → Type) :
    Order (Tell.Reply (X := X ⊕ U) (Hashes R (X ⊕ U) U V) Y Pub) (Prop × List ((X ⊕ U) × U)) where
  ok | .pass c, m => m.1 ∨ ∀ u, c = .inl (.inr (.inr u)) → .inr u ∈ m.2.map (·.1) ∨
        ∀ x, .inl x ∈ m.2.map (·.1) → ∃ v ≠ u, (.inl x, v) ∈ m.2
     | .pub, _ => True
     | .label x, m => ∀ u, x = .inr u → x ∈ m.2.map (·.1)
  next | .pass c, m, r => (m.1, if m.1 then m.2 else seen c r m.2) | .pub, m, _ | .label _, m, _ => (True, m.2)
theorem early_of_keeps {D : Teller R (X ⊕ U) U Y Pub V α} {Post} {T} (h : (telling R X U Y Pub V).Keeps Post D (False, T)) :
    Early D T := by
  have late (D : Teller R (X ⊕ U) U Y Pub V α) T (h : (telling R X U Y Pub V).Keeps Post D (True, T)) :
      Law.Calls (fun c => decide (∃ u, c = .label (.inr u) ∧ .inr u ∉ T.map (·.1))) D 0 := by
    induction D with
    | ret a => trivial
    | draw l k ih => exact fun b _ => ih b (h b)
    | ask c k ih =>
      have e r : (telling R X U Y Pub V).next c (True, T) r = (True, T) := by cases c <;> simp [telling]
      refine ⟨?_, fun r => by rw [Nat.zero_sub]; exact ih r (e r ▸ h.2 r)⟩
      beta_reduce; rw [decide_eq_false]; · rfl
      rintro ⟨u, rfl, n⟩; exact n (h.1 u rfl)
  induction D generalizing T with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (h b)
  | ask c k ih =>
    cases c with
    | pass c => exact ⟨h.1.resolve_left id, fun r => ih r (by have := h.2 r; rwa [show (telling ..).next (.pass c) (False, T) r = (False, seen c r T) from
        Prod.ext rfl (if_neg id)] at this)⟩
    | pub => exact late _ T h
    | label x => exact late _ T h
def outer (R : G → Type) (X U Y Pub : Type) (V : Z → Type) : Order (Outer R (X ⊕ U) U Y Pub) (Prop × List ((X ⊕ U) × U)) where
  ok | .pass c => (telling R X U Y Pub V).ok (.pass (.inl c)) | .pub => fun _ => True
     | .label x => (telling R X U Y Pub V).ok (.label x)
  next | .pass c => (telling R X U Y Pub V).next (.pass (.inl c)) | .pub => fun m _ => (True, m.2) | .label _ => fun m _ => (True, m.2)

/-! ## The same order on calls to the back -/
/-- The inputs hashed before the generation under test, and the answers that the front has seen. After `dead` the key under test
was given out, which the back never does. -/
structure Sight (X U : Type) where
  (begun dead : Prop) (dom : List (X ⊕ U)) (us : List ((X ⊕ U) × U))
def Sight.New (m : Sight X U) (x : X ⊕ U) : Prop :=
  m.begun ∨ ∀ u, x = .inr u → x ∈ m.dom ∨ ∀ y, .inl y ∈ m.dom → ∃ v ≠ u, (.inl y, v) ∈ m.us
variable (two : Bool) (t : ℕ)
def Sight.label (m : Sight X U) (j : Fin N) (l : Bool) (x : X ⊕ U) : Sight X U :=
  { m with begun := m.begun ∨ source two t j l = .oracle, dom := if source two t j l = .real ∧ ¬ m.begun then x :: m.dom else m.dom }
def Sight.hash (m : Sight X U) (x : X ⊕ U) (u : U) : Sight X U :=
  { m with dom := if m.begun then m.dom else x :: m.dom, us := if m.begun then m.us else (x, u) :: m.us }
def backing (R : G → Type) (X U Y Key Pub : Type) (V : Z → Type) (P S : Type) (N : ℕ) :
    Order (Back.Reply (X := X ⊕ U) (N := N) (S := S) (Hashes R (X ⊕ U) U V) Y Key Pub P) (Sight X U) where
  ok c m := m.dead ∨ match c with
    | .pass (.inl (.inr x)) => m.New x
    | .label j l x => (source two t j l = .real → m.New x) ∧ (source two t j l = .oracle → ∀ u, x = .inr u → x ∈ m.dom)
    | _ => True
  next
    | .pass (.inl (.inr x)), m, u => m.hash x u
    | .pub j l, m, _ => { m with begun := m.begun ∨ source two t j l = .oracle }
    | .label j l x, m, _ => m.label two t j l x
    | .key j, m, r => { m with dead := m.dead ∨ two ∧ j = t ∧ r.isSome }
    | .pass (.inl (.inl _)), m, _ | .pass (.inr _), m, _ | .prove .., m, _ => m
theorem teller_early (L : Labelling R U Y Key Pub) {rel : S → Key × Key → Prop} (Γ : System rel V P K) (read pubs test)
    {F : Front R (X ⊕ U) U Y Key Pub V P S N Prop} {Post}
    (h : (backing two t R X U Y Key Pub V P S N).Keeps Post F ⟨False, False, [], []⟩) : Early (L.teller Γ read pubs two test t F) [] := by
  refine early_of_keeps (Post := fun _ _ => True) (.map ?_)
  rw [trial_eq]
  refine Order.Keeps.via (O := (outer R X U Y Pub V).left V) ?_ (.map (.ideal Γ true (Post := fun _ _ => True)
    (Order.Keeps.bind (Post := fun _ _ => True) (.via (O := ((outer R X U Y Pub V).left _).left V) ?_ (.map (.ideal Γ false
      (h.through (J := fun m _ m' => ¬ m.dead ∧ m.begun = m'.1 ∧ m.dom = m'.2.map (·.1) ∧ m.us ⊆ m'.2) ?_
        ⟨id, rfl, rfl, fun _ => id⟩)))) fun _ _ _ => ⟨trivial, fun _ => trivial⟩)))
  · rintro ((c | _ | x) | z) m ok
    exacts [⟨ok, fun _ => rfl⟩, ⟨ok, fun _ => rfl⟩, ⟨ok, fun _ => rfl⟩, ⟨.inr nofun, fun _ => Prod.ext rfl (ite_self _)⟩]
  · rintro ((c | s) | z) m ok <;> exact ⟨ok, fun _ => rfl⟩
  rintro c ⟨b', d, dom, us⟩ s ⟨b, T⟩ ok ⟨live, e₁, e₂, sub⟩
  dsimp only at live e₁ e₂ sub; subst b' dom
  replace ok := ok.resolve_left live
  have und {β} (p : Prog G R β) : (((outer R X U Y Pub V).left fun _ : S => Option P).tries V S (Key × Key) P K).Keeps
      (fun _ m' => m' = (b, T)) (under p) (b, T) :=
    Order.still (fun _ => by exact ⟨.inr nofun, fun _ => Prod.ext rfl (ite_self _)⟩) p
  have new {x} (n : Sight.New ⟨b, d, T.map (·.1), us⟩ x) : (outer R X U Y Pub V).ok (.pass (.inr x)) (b, T) :=
    n.imp_right fun n u e => by
      cases e; exact (n u rfl).imp_right fun n y hy => (n y hy).imp fun _ => .imp_right fun h => sub h
  have more x u : (if b then T.map (·.1) else x :: T.map (·.1)) = (if b then T else (x, u) :: T).map (·.1) ∧
      (if b then us else (x, u) :: us) ⊆ (if b then T else (x, u) :: T) ∧ us ⊆ (if b then T else (x, u) :: T) := by
    split; exacts [⟨rfl, sub, sub⟩, ⟨rfl, List.cons_subset_cons _ sub, fun _ h => .tail _ (sub h)⟩]
  rcases c with (((c | x) | z) | ⟨j, l⟩ | ⟨j, l, x⟩ | j | ⟨σ, j, j', l⟩) <;> simp only [back]
  · exact .map ((und (call c)).mono fun _ _ h => h ▸ ⟨live, rfl, rfl, sub⟩)
  · exact .map ⟨new ok, fun u => ⟨live, rfl, (more x u).1, (more x u).2.1⟩⟩
  · exact .map ⟨trivial, fun _ => ⟨live, rfl, rfl, sub⟩⟩
  · split <;> rename_i e
    iterate 2 exact Order.Keeps.bind (Post := fun _ m' => m' = (b, T)) (.map (und _)) fun _ _ h => h ▸ ⟨live, by simp [backing, e], rfl, sub⟩
    exact ⟨trivial, fun _ => ⟨live, eq_true (.inr e), rfl, sub⟩⟩
  · split <;> rename_i e
    · refine (und _).bind fun _ _ h => h ▸ ⟨new (ok.1 e), fun u => ⟨live, propext (or_iff_left (by simp [e])), ?_, (more x u).2.2⟩⟩
      exact .trans (by by_cases b <;> simp [backing, Sight.label, *]) (more x u).1
    · refine (und _).bind fun _ _ h => h ▸ .map ?_
      unfold Labelling.draw; split
      · exact ⟨live, by simpa [backing, e, Sight.label] using sub⟩
      · exact fun _ => ⟨live, by simpa [backing, e, Sight.label] using sub⟩
    · exact ⟨ok.2 e, fun _ => ⟨live, eq_true (.inr e), if_neg (by simp [e]), sub⟩⟩
  · exact ⟨fun h => h.elim live fun h => by simp [h.1, h.2.1] at h, rfl, rfl, sub⟩
  · refine .map ?_
    split; · exact ⟨trivial, fun _ => ⟨live, rfl, rfl, sub⟩⟩
    split; · exact ⟨trivial, fun _ => ⟨live, rfl, rfl, sub⟩⟩
    split
    · exact (Order.still (fun _ => by exact ⟨trivial, fun _ => rfl⟩) _).mono fun _ _ h => h ▸ ⟨live, rfl, rfl, sub⟩
    · exact ⟨live, rfl, rfl, sub⟩

/-! ## The gate and the front keep to it -/
theorem dead_keeps (p : Front R (X ⊕ U) U Y Key Pub V P S N α) {m : Sight X U} (h : m.dead) :
    (backing two t R X U Y Key Pub V P S N).Keeps (fun _ m' => m'.dead) p m := by
  induction p generalizing m with
  | ret a => exact h
  | draw l k ih => exact fun c => ih c h
  | ask c k ih =>
    refine ⟨.inl h, fun r => ih r ?_⟩
    rcases c with (((c | x) | z) | _ | _ | _ | _) <;> first | exact h | exact .inl h
/-- The label of `x` may be asked for in this generation. -/
def Sight.Good (m : Sight X U) (k : Books (X ⊕ U) Y Pub N) (x : X ⊕ U) : Prop :=
  x ∈ m.dom ∨ x.isLeft ∧ (k.first ≠ none ∨ m.begun) ∨ m.begun ∧ t < k.gen
structure Sight.Fits (m : Sight X U) (g : Watch U) (k : Books (X ⊕ U) Y Pub N) : Prop where
  gen : g.gen = k.gen
  late : k.late → k.first ≠ none
  first : ∀ a ∈ k.first, a ≤ k.gen
  held : g.held → k.first = none ∧ k.gen ∈ k.stolen ∧ source two t k.gen k.late = .real
  now : source two t k.gen k.late = .oracle → m.begun
  begun : m.begun → t < k.gen ∨ source two t k.gen k.late = .oracle
  known : k.first = none → ∀ y, .inl y ∈ m.dom → ∃ v ∈ g.known, (.inl y, v) ∈ m.us
  entries : ∀ x ∈ k.entries.map (·.1), m.Good t k x
variable {two t} {m : Sight X U} {g : Watch U} {k : Books (X ⊕ U) Y Pub N}
theorem Sight.Good.hash {x} (h : m.Good t k x) (y u) : (m.hash y u).Good t k x :=
  h.imp_left fun h => by simp only [Sight.hash]; split <;> simp [h]
theorem Sight.Good.label {x} (h : m.Good t k x) (j : Fin N) (l y) : (m.label two t j l y).Good t k x :=
  h.imp (fun h => by simp only [Sight.label]; split <;> simp [h]) (.imp (.imp_right (.imp_right .inl)) (.imp_left .inl))
namespace Sight.Fits
variable (i : m.Fits two t g k)
include i
theorem more {l : List U} (h : g.known ⊆ l) : m.Fits two t { g with known := l } k :=
  { i with known := fun f y hy => (i.known f y hy).imp fun _ => .imp_left fun a => h a }
theorem hash (y : X) (u : U) (h : u ∈ g.known ∨ m.Good t k (.inl y)) :
    (m.hash (.inl y) u).Fits two t g k ∧ (m.hash (.inl y) u).Good t k (.inl y) := by
  refine ⟨{ i with known := fun f z hz => ?_, entries := fun x hx => (i.entries x hx).hash .. }, ?_⟩ <;> by_cases b : m.begun <;>
    simp only [Sight.hash, Sight.Good, b, if_true, if_false, List.mem_cons] at *
  · exact i.known f z hz
  · have old z hz := (i.known f z hz).imp fun v (h : _ ∧ _) => And.intro h.1 (Or.inr (a := ((.inl z, v) : (X ⊕ U) × U) = (.inl y, u)) h.2)
    rcases hz with e | hz
    · cases e; exact h.elim (fun h => ⟨u, h, .inl rfl⟩) fun h => old _ (by simpa [f] using h)
    · exact old z hz
  · simp
  · simp
theorem label {x : X ⊕ U} (h : m.Good t k x ∨ ∃ u, x = .inr u ∧ g.held ∧ u ∉ g.known) :
    (backing two t R X U Y Key Pub V P S N).ok (.label k.gen k.late x) m ∧
      (m.label two t k.gen k.late x).Fits two t g k ∧ (m.label two t k.gen k.late x).Good t k x := by
  refine ⟨.inr ⟨fun e => or_iff_not_imp_left.2 fun b u e => ?_, fun o u e => ?_⟩,
    { i with now := .inr, begun := fun b => b.elim i.begun .inr, known := fun f y hy => i.known f y ?_,
             entries := fun x hx => (i.entries x hx).label .. }, h.elim (·.label ..) fun ⟨u, e, hh, _⟩ => ?_⟩
  · subst e
    refine h.imp (fun h => by simpa [Sight.Good, b] using h) fun ⟨_, e, hh, n⟩ y hy => ?_
    cases e; exact (i.known (i.held hh).1 y hy).imp fun v h => ⟨fun e => n (e ▸ h.1), h.2⟩
  · subst e
    rcases h with h | ⟨_, -, hh, -⟩
    · simpa [Sight.Good, oracle_eq o] using h
    · cases o.symm.trans (i.held hh).2.2
  · simp only [Sight.label] at hy; split at hy
    swap; · exact hy
    rcases List.mem_cons.1 hy with rfl | hy
    · simpa [Sight.Good, f, ‹_ ∧ _›.2] using h
    · exact hy
  · have r := (i.held hh).2.2
    by_cases b : m.begun
    · exact .inr (.inr ⟨.inl b, (i.begun b).resolve_right (by simp [r])⟩)
    · exact .inl (by simp [Sight.label, r, b])
theorem add {x} (h : m.Good t k x) (y : Y) : m.Fits two t g { k with entries := k.entries ++ [(x, y)] } :=
  { i with entries := List.map_append ▸ List.forall_mem_append.2 ⟨i.entries, List.forall_mem_singleton.2 h⟩ }
end Sight.Fits

variable (two t) (cut : List (Y × Y) → List (List (Y × Y))) (b : Bool)
theorem gate_keeps (c : Call ((G ⊕ X) ⊕ Z) X N ⊕ U) (i : m.Fits two t g k) :
    (backing two t R X U Y Key Pub V P _ N).Keeps (fun r m' => m'.dead ∨ m'.Fits two t r.1.2 r.2)
      ((gate True c g).serve (front cut b) k) m := by
  have insert {m g} (i : m.Fits two t g k) {x} (h : m.Good t k x ∨ ∃ u, x = .inr u ∧ g.held ∧ u ∉ g.known) :
      (backing two t R X U Y Key Pub V P _ N).Keeps (fun r m' => m'.dead ∨ m'.Fits two t g r.2) (front cut b (.insert x) k) m := by
    rw [front]; split
    · exact .inr i
    · have := i.label (R := R) (Key := Key) (V := V) (P := P) (S := Says U Y Pub) h
      exact ⟨this.1, fun y => .inr (this.2.1.add this.2.2 y)⟩
  rcases c with (((c | x) | z) | x | xs | _ | j | ⟨x₀, x₁⟩) | u <;> simp only [gate, serve_map, serve_seq, serve_call]
  · exact ⟨.inr trivial, fun _ => .inr i⟩
  · exact ⟨.inr (.inr nofun), fun u => .inr ((i.more (List.subset_cons_self ..)).hash x u (.inl List.mem_cons_self)).1⟩
  · exact ⟨.inr trivial, fun _ => .inr i⟩
  · refine ⟨.inr (.inr nofun), fun u => ?_⟩
    have := (i.more (List.subset_cons_self u _)).hash x u (.inl List.mem_cons_self)
    exact .map (insert this.1 (.inl this.2))
  · have hashes (xs : List X) {m} {g : Watch U} (i : m.Fits two t g k) : (backing two t R X U Y Key Pub V P _ N).Keeps
        (fun (r : List U × _) m' => r.2 = k ∧ m'.Fits two t { g with known := r.1 ++ g.known } k ∧ (∀ x, m.Good t k x → m'.Good t k x) ∧
          ∀ x ∈ xs, m'.Good t k (.inl x))
        (Prog.serve (front cut b) (xs.mapM fun x => call (Call.pass (Sum.inl (Sum.inr (Sum.inl x))))) k) m := by
      induction xs generalizing m g with
      | nil => exact ⟨rfl, i, fun _ => id, nofun⟩
      | cons x xs ih =>
        simp only [List.mapM_cons, serve_seq, serve_call]
        refine ⟨.inr (.inr nofun), fun u => ?_⟩
        have := (i.more (List.subset_cons_self u _)).hash x u (.inl List.mem_cons_self)
        exact (ih this.1).bind fun r m' e => ⟨e.1, e.2.1.more (by simp), fun x h => e.2.2.1 x (h.hash ..),
          List.forall_mem_cons.2 ⟨e.2.2.1 _ this.2, e.2.2.2⟩⟩
    refine (hashes xs i).bind fun r m e => .map ?_
    rw [e.1, front]; split
    · exact .inr e.2.1
    refine (Order.Keeps.mapM (J := fun m => m.Fits two t { g with known := r.1 ++ g.known } k ∧ ∀ x ∈ xs, m.Good t k (.inl x))
      (D := fun _ _ _ => True) (le := fun _ _ => True) (by simp) (by simp) (by simp) _ (fun x hx m j => ?_) ⟨e.2.1, e.2.2.2⟩).bind
      fun l m j => ⟨.inr trivial, fun _ => .inr { j.1.1 with }⟩
    obtain ⟨x, hx', rfl⟩ := List.mem_map.1 hx
    refine ⟨.inr (.inr nofun), fun u => ?_⟩
    have a := j.1.hash x u (.inr (j.2 x hx'))
    have c := a.1.label (R := R) (Key := Key) (V := V) (P := P) (S := Says U Y Pub) (.inl a.2)
    exact ⟨c.1, fun _ => ⟨⟨c.2.1, fun x hx => ((j.2 x hx).hash ..).label ..⟩, trivial, trivial⟩⟩
  · refine .map ?_
    rw [front]; split
    swap; · exact .inr i
    rename_i h
    refine ⟨.inr trivial, fun p => ?_⟩
    let k' : Books (X ⊕ U) Y Pub N := { k with gen := ⟨_, h⟩, late := k.first.isSome, pub := p, looked := [] }
    let g' : Watch U := { g with gen := g.gen + 1, held := False }
    have i' : Sight.Fits two t { m with begun := m.begun ∨ source two t k'.gen k'.late = .oracle } g' k' :=
      ⟨congrArg (· + 1) i.gen, fun h => Option.isSome_iff_ne_none.1 h, fun a ha => (i.first a ha).trans (Nat.le_succ _), nofun, .inr,
        .imp_left fun b => (i.begun b).elim Nat.lt_succ_of_lt fun o => Nat.lt_succ_of_le (oracle_eq o).ge, i.known,
        fun x hx => (i.entries x hx).imp_right (.imp (.imp_right (.imp_right .inl)) (.imp .inl Nat.lt_succ_of_lt))⟩
    refine (Order.Keeps.mapM (J := fun m => m.Fits two t g' k') (D := fun (e : (X ⊕ U) × Y) (r : (X ⊕ U) × Y × Y) _ => r.1 = e.1)
      (le := fun _ _ => True) (by simp) (by simp) (by simp) _ (fun e he m j => ?_) i').bind fun l m e => ?_
    · have := j.label (R := R) (Key := Key) (V := V) (P := P) (S := Says U Y Pub) (.inl (j.entries _ (List.mem_map_of_mem he)))
      exact ⟨this.1, fun _ => ⟨this.2.1, trivial, rfl⟩⟩
    refine (Order.Keeps.mapM (J := fun m => m.Fits two t g' k') (D := fun _ _ _ => True) (le := fun _ _ => True) (by simp) (by simp)
      (by simp) _ (fun _ _ m j => by exact ⟨.inr trivial, fun _ => ⟨j, trivial, trivial⟩⟩) e.1).bind fun _ m j => .inr { j.1 with entries := ?_ }
    simp only [List.map_map, List.mem_map]
    rintro _ ⟨r, hr, rfl⟩
    obtain ⟨a, ha, e⟩ := forall₂_right e.2.2 r hr
    exact j.1.entries _ (List.mem_map.2 ⟨a, ha, e.symm⟩)
  · refine .map ?_
    rw [front]; split
    swap; · exact .inr { i with held := fun h => i.held (by simpa using h) }
    rename_i h
    refine ⟨.inr trivial, fun r => or_iff_not_imp_left.2 fun live => { i with held := ?_ }⟩
    rintro (hh | ⟨e, s⟩)
    · exact (i.held hh).imp_right (.imp_left (.tail _))
    obtain rfl : j = k.gen := Fin.ext (e.trans i.gen)
    have f : k.first = none := Option.eq_none_iff_forall_not_mem.2 fun a ha => (h.2 a ha).not_ge (i.first a ha)
    have l : k.late = false := by simpa [f] using i.late
    refine ⟨f, .head _, ?_⟩
    have : ¬ (two ∧ k.gen.val = t) := fun n => live (.inr ⟨n.1, n.2, s⟩)
    cases two <;> simp_all [source]
  · refine .map ?_
    rw [front]; split
    · exact .inr i
    rename_i n
    let k' : Books (X ⊕ U) Y Pub N := { k with barred := .inl x₀ :: .inl x₁ :: k.barred, first := k.first.or (some k.gen) }
    have f : k'.first ≠ none := by simp [k']
    have i' : m.Fits two t g k' := { i with
      late := fun _ => f, first := fun a ha => by cases e : k.first <;> simp [k', e] at ha <;> simp [← ha, k', i.first, e]
      held := fun h => absurd (.inl (i.held h).2.1) n, known := (absurd · f)
      entries := fun x hx => (i.entries x hx).imp_right (.imp_left fun h => ⟨h.1, .inl f⟩) }
    have := i'.label (R := R) (Key := Key) (V := V) (P := P) (S := Says U Y Pub) (x := if b then .inl x₁ else .inl x₀)
      (.inl (.inr (.inl ⟨by cases b <;> rfl, .inl f⟩)))
    exact ⟨this.1, fun y => .inr (this.2.1.add this.2.2 y)⟩
  · split
    · rename_i h; rw [serve_map, serve_call]; exact .map (insert i (.inr ⟨u, rfl, h.1 trivial, h.2⟩))
    · exact .inr i
theorem gated_keeps [NeZero N] (A : Intruder R X U Y Key Pub V P N) :
    (backing two t R X U Y Key Pub V P _ N).Keeps (fun _ _ => True) (run cut b (A.gated True)) ⟨False, False, [], []⟩ := by
  refine ⟨.inr trivial, fun p => ?_⟩
  simp only [Intruder.gated, serve_map, serve_serve_pair]
  refine .map (.map (.map ((Order.Keeps.serve (J := fun s m => m.dead ∨ m.Fits two t s.1 s.2) (fun c s m j => .map ?_) A
    (.inr ⟨rfl, nofun, nofun, nofun, .inr, fun h => .inr (h.resolve_left id), nofun, nofun⟩)).mono fun _ _ _ => trivial)))
  exact j.elim (fun d => (dead_keeps two t _ d).mono fun _ _ => .inl) (gate_keeps two t cut b c)
end Vrf.Transparency
