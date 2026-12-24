import Vrf.Hash.Delay.Proof.Values
import Vrf.Hash.Delay.Statement.System
import Vrf.Qrom.Counted
/-! # The honest parties of a layout as code on the calls of the family -/
noncomputable section
namespace Vrf.Hash.Delay
open Classical Common Quantum Quantum.Textbook Function Vrf.Core
variable {X Z ι κ Y I Q α β : Type} {R : Q → Type}

theorem playsAll : PlaysAll := fun _ _ _ _ _ =>
  ⟨fun A _ h => ⟨⟨Qrom.bare, fun _ => 1, fun i => after (A i) .ret⟩, ⟨Qrom.mass_bare, fun i => caps_after.2 (Law.calls_iff.1 (h i))⟩,
    fun i => Prog.Same.of_eq ((shadow_after (A i) .ret _).trans (bind_ret _)).symm⟩, fun A _ _ _ h => ⟨A, h, fun _ => Prog.Same.refl _⟩⟩
theorem own_zero {G σ : Type} {RG : G → Type} {o : Q → Bool} {a : G → Bool} {h : (x : Q) → σ → Prog G RG (R x × σ)}
    (u : ∀ x s, ¬ o x → Law.Calls a (h x s) 0) (p : Prog Q R α) (s) : Law.Own o a h p s 0 := by
  induction p generalizing s with
  | ret _ => trivial
  | draw p k ih => exact fun b _ => ih b s
  | ask x k ih =>
    unfold Law.Own; split_ifs with c
    · exact fun r => ih r s
    · exact Law.spends_of_calls (u x s c) le_rfl fun r m _ => (ih r.1 r.2).mono (Nat.zero_le _)
theorem serve_map {G σ : Type} {RG : G → Type} (h : (x : Q) → σ → Prog G RG (R x × σ)) (f : α → β) (p : Prog Q R α) (s) :
    (f <$> p).serve h s = (fun r => (f r.1, r.2)) <$> p.serve h s := Law.serve_bind p _ s

/-- Shows the listed values that K names. -/
def reveal [Nonempty Y] (K : ι → Prop) : List ι → Program (Call X ι κ) Y (ι → Y)
  | [] => pure fun _ => Classical.arbitrary Y
  | i :: l => if K i then .ask (.show i) fun y => (update · i y) <$> reveal K l else reveal K l
theorem calls_reveal [Nonempty Y] (K : ι → Prop) (l : List ι) : Law.Calls Call.asks (reveal (X := X) (κ := κ) (Y := Y) K l) 0 := by
  induction l with
  | nil => trivial
  | cons i l ih => unfold reveal; split_ifs; exacts [⟨le_rfl, fun _ => Law.calls_map.2 ih⟩, ih]
theorem serve_reveal [Nonempty Y] {h : Call X ι κ → Set ι → Program Z Y (Y × Set ι)} {v : ι → Y}
    (e : ∀ i S, h (.show i) S = pure (v i, insert i S)) (K : ι → Prop) (l : List ι) (S : Set ι) : ∃ u S',
    (reveal K l).serve h S = pure (u, S') ∧ (∀ i ∈ l, K i → u i = v i) ∧ ∀ i, i ∈ S' ↔ i ∈ S ∨ i ∈ l ∧ K i := by
  induction l generalizing S with
  | nil => exact ⟨_, S, rfl, by simp, by simp⟩
  | cons i l ih =>
    unfold reveal; split_ifs with c
    · obtain ⟨u, S', a, b, d⟩ := ih (insert i S)
      refine ⟨update u i (v i), S', ?_, fun j hj hk => ?_, fun j => ?_⟩
      · rw [Prog.serve, e]; exact (serve_map ..).trans (by rw [a]; rfl)
      · by_cases x : j = i
        · subst x; exact update_self ..
        · rw [update_of_ne x]; exact b j ((List.mem_cons.1 hj).resolve_left x) hk
      · rw [d]; by_cases x : j = i <;> simp [x, c]
    · obtain ⟨u, S', a, b, d⟩ := ih S
      refine ⟨u, S', a, fun j hj hk => b j ((List.mem_cons.1 hj).resolve_left fun x => c (x ▸ hk)) hk, fun j => ?_⟩
      rw [d]; by_cases x : j = i <;> simp [x, c]

variable {S : System X fun _ => Y} (Λ : Layout S ι) [Fintype ι] [Fintype Y] [Nonempty Y]
abbrev Hist (S : System X fun _ => Y) := List (S.Act × Bool)
def Layout.learn (l : Hist S) : Program (Call X ι S.Entry) Y (ι → Y) := reveal (Λ.F.Known (Λ.shown l)) Finset.univ.toList
def Layout.host : (c : X ⊕ S.Ask) → Hist S → Program (Call X ι S.Entry) Y (Two (fun _ => Y) S.Reply c × Hist S)
  | .inl x, l => (·, l) <$> call (.ask x)
  | .inr (.output e), l => if Λ.defined l e then (fun y => (some (Λ.out y), l)) <$> call (.tip e) else pure (none, l)
  | .inr (.act a), l => (fun u => (Λ.ans l a u, (a, Λ.agrees l a) :: l)) <$> Λ.learn ((a, Λ.agrees l a) :: l)
  | .inr (.peek p), _ => Λ.blind.elim p
def Layout.code : Code S.Pub (Two (fun _ : X => Y) S.Reply) Prop Unit (fun _ : Call X ι S.Entry => Y) Prop :=
  ⟨Hist S, fun _ => (fun u => (Λ.pub u, [])) <$> Λ.learn [], Λ.host, fun a _ => pure a⟩
theorem Layout.counted {A : S.Player Prop} {q d h : ℕ} (u : Plays Sum.isLeft q d h A) :
    Qrom.Counted Call.still Call.asks 1 q d h (Λ.code.run A ()) := by
  obtain ⟨B, c, e⟩ := u
  have := (Qrom.enters _ _ _ _ B _ 1 q d h c).2 Unit _ Prop _ Λ.code Call.still Call.asks 1 0 0 0 ()
    (fun x s hx => ?_) (Law.spends_of_calls (Law.calls_map.2 (calls_reveal ..)) le_rfl fun y m _ => own_zero (fun x s hx => ?_) ..)
    fun _ _ => trivial
  · simp only [Nat.zero_add, Nat.one_mul] at this
    exact this.same (Prog.Same.right _ fun y => Prog.Same.left (Prog.Same.serve (e y.1) _ _) _)
  · rcases x with x | x
    exacts [⟨call (.ask x), ⟨rfl, le_rfl, fun _ => trivial⟩, rfl⟩, by cases hx]
  · rcases x with x | e | a | p
    · exact absurd rfl hx
    · simp only [Layout.code, Layout.host]
      split_ifs; exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
    · exact Law.calls_map.2 (calls_reveal ..)
    · exact Λ.blind.elim p
variable {Λ} (fit : Λ.Fits) {h : Call X ι S.Entry → Set ι → Program Z Y (Y × Set ι)} {v : ι → Y}
  (e : ∀ i S, h (.show i) S = pure (v i, insert i S))
/-- The shown names give away what the history shows. -/
def Layout.Tracks (Λ : Layout S ι) (l : Hist S) (T : Set ι) : Prop := ∀ i, Λ.F.Known T i ↔ Λ.F.Known (Λ.shown l) i
include e
omit [Fintype Y] in
theorem serve_learn {l T} (t : ∀ i ∈ T, Λ.F.Known (Λ.shown l) i) : ∃ u T', (Λ.learn l).serve h T = pure (u, T') ∧
    (∀ i, Λ.F.Known (Λ.shown l) i → u i = v i) ∧ Λ.Tracks l T' := by
  obtain ⟨u, T', a, b, c⟩ := serve_reveal e (Λ.F.Known (Λ.shown l)) Finset.univ.toList T
  refine ⟨u, T', a, fun i => b i (by simp), fun i => ⟨fun k => k.mono fun j hj => ?_, fun k => .shown ((c i).2 (.inr ⟨by simp, k⟩))⟩⟩
  exact ((c j).1 hj).elim (t j) (·.2)
include fit
theorem serve_act {l T} (t : Λ.Tracks l T) (a) : ∃ T', (Λ.host (.inr (.act a)) l).serve h T =
    pure ((Λ.ans l a v, (a, Λ.agrees l a) :: l), T') ∧ Λ.Tracks ((a, Λ.agrees l a) :: l) T' := by
  obtain ⟨u, T', x, y, z⟩ := serve_learn (l := (a, Λ.agrees l a) :: l) (T := T) e fun i hi =>
    ((t i).1 (.shown hi)).mono fun j hj => .shown (fit.grows l _ hj)
  exact ⟨T', (serve_map ..).trans (by rw [x, ← fit.ans l a u v y]; rfl), z⟩
theorem serve_run : ∃ T, Λ.Tracks [] T ∧ ∀ A : S.Player Prop, (Λ.code.run A ()).serve h ∅ =
    (fun r => (r.1.1, r.2)) <$> ((A (Λ.pub v)).serve Λ.host []).serve h T := by
  obtain ⟨u, T, x, y, z⟩ := serve_learn (Λ := Λ) (l := []) (T := ∅) e fun _ hi => hi.elim
  refine ⟨T, z, fun A => ((Law.serve_bind ..).trans ?_)⟩
  rw [show (Λ.code.first ()).serve h ∅ = _ from serve_map .., x, ← fit.pub u v fun i k => y i (fit.none ▸ k)]
  exact serve_map h Prod.fst _ T
end Vrf.Hash.Delay
