import Vrf.Symmetric.Many.Proof.OuterSteps
/-! # The outer hash for many owners -/
noncomputable section
namespace Vrf.Symmetric.Many
open Classical Vrf.Core Function Vrf.Math
open Common hiding right
open Nizk (World own Asker Ask)
open scoped ENNReal
variable {G Z W P K Y α : Type} {RG : G → Type} {V : Z → Type} (F : Frame RG V W K) {N : ℕ} {rel : F.St → W → Prop}
  (Γ : Nizk.System rel V P K) (g : (c : G ⊕ Z) → Two RG V c) (μ : PMF Y) (pk : Fin N → F.PK) (k : Fin N → F.Key)

/-- The value at x was guessed before x was proved. -/
def Hit (l : (proving F N Γ).guessing.Log) (x : Seat F N) : Prop :=
  ∃ l', ⟨.act (.inr (x, v F g pk k x)), ()⟩ :: l' <:+ l ∧ ∀ r, ⟨.act (.inl x), r⟩ ∉ l'
variable {F Γ g pk k} in
theorem Hit.mono {l l' x} (h : Hit F Γ g pk k l x) (s : l <:+ l') : Hit F Γ g pk k l' x := h.imp fun _ h => ⟨h.1.trans s, h.2⟩
variable {F Γ g pk k} in
theorem Hit.cons {l x} (h : Hit F Γ g pk k l x) (c) : Hit F Γ g pk k (c :: l) x := h.imp fun _ h => ⟨h.1.trans (List.suffix_cons ..), h.2⟩
def Dead (s : Test F Γ N (Y := Y)) : Prop := ∃ l C D T, s = at' F Γ pk k l C D T ∧ ∃ e ∈ C, ¬ System.Fresh l e
def Sure (s : Spy F Γ N (Y := Y)) : Prop := ∃ c m l T, s = by' F Γ pk k c m l T ∧ (¬ Injective pk ∨ ∃ x ∈ c, Hit F Γ g pk k l x)
structure Inv (l : (users F N Γ Y).Log) (C : Set (Seat F N)) (D : Seat F N → Option Y) (T₁ T₂ : F.Tab Y)
    (c : List (Seat F N)) (m : Seat F N → Option Y) (l₃ : (proving F N Γ).guessing.Log) (T₃ : F.Tab Y) : Prop where
  (inj : Injective pk) (mem : ∀ x, x ∈ C ↔ x ∈ c) (drawn : ∀ x, D x = m x) (none : ∀ x ∉ c, m x = none)
  same : ∀ z, (∀ x ∈ c, z ≠ pt F g pk k x) → T₂ z = T₁ z ∧ T₃ z = T₁ z
  kept : ∀ x ∈ c, ∃ y, m x = some y ∧ T₁ (pt F g pk k x) = some y
  read : ∀ x ∉ c, T₁ (pt F g pk k x) ≠ .none → Hit F Γ g pk k l₃ x ∨ ¬ System.Fresh l x
  fresh : ∀ x, System.Fresh l x → ∀ r, ⟨.act (.inl x), r⟩ ∉ l₃
def Rel (s t : Test F Γ N (Y := Y)) (u : Spy F Γ N (Y := Y)) : Prop := ∃ l C D₀ D T₁ T₂ c m l₃ T₃,
  s = at' F Γ pk k l C D₀ T₁ ∧ t = at' F Γ pk k l C D T₂ ∧ u = by' F Γ pk k c m l₃ T₃ ∧ Inv F Γ g pk k l C D T₁ T₂ c m l₃ T₃
theorem pt_inj (j : Injective pk) {x x'} (h : pt F g pk k x = pt F g pk k x') : x = x' :=
  Prod.ext (j (congrArg (·.1.1) h)) (congrArg (·.1.2) h)
theorem fresh_cons {l : (users F N Γ Y).Log} {c e} (h : System.Fresh (c :: l) e) : System.Fresh l e := by
  rcases c with ⟨_ | _ | p, r⟩
  exacts [Qrom.Normal.fresh_note (c := .output _) h, Qrom.Normal.fresh_note (c := .act _) h, p.elim]
theorem proved {l : (users F N Γ Y).Log} {x : Seat F N} {r} : ¬ System.Fresh (⟨.act (UserAct.prove x.1 x.2 ()), r⟩ :: l) x := fun h =>
  h.1 ⟨_, List.suffix_rfl, .inr ⟨x.2, (), List.mem_cons.2 (.inl (by simp)), .inl rfl⟩⟩
theorem shown_out {l : (users F N Γ Y).Log} {x r} : ¬ System.Fresh (⟨.output x, r⟩ :: l) x := fun h => h.2 r List.mem_cons_self
/-- The seven kinds of calls. -/
theorem calls {A : _ → Prop} (h₁ : ∀ c, A (.inl (.inl c))) (h₂ : ∀ z, A (.inl (.inr z))) (h₃ : ∀ x, A (.inr (.inl (.output x))))
    (h₄ : ∀ x : Seat F N, A (.inr (.inl (.act (.prove x.1 x.2 ()))))) (h₅ : ∀ i, A (.inr (.inl (.act (.corrupt i))))) (h₆ : ∀ x, A (.inr (.inr x)))
    (c : ((G ⊕ Z) ⊕ (F.PK × F.In) × F.Val) ⊕ (users F N Γ Y).Ask ⊕ (users F N Γ Y).Entry) : A c := by
  rcases c with (c | z) | (x | (⟨i, x, _⟩ | i) | p) | x
  exacts [h₁ c, h₂ z, h₃ x, h₄ (i, x), h₅ i, p.elim, h₆ x]
theorem dead_stays (c s) (h : Dead F Γ pk k s) : ∀ r ∈ (test F Γ g μ true c s).support, Dead F Γ pk k r.2 := by
  obtain ⟨l, C, D, T, rfl, e, m, n⟩ := h
  have z {A : Prop} (a : A) : ind (¬ A) ≤ 0 := (ind_neg (not_not.2 a)).le
  refine Frame.stays (calls F Γ (A := fun c => mean (test F Γ g μ true c _) (fun r => ind (¬ Dead F Γ pk k r.2)) ≤ 0) ?_ ?_ ?_ ?_ ?_ ?_ c)
  · intro c; rw [test_oracle]; exact z ⟨_, _, _, _, rfl, e, m, n⟩
  · intro c; rw [test_hash]; exact mean_le _ fun _ _ => z ⟨_, _, _, _, rfl, e, m, n⟩
  · intro c; rw [test_output]; exact mean_le _ fun _ _ => z ⟨_, _, _, _, rfl, e, m, mt (fresh_cons F Γ) n⟩
  · intro c; rw [test_prove]; exact mean_le _ fun _ _ => z ⟨_, _, _, _, rfl, e, m, mt (fresh_cons F Γ) n⟩
  · intro c; rw [test_corrupt]; exact z ⟨_, _, _, _, rfl, e, m, mt (fresh_cons F Γ) n⟩
  · intro c; rw [test_true]; exact mean_le _ fun _ _ => z ⟨_, _, _, _, rfl, e, .inr m, n⟩
theorem sure_stays (c s) (h : Sure F Γ g pk k s) : ∀ r ∈ (spied F Γ g μ c s).support, Sure F Γ g pk k r.2 := by
  obtain ⟨d, m, l, T, rfl, n⟩ := h
  have z {A : Prop} (a : A) : ind (¬ A) ≤ 0 := (ind_neg (not_not.2 a)).le
  refine Frame.stays (calls F Γ (A := fun c => mean (spied F Γ g μ c _) (fun r => ind (¬ Sure F Γ g pk k r.2)) ≤ 0) ?_ ?_ ?_ ?_ ?_ ?_ c)
  · intro c; rw [spied_oracle]; exact z ⟨_, _, _, _, rfl, n⟩
  · intro c; rw [spied_hash]; exact mean_le _ fun _ _ => z ⟨_, _, _, _, rfl, n.imp_right fun ⟨x, hx, n⟩ => ⟨x, hx, n.mono (tips_suffix ..)⟩⟩
  · intro c; rw [spied_output]; exact mean_le _ fun _ _ => mean_le _ fun _ _ => z ⟨_, _, _, _, rfl, n.imp_right fun ⟨x, hx, n⟩ => ⟨x, hx, n.cons _⟩⟩
  · intro c; rw [spied_prove]; exact mean_le _ fun _ _ => z ⟨_, _, _, _, rfl, n.imp_right fun ⟨x, hx, n⟩ => ⟨x, hx, n.cons _⟩⟩
  · intro c; rw [spied_corrupt]; exact z ⟨_, _, _, _, rfl, n⟩
  · intro c; rw [spied_challenge]; exact mean_le _ fun _ _ => z ⟨_, _, _, _, rfl, n.imp_right fun ⟨x, hx, n⟩ => ⟨x, .tail _ hx, n⟩⟩
variable {F Γ g pk k} {l : (users F N Γ Y).Log} {C D T₁ T₂ c m l₃ T₃} (i : Inv F Γ g pk k l C D T₁ T₂ c m l₃ T₃)
include i
/-- The logs grow. -/
theorem Inv.grow {l' l₃'} (h : ∀ e, System.Fresh l' e → System.Fresh l e) (h₃ : ∀ x, Hit F Γ g pk k l₃ x → Hit F Γ g pk k l₃' x)
    (f : ∀ x, System.Fresh l' x → ∀ r, ⟨.act (.inl x), r⟩ ∈ l₃' → ⟨.act (.inl x), r⟩ ∈ l₃) : Inv F Γ g pk k l' C D T₁ T₂ c m l₃' T₃ :=
  { i with read := fun x n t => (i.read x n t).imp (h₃ x) (mt (h _)), fresh := fun x a r b => i.fresh x (h _ a) r (f x a r b) }
/-- A point outside the challenges is read in all three tables. -/
theorem Inv.look {z y} (n : ∀ x ∈ c, z ≠ pt F g pk k x) (h : ∀ x, z = pt F g pk k x → Hit F Γ g pk k l₃ x ∨ ¬ System.Fresh l x) :
    Inv F Γ g pk k l C D (update T₁ z (some y)) (update T₂ z (some y)) c m l₃ (update T₃ z (some y)) :=
  { i with
    same := fun z' n' => by by_cases e : z' = z <;> simp [e, update_apply, i.same z' n']
    kept := fun x hx => by rw [update_of_ne (n x hx).symm]; exact i.kept x hx
    read := fun x hx t => by
      by_cases e : pt F g pk k x = z
      exacts [h x e.symm, i.read x hx (by rwa [update_of_ne e] at t)] }
/-- A challenge. -/
theorem Inv.ask {x y y'} (h : x ∈ c → m x = some y) : Inv F Γ g pk k l (insert x C) (update D x (some y))
    (update T₁ (pt F g pk k x) (some y)) (update T₂ (pt F g pk k x) (some y')) (x :: c) (update m x (some y)) l₃ T₃ where
  inj := i.inj
  mem x' := by simp [i.mem]
  drawn x' := by by_cases e : x' = x <;> simp [e, update_apply, i.drawn]
  none x' n := by rw [List.mem_cons, not_or] at n; rw [update_of_ne n.1]; exact i.none x' n.2
  same z n := by
    rw [update_of_ne (n x (.head _)), update_of_ne (n x (.head _))]; exact i.same z fun x' h => n x' (.tail _ h)
  kept x' hx := by
    by_cases e : x' = x
    · subst e; exact ⟨y, update_self .., update_self ..⟩
    · rw [update_of_ne e, update_of_ne (mt (pt_inj F g pk k i.inj) e)]; exact i.kept x' ((List.mem_cons.1 hx).resolve_left e)
  read x' n t := by
    rw [List.mem_cons, not_or] at n; rw [update_of_ne (mt (pt_inj F g pk k i.inj) n.1)] at t; exact i.read x' n.2 t
  fresh := i.fresh
omit i
variable (F Γ g pk k)
theorem step (c s t u) (h : Rel F Γ g pk k s t u) (φ₁ φ₂ φ₃ : _ → ℝ≥0∞)
    (H : ∀ r s' t' u', Rel F Γ g pk k s' t' u' → φ₁ (r, s') ≤ φ₂ (r, t') + φ₃ (r, u')) (dead : ∀ r s', Dead F Γ pk k s' → φ₁ (r, s') = 0)
    (sure : ∀ r u', Sure F Γ g pk k u' → 1 ≤ φ₃ (r, u')) (le : ∀ y, φ₁ y ≤ 1) :
    mean (test F Γ g μ true c s) φ₁ ≤ mean (test F Γ g μ false c t) φ₂ + mean (spied F Γ g μ c u) φ₃ := by
  obtain ⟨l, C, D₀, D, T₁, T₂, d, m, l₃, T₃, rfl, rfl, rfl, i⟩ := h
  have zero {β : Type} {p : PMF β} {f : β → ℝ≥0∞} {a} (z : ∀ b, f b = 0) : mean p f ≤ a := mean_le _ fun b _ => (z b).le.trans zero_le
  revert c
  refine calls F Γ ?_ ?_ ?_ ?_ ?_ ?_
  · intro c φ₁ φ₂ φ₃ H _ _ _; rw [test_oracle, test_oracle, spied_oracle]; exact H _ _ _ _ ⟨_, _, _, _, _, _, _, _, _, _, rfl, rfl, rfl, i⟩
  · intro z φ₁ φ₂ φ₃ H dead sure le; rw [test_hash, test_hash, spied_hash]
    have hit (x) (e : z = pt F g pk k x) : Hit F Γ g pk k (tipped F Γ pk z l₃) x ∨
        ¬ System.Fresh l x := by
      subst e; rw [tipped, tips, show holder pk (pt F g pk k x).1.1 = _ from holder_self i.inj x.1]
      exact or_iff_not_imp_right.2 fun f => ⟨l₃, List.suffix_rfl, i.fresh x (not_not.1 f)⟩
    by_cases n : ∀ x ∈ d, z ≠ pt F g pk k x
    · have j := i.grow (l₃' := tipped F Γ pk z l₃) (fun _ => id)
        (fun x h => h.mono (tips_suffix ..)) fun x _ r h => mem_tips h (by simp)
      rw [Frame.look, Frame.look, Frame.look, (i.same z n).1, (i.same z n).2]
      exact mean_le_add fun y _ => H _ _ _ _ ⟨_, _, _, _, _, _, _, _, _, _, rfl, rfl, rfl, j.look n hit⟩
    · push Not at n; obtain ⟨x, hx, e⟩ := n
      rcases hit x e with h | h
      · exact (mean_le_one fun _ => le _).trans (le_add_left (one_le_mean fun _ _ => sure _ _ ⟨_, _, _, _, rfl, .inr ⟨x, hx, h⟩⟩))
      · exact zero fun _ => dead _ _ ⟨_, _, _, _, rfl, _, (i.mem x).2 hx, h⟩
  · intro x φ₁ φ₂ φ₃ H dead sure le; rw [test_output, test_output, spied_output]
    by_cases hx : x ∈ d
    · exact zero fun _ => dead _ _ ⟨_, _, _, _, rfl, _, (i.mem x).2 hx, shown_out F Γ⟩
    have n : ∀ x' ∈ d, pt F g pk k x ≠ pt F g pk k x' := fun x' h e => hx (pt_inj F g pk k i.inj e ▸ h)
    rw [← mean_const (proofs F Γ g pk k x) (F.look μ T₁ _ _), ← mean_const (proofs F Γ g pk k x) (F.look μ T₂ _ _)]
    refine mean_le_add fun π _ => ?_
    rw [Frame.look, Frame.look, Frame.look, (i.same _ n).1, (i.same _ n).2]
    refine mean_le_add fun y _ => H _ _ _ _ ⟨_, _, _, _, _, _, _, _, _, _, rfl, rfl, rfl, Inv.look (i.grow (fun _ => fresh_cons F Γ)
      (fun _ h => h.cons _) fun x' f r h => ?_) n fun x' e => .inr (pt_inj F g pk k i.inj e ▸ shown_out F Γ)⟩
    refine (List.mem_cons.1 h).resolve_left fun e => ?_
    cases e; exact shown_out F Γ f
  · intro x φ₁ φ₂ φ₃ H _ _ _; rw [test_prove, test_prove, spied_prove]
    refine mean_le_add fun π _ => H _ _ _ _ ⟨_, _, _, _, _, _, _, _, _, _, rfl, rfl, rfl, i.grow (fun _ => fresh_cons F Γ)
      (fun _ h => h.cons _) fun x' f r h => (List.mem_cons.1 h).resolve_left fun e => ?_⟩
    cases e; exact proved F Γ f
  · intro c φ₁ φ₂ φ₃ H _ _ _; rw [test_corrupt, test_corrupt, spied_corrupt]
    exact H _ _ _ _ ⟨_, _, _, _, _, _, _, _, _, _, rfl, rfl, rfl, i.grow (fun _ => fresh_cons F Γ) (fun _ => id) fun _ _ _ => id⟩
  intro x φ₁ φ₂ φ₃ H dead sure le; rw [test_true, test_false, spied_challenge, i.drawn]
  by_cases e : T₁ (pt F g pk k x) = m x ∧ (x ∈ d → m x ≠ none)
  · rw [Frame.look, Frame.look, e.1, mean_comm]
    refine mean_le_add fun y hy => ?_
    rw [← mean_const ((T₂ (pt F g pk k x)).elim μ .pure) (φ₁ _), ← mean_const ((T₂ (pt F g pk k x)).elim μ .pure) (φ₃ _)]
    refine mean_le_add fun y' _ => H _ _ _ _ ⟨_, _, _, _, _, _, _, _, _, _, rfl, rfl, rfl, i.ask fun h => ?_⟩
    obtain ⟨y₀, e₀⟩ := Option.ne_none_iff_exists'.1 (e.2 h)
    rw [e₀] at hy ⊢; exact congrArg _ ((PMF.mem_support_pure_iff ..).1 hy).symm
  have hx : x ∉ d := fun h => by obtain ⟨y, a, b⟩ := i.kept x h; exact e ⟨b.trans a.symm, fun _ => by simp [a]⟩
  rcases i.read x hx fun h => e ⟨h.trans (i.none x hx).symm, (absurd · hx)⟩ with h | h
  · exact (mean_le_one fun _ => le _).trans (le_add_left (one_le_mean fun _ _ => sure _ _ ⟨_, _, _, _, rfl, .inr ⟨x, .head _, h⟩⟩))
  · exact zero fun _ => dead _ _ ⟨_, _, _, _, rfl, _, .inl rfl, h⟩

variable (A : (users F N Γ Y).Tester)
def Won (r : Prop × Test F Γ N (Y := Y)) : Prop := r.1 ∧ ∀ e ∈ r.2.1.2.1, System.Fresh r.2.1.1.2.2 e
theorem test_eq (b : Bool) : fixed g (aside (fun _ => μ) (((users F N Γ Y).test (fun _ => μ) b).run A ())) True =
    mean (fixed g (keys F N).keygen) fun y => mean (lawWith (test F Γ g μ b) (A y.1)
      (at' F Γ y.1 y.2 [] ∅ (fun _ => none) fun _ => none)) fun r => ind (Won F Γ r) := by
  rw [fixed_aside_true]
  have e : (each N fun _ => left F.keygen : Prog _ (Two (Two RG V) fun _ : (F.PK × F.In) × F.Val => Y) _) = left (each N fun _ => F.keygen) :=
    (via_each ..).symm
  simp only [Quantum.Code.run, System.test, mean_lawWith_seq, mean_lawWith_map, e, lazily_left, mean_lawWith_pure, mean_lawWith_serve,
    fixed_map, mean_map]
  rfl
def Seen (r : Prop × Spy F Γ N (Y := Y)) : Prop :=
  Early F N Γ (r.2.1.1.2.1.map fun x => (x, v F g r.2.1.2.1 r.2.1.2.2.1 x)) r.2.1.2.2.2 ∨ ¬ Injective r.2.1.2.1
theorem spy_eq : fixed g (((proving F N Γ).guessing.game (shown F N Γ)).run ((spy F N Γ μ).run A) ()) True =
    mean (fixed g (keys F N).keygen) fun y => mean (lawWith (spied F Γ g μ) (A y.1)
      (by' F Γ y.1 y.2 [] (fun _ => none) [] fun _ => none)) fun r => ind (Seen F Γ g r) := by
  refine (congrArg (fixed g · True) (Qrom.Normal.run_aside ..)).trans ((fixed_aside_true g μ _).trans ?_)
  refine (mean_lawWith_seq ..).trans ((lazily_left ..).trans ((congrArg (mean · _) (fixed_map ..)).trans ((mean_map ..).trans
    (congrArg _ (funext fun y => ?_)))))
  refine (congrArg (mean · _) (congrArg (lawWith _ · _) (Qrom.Normal.serve_nest (A y.1) (spy F N Γ μ).host
    (fun r => (spy F N Γ μ).last r.1 r.2) _ _ (y.1, [], fun _ => none) _))).trans ?_
  refine (mean_lawWith_seq ..).trans ((mean_lawWith_serve ..).trans (congrArg _ (funext fun r => ?_)))
  exact (lazily_left ..).trans ((congrArg (mean · _) (fixed_shown F Γ g ..)).trans (mean_pure ..))
theorem Sure.seen {a} {u : Spy F Γ N (Y := Y)} (h : Sure F Γ g pk k u) : Seen F Γ g (a, u) := by
  obtain ⟨c, m, l, T, rfl, n | ⟨x, hx, l', s, n⟩⟩ := h
  exacts [.inr n, .inl ⟨x, _, l', s, n, .inl (List.mem_map.2 ⟨x, hx, rfl⟩)⟩]
theorem outer : Outer := fun G Z W P K RG V F rel Γ E hE N Y μ A => by
  rw [System.pseudorandom, sub_le_iff_le_add', Qrom.Normal.beside_pr, Qrom.Normal.beside_pr, ← add_zero (_ + _)]
  refine hE.pr_le_add le_rfl fun g => ?_
  rw [ENNReal.ofReal_zero, add_zero, test_eq, test_eq, spy_eq]
  refine mean_le_add fun y _ => ?_
  by_cases j : Injective y.1
  swap
  · exact (mean_le_one fun _ => ind_le_one _).trans (le_add_left (one_le_mean fun r hr => (ind_pos (Sure.seen F Γ g _ _
      (lawWith_inv (sure_stays F Γ g μ y.1 y.2) _ ⟨_, _, _, _, rfl, .inl j⟩ r hr))).ge))
  refine run_three (Rel F Γ g y.1 y.2) (Dead F Γ y.1 y.2) (Sure F Γ g y.1 y.2) (dead_stays F Γ g μ _ _)
    (sure_stays F Γ g μ _ _) (step F Γ g μ _ _) (fun _ => ind_le_one _) ?_ (fun _ _ h => (ind_pos (h.seen F Γ g _ _)).ge) ?_ _
    ⟨_, _, _, _, _, _, _, _, _, _, rfl, rfl, rfl,
      j, by simp, fun _ => rfl, fun _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩, by simp, fun _ _ h => absurd rfl h, by simp⟩
  · rintro a _ ⟨l, C, D, T, rfl, e, m, n⟩; exact ind_neg fun w => n (w.2 e m)
  · rintro a _ _ _ ⟨l, C, D₀, D, T₁, T₂, c, m, l₃, T₃, rfl, rfl, rfl, -⟩; exact le_add_right le_rfl
end Vrf.Symmetric.Many
