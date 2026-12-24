import Vrf.Vole.Proof.Val
import Vrf.Vole.Statement.System
/-! # Counts of calls, for any hashes -/
noncomputable section
namespace Vrf.Vole
open Classical Common Finset Gadget Shape
variable {Z α β ι : Type} {V : Z → Type}

/-- The program draws nothing and makes at most n calls. -/
def Brief (p : Prog Z V α) (n : ℕ) : Prop := NoDraw p ∧ p.Calls (fun _ => true) n
namespace Brief
variable {p : Prog Z V α} {a b n : ℕ}
theorem mono (h : Brief p a) (l : a ≤ b) : Brief p b := ⟨h.1, h.2.mono l⟩
theorem pure (x : α) (n : ℕ) : Brief (pure x : Prog Z V α) n := ⟨trivial, trivial⟩
theorem call (z : Z) : Brief (call z : Prog Z V (V z)) 1 := ⟨noDraw_call z, .call_one z⟩
theorem bind {f : α → Prog Z V β} (h : Brief p a) (h' : ∀ x, Brief (f x) b) : Brief (p >>= f) (a + b) :=
  ⟨noDraw_bind h.1 fun x => (h' x).1, h.2.bind fun x => (h' x).2⟩
theorem bind_le {f : α → Prog Z V β} (h : Brief p a) (h' : ∀ x, Brief (f x) b) (l : a + b ≤ n) : Brief (p >>= f) n :=
  (h.bind h').mono l
theorem bind_leaves {A : α → Prop} {f : α → Prog Z V β} (h : Brief p a) (l : Leaves A p) (h' : ∀ x, A x → Brief (f x) b) :
    Brief (p >>= f) (a + b) := by
  induction p generalizing a with
  | ret x => exact (h' x l).mono (by omega)
  | draw => exact h.1.elim
  | ask z k ih =>
    have := h.2.1
    have t := fun v => ih v (a := a - 1) ⟨h.1 v, h.2.2 v⟩ (l v)
    exact ⟨fun v => (t v).1, by simp at this ⊢; omega, fun v => (t v).2.mono (by simp at this ⊢; omega)⟩
theorem map (f : α → β) (h : Brief p a) : Brief (f <$> p) a := ⟨noDraw_map f h.1, h.2.map⟩
theorem all [Fintype ι] {f : ι → Prog Z V α} (h : ∀ i, Brief (f i) a) : Brief (all f) (Fintype.card ι * a) :=
  ⟨noDraw_all fun i => (h i).1, calls_all fun i => (h i).2⟩
theorem allD_sum {β : ι → Type} [Fintype ι] {f : (i : ι) → Prog Z V (β i)} {a : ι → ℕ} (h : ∀ i, Brief (f i) (a i)) :
    Brief (allD f) (∑ i, a i) := ⟨noDraw_allD fun i => (h i).1, calls_allD_sum fun i => (h i).2⟩
theorem allD {β : ι → Type} [Fintype ι] {f : (i : ι) → Prog Z V (β i)} (h : ∀ i, Brief (f i) a) :
    Brief (allD f) (Fintype.card ι * a) := ⟨noDraw_allD fun i => (h i).1, calls_allD fun i => (h i).2⟩
theorem ite {c : Prop} [Decidable c] {q : Prog Z V α} (h : Brief p a) (h' : Brief q a) : Brief (if c then p else q) a := by
  split <;> assumption
end Brief

variable {S : Shape} {R : Rel S.K S.Wit S.Pad}
/-- The number of leaves. -/
def Shape.width (S : Shape) : ℕ := ∑ i, 2 ^ (S.n i + 1)
theorem card_leaves (τ : ℕ) (n : Fin τ → ℕ) : Fintype.card (Σ i, Idx (n i)) = ∑ i, 2 ^ (n i + 1) := by
  simp [Fintype.card_sigma, ZMod.card]
/-- Each hash is one call, a counter two, and a pass over the trees at most one for each leaf. -/
structure Ops.Small (O : Ops R Z V) : Prop where
  grow : ∀ σ a δ, Brief (O.T.grow σ a δ) S.width
  reveal : ∀ σ a δ c, Brief (O.T.reveal σ a δ c) S.width
  decides : ∀ σ a δ c, O.T.reveal σ a δ c = pure none ∨ Leaves (· ≠ none) (O.T.reveal σ a δ c)
  regrow : ∀ σ c o, Brief (O.T.regrow σ c o) S.width
  nonce : O.nonce.Calls (fun _ => true) 0
  salt : ∀ s r, Brief (O.salt s r) 1
  coins : ∀ s σ w, (O.coins s σ w).Calls (fun _ => true) 1
  leaf : ∀ σ i j s, Brief (O.leaf σ i j s) 1
  hash : ∀ σ c e l, Brief (O.hash σ c e l) 1
  first : ∀ s σ f m, Brief (O.C.first s σ f m) 1
  one : ∀ h, Brief (O.C.one h) 1
  second : ∀ h a b m, Brief (O.C.second h a b m) 1
  ask : ∀ k h, Brief (O.C.ask k h) 1
  next : ∀ k h m, Brief (O.C.next k h m) 1
  chi : ∀ h, Brief (O.C.chi h) 1
  third : ∀ h a b, Brief (O.C.third h a b) 1
  last : ∀ h i, Brief (O.C.last h i) 2
namespace Ops.Small
variable {O : Ops R Z V} (H : O.Small)
include H
theorem tapes (σ) (c : (i : Fin S.τ) → Idx (S.n i)) (d : Fin S.τ → S.Com) (s : S.Leaves S.Seed) :
    Brief (allD fun x : Σ i, Idx (S.n i) => if x.2 = c x.1 then pure (d x.1, 0, 0) else O.leaf σ x.1 x.2 (s x.1 x.2)) S.width :=
  (Brief.allD fun x => .ite (.pure _ 1) (H.leaf ..)).mono (by rw [card_leaves, mul_one]; rfl)
theorem rounds (k a h l) : Brief (O.C.rounds k a h l) (2 * k) := by
  induction k generalizing h l with
  | zero => exact .pure _ _
  | succ k ih => exact (H.ask ..).bind_le (fun _ => (H.next ..).bind fun _ => ih ..) (by omega)
theorem replay (s σ f q π) : Brief (O.C.replay s σ f q π) (2 * R.more + 5) :=
  (H.first ..).bind_le (fun _ => (H.one _).bind fun _ => (H.second ..).bind fun _ => (H.rounds ..).bind fun _ =>
    (H.chi _).bind fun _ => H.third ..) (by omega)
theorem accepts (s σ f q π) : Brief (O.C.accepts s σ f q π) (2 * R.more + 7) :=
  (H.replay ..).bind_le (fun _ => (H.last ..).bind fun _ => .pure _ 0) (by omega)
theorem recover (σ π) : Brief (O.recover σ π) (2 * S.width + Fintype.card S.E) := by
  refine (H.regrow ..).bind_le (b := S.width + Fintype.card S.E) (fun s => ?_) (by omega)
  cases s with
  | none => exact .pure _ _
  | some s => exact (H.tapes ..).bind_le (fun _ => (Brief.all fun _ => H.hash ..).bind fun _ => .pure _ 0) (by omega)
theorem labels (σ π) : Brief (O.labels σ π) (2 * S.width) := by
  refine (H.regrow ..).bind_le (b := S.width) (fun s => ?_) (by omega)
  cases s with
  | none => exact .pure _ _
  | some s => exact (H.tapes ..).bind_le (fun _ => .pure _ 0) (by omega)
theorem verify (s π) : Brief (O.verify s π) (2 * S.width + Fintype.card S.E + 2 * R.more + 8) := by
  refine (H.salt ..).bind_le (b := 2 * S.width + Fintype.card S.E + (2 * R.more + 7))
    (fun σ => (H.recover σ π).bind fun y => ?_) (by omega)
  rcases y with _ | ⟨F, q⟩
  · exact .pure _ _
  · exact H.accepts ..
theorem search (h) {rv} (hr : ∀ c, Brief (rv c) S.width) (hd : ∀ c, rv c = pure none ∨ Leaves (· ≠ none) (rv c)) (l) :
    Brief (O.search h rv l) (2 * l.length + S.width) := by
  induction l with
  | nil => exact .pure _ _
  | cons i l ih =>
    refine (H.last h i).bind_le (b := 2 * l.length + S.width) (fun c => ?_) (by simp; omega)
    rcases c with _ | c
    · exact ih
    · refine .ite ih ?_
      rcases hd c with e | e
      · rw [e]; exact ih
      · refine ((hr c).bind_leaves (b := 0) e fun o ho => ?_).mono (by omega)
        rcases o with _ | o
        exacts [(ho rfl).elim, .pure _ _]
theorem prove (x w) : (O.prove x w).Calls (fun _ => true)
    (3 * S.width + 2 * Fintype.card S.E + 2 * R.more + 7 + 2 * O.C.counters) := by
  obtain ⟨s, m0, tell⟩ := x
  refine H.nonce.bind_le (fun _ => (H.salt ..).2.bind fun σ => (H.coins ..).bind fun y => And.right
    ((H.grow ..).bind fun _ => (Brief.allD fun _ => H.leaf ..).bind fun _ => (Brief.all fun _ => H.hash ..).bind fun _ =>
      (Brief.all fun _ => H.hash ..).bind fun _ => (H.first ..).bind fun _ => (H.one _).bind fun _ =>
      (H.second ..).bind fun _ => (H.rounds ..).bind fun _ => (H.chi _).bind fun _ => (H.third ..).bind fun _ =>
      (H.search _ (H.reveal _ _ _) (H.decides _ _ _) _).bind (b := 0) fun r => ?_)) ?_
  · rcases r with _ | ⟨i, c, o⟩ <;> exact .pure _ _
  · rw [card_leaves, List.length_finRange]; unfold Shape.width; omega
theorem fake (F : Faker O) (hn : ∀ σ π, (F.note σ π).Calls (fun _ => true) (2 * S.width)) (x) :
    (O.fake F x).Calls (fun _ => true) (4 * S.width + Fintype.card S.E + 2 * R.more + 6) := by
  obtain ⟨s, m0, tell⟩ := x
  refine H.nonce.bind_le (b := 1 + (4 * S.width + Fintype.card S.E + 2 * R.more + 5))
    (fun _ => (H.salt ..).2.bind fun σ => .sample_bind fun plan => ?_) (by omega)
  rcases F.found plan with _ | ⟨i, c⟩
  · trivial
  · iterate 7 refine .sample_bind fun _ => ?_
    refine (H.recover ..).2.bind_le (b := 2 * S.width + 2 * R.more + 5) (fun y => ?_) (by omega)
    rcases y with _ | ⟨f, q⟩
    · trivial
    · exact (H.first ..).2.bind_le (fun _ => (H.one _).2.bind fun _ => (H.second ..).2.bind fun _ => (H.rounds ..).2.bind
        fun _ => (H.chi _).2.bind fun _ => (H.third ..).2.bind fun _ => (hn ..).bind (b := 0) fun _ => trivial) (by omega)
/-- The system is lawful, given that the note is small. -/
theorem lawful (F : Faker O) (hn : ∀ σ π, (F.note σ π).Calls (fun _ => true) (2 * S.width)) {St W K : Type}
    (U : Outer R St W K) (once : Prop) (t np nv : ℕ) (hv : 4 * S.width + Fintype.card S.E + 2 * R.more + 8 ≤ nv)
    (hp : 3 * S.width + 2 * Fintype.card S.E + 2 * R.more + 7 + 2 * O.C.counters ≤ np) :
    (O.system F U once t).Lawful t np nv nv where
  refl _ := .inl rfl
  start _ := rfl
  plain s π := (Brief.ite (H.verify _ π) (.pure _ _)).1
  guesses _ _ := List.length_take_le ..
  prove s w := Prog.Calls.law (.sample_bind fun _ => (H.prove ..).mono hp)
  verify s π := ((Brief.ite (H.verify _ π) (.pure _ _)).2.mono (by omega)).law
  simulate s l := by
    refine Prog.Calls.law ?_
    simp only [Ops.system]
    split
    · trivial
    · exact .sample_bind fun _ => (H.fake F hn _).bind_le (b := 0) (fun _ => trivial) (by omega)
end Ops.Small
end Vrf.Vole
