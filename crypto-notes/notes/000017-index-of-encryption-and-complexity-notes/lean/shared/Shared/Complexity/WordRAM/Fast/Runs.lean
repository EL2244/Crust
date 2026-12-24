import Shared.Complexity.WordRAM.Fast.Term
import Shared.Probability.Uniform

/-! # The distribution of the result of a term -/

noncomputable section

namespace Complexity.WordRAM

variable {β γ : Type}

/-- A way to choose an element of `β` by tossing coins. -/
inductive Coins (β : Type)
  | ret (b : β)
  | flip (next : Bool → Coins β)

namespace Coins

/-- The choice made with the lowest bits of the words of a stream, and the rest of the stream. -/
def run : Coins β → List ℕ → β × List ℕ
  | ret b, r => (b, r)
  | flip next, r => (next (r.headD 0 % 2 = 1)).run r.tail

protected def law : Coins β → Law β
  | ret b => .pure b
  | flip next => (unif Bool).bind fun c => (next c).law

protected def bind (f : β → Coins γ) : Coins β → Coins γ
  | ret b => f b
  | flip next => flip fun c => (next c).bind f

theorem run_bind (D : Coins β) (f : β → Coins γ) (r : List ℕ) : (D.bind f).run r = (f (D.run r).1).run (D.run r).2 := by
  induction D generalizing r with
  | ret => rfl
  | flip _ ih => exact ih ..

theorem law_bind (D : Coins β) (f : β → Coins γ) : (D.bind f).law = D.law.bind fun b => (f b).law := by
  induction D with
  | ret => rfl
  | flip _ ih => exact (unif Bool).bind_congr ih

theorem run_mem (D : Coins β) (r : List ℕ) : (D.run r).1 ∈ D.law.support := by
  induction D generalizing r with
  | ret => simp [run, Coins.law, Law.support_pure]
  | flip _ ih => exact Law.mem_support_bind.2 ⟨_, mem_support_unif _, ih ..⟩

theorem length_run_le (D : Coins β) (r : List ℕ) : (D.run r).2.length ≤ r.length := by
  induction D generalizing r with
  | ret => exact le_rfl
  | flip _ ih => exact (ih ..).trans (by simp)

theorem law_lowBit {w : ℕ} (pos : 0 < w) : (law fun a : Fin (2 ^ w) => decide (a.val % 2 = 1)) = unif Bool := by
  have even : 2 ^ w % 2 = 0 := by obtain ⟨w, rfl⟩ := Nat.exists_eq_add_one.2 pos; omega
  have flip (b : Bool) : (law fun a : Fin (2 ^ w) => decide (a.val % 2 = 1)).mass b =
      (law fun a : Fin (2 ^ w) => decide (a.val % 2 = 1)).mass !b := by
    conv_lhs => rw [← law_comp (law_bijective (Function.Involutive.bijective (@Fin.rev_rev (2 ^ w))))]
    simp only [Law.mass, pr_law, Fin.val_rev]
    refine congrArg _ (funext fun a => ?_)
    cases b <;> simp <;> omega
  refine Law.eq_unif_of_mass_eq fun a b => ?_
  cases a <;> cases b <;> first | exact flip _ | exact Eq.refl _

/-- A stream of uniform words that is long enough gives the right distribution. -/
theorem law_run (D : Coins β) {w n : ℕ} (pos : 0 < w) (long : ∀ r, r.length ≤ (D.run r).2.length + n) :
    (law fun r : Fin n → Fin (2 ^ w) => (D.run (List.ofFn fun i => (r i).val)).1) = D.law := by
  induction D generalizing n with
  | ret b => exact law_const b
  | flip next ih =>
    cases n with
    | zero => exact absurd ((long [0]).trans (length_run_le (next _) [])) (by simp)
    | succ n =>
      rw [law_finCons, Coins.law, ← law_lowBit pos, _root_.law_bind]
      refine Law.bind_congr _ fun a => ?_
      simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]
      exact ih (n := n) (a.val % 2 = 1) fun r => Nat.le_of_succ_le_succ (long (a :: r))

end Coins

/-- On every argument with the property `P`, the term draws `b` from `μ` and gives a value with the property `R b`. -/
def Runs (B : ℕ) (t : Term) (P : Val → Prop) (μ : Law β) (R : β → Val → Prop) (n : ℕ) : Prop :=
  ∃ D : Coins β, D.law = μ ∧ ∀ x r, P x → ∃ y, R (D.run r).1 y ∧ t.Eval B x r y (D.run r).2 n

/-- The term leads from `P` to `Q`. -/
abbrev Maps (B : ℕ) (t : Term) (P Q : Val → Prop) (n : ℕ) : Prop := Runs B t P (.pure ()) (fun _ => Q) n

variable {B B' m n : ℕ} {t f g : Term} {P Q : Val → Prop} {μ : Law β} {R R' : β → Val → Prop} {S : γ → Val → Prop}

theorem Runs.of_eval {b : β} (h : ∀ x r, P x → ∃ y, R b y ∧ t.Eval B x r y r n) : Runs B t P (.pure b) R n := ⟨.ret b, rfl, h⟩

theorem maps_id : Maps B .id P P 0 := .of_eval fun x _ p => ⟨x, p, .id⟩
theorem maps_fst (h : ∀ x, P x → Q x.fst) : Maps B .fst P Q 0 := .of_eval fun x _ p => ⟨_, h x p, .fst⟩
theorem maps_snd (h : ∀ x, P x → Q x.snd) : Maps B .snd P Q 0 := .of_eval fun x _ p => ⟨_, h x p, .snd⟩

theorem Runs.imp (h : Runs B f P μ R m) (imp : ∀ x r y r', P x → f.Eval B x r y r' m → g.Eval B' x r y r' n) :
    Runs B' g P μ R n :=
  let ⟨D, eq, run⟩ := h
  ⟨D, eq, fun x r p => let ⟨y, rep, ev⟩ := run x r p; ⟨y, rep, imp _ _ _ _ p ev⟩⟩

theorem Runs.mono (h : Runs B t P μ R m) (le : B ≤ B') (le' : m ≤ n) : Runs B' t P μ R n :=
  h.imp fun _ _ _ _ _ ev => (ev.mono le).slack le'

theorem Runs.slack (h : Runs B t P μ R m) (le : m ≤ n) : Runs B t P μ R n := h.mono le_rfl le

theorem Runs.map (h : Runs B t P μ R n) (φ : β → γ) (imp : ∀ b ∈ μ.support, ∀ y, R b y → S (φ b) y) :
    Runs B t P (μ.map φ) S n := by
  obtain ⟨D, rfl, run⟩ := h
  refine ⟨D.bind fun b => .ret (φ b), D.law_bind _, fun x r p => ?_⟩
  obtain ⟨y, rep, ev⟩ := run x r p
  rw [Coins.run_bind]
  exact ⟨y, imp _ (D.run_mem r) y rep, ev⟩

theorem Runs.maps {b : β} (h : Runs B t P (.pure b) R n) : Maps B t P (R b) n :=
  h.map (fun _ => ()) (by simp [Law.support_pure])

/-- One term after another, however they are combined. -/
theorem Runs.sequence {ν : β → Law γ} {k : ℕ} (h : Runs B g P μ R m) (h' : ∀ b ∈ μ.support, Runs B f (R b) (ν b) S n)
    (join : ∀ {x r y r' z r''}, P x → g.Eval B x r y r' m → f.Eval B y r' z r'' n → t.Eval B x r z r'' k) :
    Runs B t P (μ.bind ν) S k := by
  obtain ⟨D, rfl, run⟩ := h
  have : Nonempty (Coins γ) := (D.law.bind ν).nonempty.map .ret
  unfold Runs at h'
  choose! E eq run' using h'
  refine ⟨D.bind E, (D.law_bind E).trans (Law.bind_congr_support _ eq), fun x r p => ?_⟩
  obtain ⟨y, rep, ev⟩ := run x r p
  obtain ⟨z, rep', ev'⟩ := run' _ (D.run_mem r) y (D.run r).2 rep
  rw [Coins.run_bind]
  exact ⟨z, rep', join p ev ev'⟩

theorem Runs.bind {ν : β → Law γ} (h : Runs B g P μ R m) (h' : ∀ b ∈ μ.support, Runs B f (R b) (ν b) S n) :
    Runs B (.comp f g) P (μ.bind ν) S (m + n) := h.sequence h' fun _ => .comp

theorem Runs.andThen (h : Runs B g P μ R m) (h' : ∀ b ∈ μ.support, Maps B f (R b) (R' b) n) :
    Runs B (.comp f g) P μ R' (m + n) :=
  h.bind (ν := .pure) fun b mem => (h' b mem).map (fun _ => b) fun _ _ _ => id

theorem Runs.after (h : Runs B f Q μ R n) (h' : Maps B g P Q m) : Runs B (.comp f g) P μ R (m + n) :=
  Runs.bind (ν := fun _ => μ) h' fun _ _ => h

/-- The result of `g` is put to the right of that of `f`. -/
theorem Runs.beside (h : Runs B g P μ R n) (h' : Maps B f P Q m) :
    Runs B (.pair f g) P μ (fun b v => Q v.fst ∧ R b v.snd) (m + n + 3) := by
  obtain ⟨D, rfl, run⟩ := h
  obtain ⟨E, -, run'⟩ := h'
  refine ⟨E.bind fun _ => D, by rw [Coins.law_bind, Law.bind_const], fun x r p => ?_⟩
  obtain ⟨y, rep, ev⟩ := run' x r p
  obtain ⟨z, rep', ev'⟩ := run x (E.run r).2 p
  rw [Coins.run_bind]
  exact ⟨.pair y z, ⟨rep, rep'⟩, ev.pair ev'⟩

end Complexity.WordRAM
