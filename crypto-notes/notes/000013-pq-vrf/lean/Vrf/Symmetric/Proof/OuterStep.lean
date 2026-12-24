import Vrf.Symmetric.Proof.OuterSteps
import Vrf.Qrom.Proof.Normal.Quiz
/-! # The outer hash: an unopened output is uniform unless H′ is asked at its value -/
noncomputable section
namespace Vrf.Symmetric.Frame
open Classical Vrf.Core Function Vrf.Math
open Common hiding right
open Nizk (World own)
open scoped ENNReal
variable {G Z W P K Y α : Type} {RG : G → Type} {V : Z → Type} (F : Frame RG V W K) {rel : F.St → W → Prop}
  (Γ : Nizk.System rel V P K) (g : (c : G ⊕ Z) → Two RG V c) (μ : PMF Y) (pk : F.PK) (k : F.Key)

/-- The value at x was guessed before x was proved. -/
def Hit (l : (F.proving Γ).guessing.Log) (x : F.In) : Prop :=
  ∃ l', ⟨.act (.inr (x, F.v g pk k x)), ()⟩ :: l' <:+ l ∧ ∀ r, ⟨.act (.inl x), r⟩ ∉ l'
variable {F Γ g pk k} in
theorem Hit.cons {l x} (h : F.Hit Γ g pk k l x) (c) : F.Hit Γ g pk k (c :: l) x := h.imp fun _ h => ⟨h.1.trans (List.suffix_cons ..), h.2⟩
def Dead (s : F.Test Γ (Y := Y)) : Prop := ∃ l C D T, s = F.at' Γ pk k l C D T ∧ ∃ e ∈ C, ¬ System.Fresh l e
def Sure (s : F.Spy Γ (Y := Y)) : Prop := ∃ c m l T, s = F.by' Γ pk k c m l T ∧ ∃ x ∈ c, F.Hit Γ g pk k l x
structure Inv (l : (F.user Γ Y).Log) (C : Set (Fin 1 × F.In)) (D : Fin 1 × F.In → Option Y) (T₁ T₂ : F.Tab Y)
    (c : List F.In) (m : F.In → Option Y) (l₃ : (F.proving Γ).guessing.Log) (T₃ : F.Tab Y) : Prop where
  (mem : ∀ x, (0, x) ∈ C ↔ x ∈ c) (drawn : ∀ x, D (0, x) = m x) (none : ∀ x ∉ c, m x = none)
  same : ∀ z, (∀ x ∈ c, z ≠ F.pt g pk k x) → T₂ z = T₁ z ∧ T₃ z = T₁ z
  kept : ∀ x ∈ c, ∃ y, m x = some y ∧ T₁ (F.pt g pk k x) = some y
  read : ∀ x ∉ c, T₁ (F.pt g pk k x) ≠ .none → F.Hit Γ g pk k l₃ x ∨ ¬ System.Fresh l (0, x)
  fresh : ∀ x, System.Fresh l (0, x) → ∀ r, ⟨.act (.inl x), r⟩ ∉ l₃
def Rel (s t : F.Test Γ (Y := Y)) (u : F.Spy Γ (Y := Y)) : Prop := ∃ l C D₀ D T₁ T₂ c m l₃ T₃,
  s = F.at' Γ pk k l C D₀ T₁ ∧ t = F.at' Γ pk k l C D T₂ ∧ u = F.by' Γ pk k c m l₃ T₃ ∧ F.Inv Γ g pk k l C D T₁ T₂ c m l₃ T₃
theorem pt_inj {x x'} (h : F.pt g pk k x = F.pt g pk k x') : x = x' := congrArg (·.1.2) h
theorem fresh_cons {l : (F.user Γ Y).Log} {c e} (h : System.Fresh (c :: l) e) : System.Fresh l e := by
  rcases c with ⟨_ | _ | p, r⟩
  exacts [Qrom.Normal.fresh_note (c := .output _) h, Qrom.Normal.fresh_note (c := .act _) h, p.elim]
theorem proved {l : (F.user Γ Y).Log} {x r} : ¬ System.Fresh (⟨.act (UserAct.prove 0 x ()), r⟩ :: l) (0, x) := fun h =>
  h.1 ⟨_, List.suffix_rfl, .inr ⟨x, (), List.mem_cons.2 (.inl (by simp)), .inl rfl⟩⟩
theorem shown_out {l : (F.user Γ Y).Log} {x r} : ¬ System.Fresh (⟨.output (0, x), r⟩ :: l) (0, x) := fun h => h.2 r List.mem_cons_self
theorem stays {β : Type} {d : PMF β} {A : β → Prop} (h : mean d (fun r => ind (¬ A r)) ≤ 0) : ∀ r ∈ d.support, A r :=
  fun r hr => not_not.1 ((mean_ind_eq_zero d _).1 (nonpos_iff_eq_zero.1 h) r hr)
/-- The seven kinds of calls. -/
theorem calls {A : _ → Prop} (h₁ : ∀ c, A (.inl (.inl c))) (h₂ : ∀ z, A (.inl (.inr z))) (h₃ : ∀ x, A (.inr (.inl (.output (0, x)))))
    (h₄ : ∀ x, A (.inr (.inl (.act (.prove 0 x ()))))) (h₅ : A (.inr (.inl (.act (.corrupt 0))))) (h₆ : ∀ x, A (.inr (.inr (0, x))))
    (c : ((G ⊕ Z) ⊕ (F.PK × F.In) × F.Val) ⊕ (F.user Γ Y).Ask ⊕ (F.user Γ Y).Entry) : A c := by
  rcases c with (c | z) | (⟨i, x⟩ | (⟨i, x, _⟩ | i) | p) | ⟨i, x⟩
  exacts [h₁ c, h₂ z, Subsingleton.elim 0 i ▸ h₃ x, Subsingleton.elim 0 i ▸ h₄ x, Subsingleton.elim 0 i ▸ h₅, p.elim,
    Subsingleton.elim 0 i ▸ h₆ x]
theorem dead_stays (c s) (h : F.Dead Γ pk k s) : ∀ r ∈ (F.test Γ g μ true c s).support, F.Dead Γ pk k r.2 := by
  obtain ⟨l, C, D, T, rfl, e, m, n⟩ := h
  have z {A : Prop} (a : A) : ind (¬ A) ≤ 0 := (ind_neg (not_not.2 a)).le
  refine stays (F.calls Γ (A := fun c => mean (F.test Γ g μ true c _) (fun r => ind (¬ F.Dead Γ pk k r.2)) ≤ 0) ?_ ?_ ?_ ?_ ?_ ?_ c)
  · intro c; rw [test_oracle]; exact z ⟨_, _, _, _, rfl, e, m, n⟩
  · intro c; rw [test_hash]; exact mean_le _ fun _ _ => z ⟨_, _, _, _, rfl, e, m, n⟩
  · intro c; rw [test_output]; exact mean_le _ fun _ _ => z ⟨_, _, _, _, rfl, e, m, mt (F.fresh_cons Γ) n⟩
  · intro c; rw [test_prove]; exact mean_le _ fun _ _ => z ⟨_, _, _, _, rfl, e, m, mt (F.fresh_cons Γ) n⟩
  · rw [test_corrupt]; exact z ⟨_, _, _, _, rfl, e, m, mt (F.fresh_cons Γ) n⟩
  · intro c; rw [test_true]; exact mean_le _ fun _ _ => z ⟨_, _, _, _, rfl, e, .inr m, n⟩
theorem sure_stays (c s) (h : F.Sure Γ g pk k s) : ∀ r ∈ (F.spied Γ g μ c s).support, F.Sure Γ g pk k r.2 := by
  obtain ⟨d, m, l, T, rfl, x, hx, n⟩ := h
  have z {A : Prop} (a : A) : ind (¬ A) ≤ 0 := (ind_neg (not_not.2 a)).le
  refine stays (F.calls Γ (A := fun c => mean (F.spied Γ g μ c _) (fun r => ind (¬ F.Sure Γ g pk k r.2)) ≤ 0) ?_ ?_ ?_ ?_ ?_ ?_ c)
  · intro c; rw [spied_oracle]; exact z ⟨_, _, _, _, rfl, x, hx, n⟩
  · intro c; rw [spied_hash]; exact mean_le _ fun _ _ => z ⟨_, _, _, _, rfl, x, hx, by split_ifs; exacts [n.cons _, n]⟩
  · intro c; rw [spied_output]; exact mean_le _ fun _ _ => mean_le _ fun _ _ => z ⟨_, _, _, _, rfl, x, hx, n.cons _⟩
  · intro c; rw [spied_prove]; exact mean_le _ fun _ _ => z ⟨_, _, _, _, rfl, x, hx, n.cons _⟩
  · rw [spied_corrupt]; exact z ⟨_, _, _, _, rfl, x, hx, n⟩
  · intro c; rw [spied_challenge]; exact mean_le _ fun _ _ => z ⟨_, _, _, _, rfl, x, .tail _ hx, n⟩
variable {F Γ g pk k} {l : (F.user Γ Y).Log} {C D T₁ T₂ c m l₃ T₃} (i : F.Inv Γ g pk k l C D T₁ T₂ c m l₃ T₃)
include i
/-- The logs grow. -/
theorem Inv.grow {l' l₃'} (h : ∀ e, System.Fresh l' e → System.Fresh l e) (h₃ : ∀ x, F.Hit Γ g pk k l₃ x → F.Hit Γ g pk k l₃' x)
    (f : ∀ x, System.Fresh l' (0, x) → ∀ r, ⟨.act (.inl x), r⟩ ∈ l₃' → ⟨.act (.inl x), r⟩ ∈ l₃) : F.Inv Γ g pk k l' C D T₁ T₂ c m l₃' T₃ :=
  { i with read := fun x n t => (i.read x n t).imp (h₃ x) (mt (h _)), fresh := fun x a r b => i.fresh x (h _ a) r (f x a r b) }
/-- A point outside the challenges is read in all three tables. -/
theorem Inv.look {z y} (n : ∀ x ∈ c, z ≠ F.pt g pk k x) (h : ∀ x, z = F.pt g pk k x → F.Hit Γ g pk k l₃ x ∨ ¬ System.Fresh l (0, x)) :
    F.Inv Γ g pk k l C D (update T₁ z (some y)) (update T₂ z (some y)) c m l₃ (update T₃ z (some y)) :=
  { i with
    same := fun z' n' => by by_cases e : z' = z <;> simp [e, update_apply, i.same z' n']
    kept := fun x hx => by rw [update_of_ne (n x hx).symm]; exact i.kept x hx
    read := fun x hx t => by
      by_cases e : F.pt g pk k x = z
      exacts [h x e.symm, i.read x hx (by rwa [update_of_ne e] at t)] }
/-- A challenge. -/
theorem Inv.ask {x y y'} (h : x ∈ c → m x = some y) : F.Inv Γ g pk k l (insert (0, x) C) (update D (0, x) (some y))
    (update T₁ (F.pt g pk k x) (some y)) (update T₂ (F.pt g pk k x) (some y')) (x :: c) (update m x (some y)) l₃ T₃ where
  mem x' := by simp [i.mem]
  drawn x' := by by_cases e : x' = x <;> simp [e, update_apply, i.drawn]
  none x' n := by rw [List.mem_cons, not_or] at n; rw [update_of_ne n.1]; exact i.none x' n.2
  same z n := by
    rw [update_of_ne (n x (.head _)), update_of_ne (n x (.head _))]; exact i.same z fun x' h => n x' (.tail _ h)
  kept x' hx := by
    by_cases e : x' = x
    · subst e; exact ⟨y, update_self .., update_self ..⟩
    · rw [update_of_ne e, update_of_ne (mt (F.pt_inj g pk k) e)]; exact i.kept x' ((List.mem_cons.1 hx).resolve_left e)
  read x' n t := by
    rw [List.mem_cons, not_or] at n; rw [update_of_ne (mt (F.pt_inj g pk k) n.1)] at t; exact i.read x' n.2 t
  fresh := i.fresh
omit i
variable (F Γ g pk k)
theorem step (c s t u) (h : F.Rel Γ g pk k s t u) (φ₁ φ₂ φ₃ : _ → ℝ≥0∞)
    (H : ∀ r s' t' u', F.Rel Γ g pk k s' t' u' → φ₁ (r, s') ≤ φ₂ (r, t') + φ₃ (r, u')) (dead : ∀ r s', F.Dead Γ pk k s' → φ₁ (r, s') = 0)
    (sure : ∀ r u', F.Sure Γ g pk k u' → 1 ≤ φ₃ (r, u')) (le : ∀ y, φ₁ y ≤ 1) :
    mean (F.test Γ g μ true c s) φ₁ ≤ mean (F.test Γ g μ false c t) φ₂ + mean (F.spied Γ g μ c u) φ₃ := by
  obtain ⟨l, C, D₀, D, T₁, T₂, d, m, l₃, T₃, rfl, rfl, rfl, i⟩ := h
  have zero {β : Type} {p : PMF β} {f : β → ℝ≥0∞} {a} (z : ∀ b, f b = 0) : mean p f ≤ a := mean_le _ fun b _ => (z b).le.trans zero_le
  revert c
  refine F.calls Γ ?_ ?_ ?_ ?_ ?_ ?_
  · intro c φ₁ φ₂ φ₃ H _ _ _; rw [test_oracle, test_oracle, spied_oracle]; exact H _ _ _ _ ⟨_, _, _, _, _, _, _, _, _, _, rfl, rfl, rfl, i⟩
  · intro z φ₁ φ₂ φ₃ H dead sure le; rw [test_hash, test_hash, spied_hash]
    have hit (x) (e : z = F.pt g pk k x) : F.Hit Γ g pk k (if z.1.1 = pk then ⟨.act (.inr (z.1.2, z.2)), ()⟩ :: l₃ else l₃) x ∨
        ¬ System.Fresh l (0, x) := by
      subst e; rw [if_pos (show (F.pt g pk k x).1.1 = pk from rfl)]
      exact or_iff_not_imp_right.2 fun f => ⟨l₃, List.suffix_rfl, i.fresh x (not_not.1 f)⟩
    by_cases n : ∀ x ∈ d, z ≠ F.pt g pk k x
    · have j := i.grow (l₃' := if z.1.1 = pk then ⟨.act (.inr (z.1.2, z.2)), ()⟩ :: l₃ else l₃) (fun _ => id)
        (fun x h => by split_ifs; exacts [h.cons _, h]) fun x _ r h => by split_ifs at h; exacts [by simpa using h, h]
      rw [look, look, look, (i.same z n).1, (i.same z n).2]
      exact mean_le_add fun y _ => H _ _ _ _ ⟨_, _, _, _, _, _, _, _, _, _, rfl, rfl, rfl, j.look n hit⟩
    · push Not at n; obtain ⟨x, hx, e⟩ := n
      rcases hit x e with h | h
      · exact (mean_le_one fun _ => le _).trans (le_add_left (one_le_mean fun _ _ => sure _ _ ⟨_, _, _, _, rfl, x, hx, h⟩))
      · exact zero fun _ => dead _ _ ⟨_, _, _, _, rfl, _, (i.mem x).2 hx, h⟩
  · intro x φ₁ φ₂ φ₃ H dead sure le; rw [test_output, test_output, spied_output]
    by_cases hx : x ∈ d
    · exact zero fun _ => dead _ _ ⟨_, _, _, _, rfl, _, (i.mem x).2 hx, F.shown_out Γ⟩
    have n : ∀ x' ∈ d, F.pt g pk k x ≠ F.pt g pk k x' := fun x' h e => hx (F.pt_inj g pk k e ▸ h)
    rw [← mean_const (F.proofs Γ g pk k x) (F.look μ T₁ _ _), ← mean_const (F.proofs Γ g pk k x) (F.look μ T₂ _ _)]
    refine mean_le_add fun π _ => ?_
    rw [look, look, look, (i.same _ n).1, (i.same _ n).2]
    refine mean_le_add fun y _ => H _ _ _ _ ⟨_, _, _, _, _, _, _, _, _, _, rfl, rfl, rfl, Inv.look (i.grow (fun _ => F.fresh_cons Γ)
      (fun _ h => h.cons _) fun x' f r h => ?_) n fun x' e => .inr (F.pt_inj g pk k e ▸ F.shown_out Γ)⟩
    refine (List.mem_cons.1 h).resolve_left fun e => ?_
    cases e; exact F.shown_out Γ f
  · intro x φ₁ φ₂ φ₃ H _ _ _; rw [test_prove, test_prove, spied_prove]
    refine mean_le_add fun π _ => H _ _ _ _ ⟨_, _, _, _, _, _, _, _, _, _, rfl, rfl, rfl, i.grow (fun _ => F.fresh_cons Γ)
      (fun _ h => h.cons _) fun x' f r h => (List.mem_cons.1 h).resolve_left fun e => ?_⟩
    cases e; exact F.proved Γ f
  · intro φ₁ φ₂ φ₃ H _ _ _; rw [test_corrupt, test_corrupt, spied_corrupt]
    exact H _ _ _ _ ⟨_, _, _, _, _, _, _, _, _, _, rfl, rfl, rfl, i.grow (fun _ => F.fresh_cons Γ) (fun _ => id) fun _ _ _ => id⟩
  intro x φ₁ φ₂ φ₃ H dead sure le; rw [test_true, test_false, spied_challenge, i.drawn]
  by_cases e : T₁ (F.pt g pk k x) = m x ∧ (x ∈ d → m x ≠ none)
  · rw [look, look, e.1, mean_comm]
    refine mean_le_add fun y hy => ?_
    rw [← mean_const ((T₂ (F.pt g pk k x)).elim μ .pure) (φ₁ _), ← mean_const ((T₂ (F.pt g pk k x)).elim μ .pure) (φ₃ _)]
    refine mean_le_add fun y' _ => H _ _ _ _ ⟨_, _, _, _, _, _, _, _, _, _, rfl, rfl, rfl, i.ask fun h => ?_⟩
    obtain ⟨y₀, e₀⟩ := Option.ne_none_iff_exists'.1 (e.2 h)
    rw [e₀] at hy ⊢; exact congrArg _ ((PMF.mem_support_pure_iff ..).1 hy).symm
  have hx : x ∉ d := fun h => by obtain ⟨y, a, b⟩ := i.kept x h; exact e ⟨b.trans a.symm, fun _ => by simp [a]⟩
  rcases i.read x hx fun h => e ⟨h.trans (i.none x hx).symm, (absurd · hx)⟩ with h | h
  · exact (mean_le_one fun _ => le _).trans (le_add_left (one_le_mean fun _ _ => sure _ _ ⟨_, _, _, _, rfl, x, .head _, h⟩))
  · exact zero fun _ => dead _ _ ⟨_, _, _, _, rfl, _, .inl rfl, h⟩
end Vrf.Symmetric.Frame
