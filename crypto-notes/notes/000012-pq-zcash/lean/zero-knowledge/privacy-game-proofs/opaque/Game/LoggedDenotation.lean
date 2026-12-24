import Game.LoggedOneWeight
/-! Plays that denote a value unless they stop; list facts -/
namespace PrivacyGame.Logged
open PrunedLedger Hide
open Recursive (stop need needAll got)
set_option synthInstance.maxSize 4000
variable {U : Nat} {ω : K Tag Nat → Nat} {t : Bool} {ld : List Nat} {τ : Nat}
local notation "G" => sig U
def DenS (ω : K Tag Nat → Nat) (t : Bool) {α} (m : M α) (Q : α → Prop) : Prop :=
  (∀ k, (m k).run ω = t) ∨ ∃ a, Q a ∧ Den ω m a
theorem DenS.of {α} {m : M α} {Q a} (d : Den ω m a) (q : Q a) : DenS ω t m Q := .inr ⟨a, q, d⟩
theorem DenS.bind {α β} {m : M α} {f : α → M β} {Q} {R : β → Prop} (a : DenS ω t m Q) (b : ∀ x, Q x → DenS ω t (f x) R) :
    DenS ω t (m >>= f) R := by
  rcases a with a | ⟨x, q, d⟩
  · exact .inl fun k => a _
  · exact (b x q).imp (fun g k => (d _).trans (g k)) fun ⟨y, r, g⟩ => ⟨y, r, d.bind g⟩
theorem DenS.den {α β} {m : M α} {f : α → M β} {x} {R : β → Prop} (a : Den ω m x) (b : DenS ω t (f x) R) : DenS ω t (m >>= f) R :=
  (DenS.of (Q := (· = x)) a rfl).bind fun _ e => e ▸ b
theorem DenS.need (c : Bool) : DenS ω t (need t c) fun _ => c := by
  cases c; exacts [.inl fun _ => rfl, .of (.pure rfl) rfl]
theorem DenS.needAll {α} {f : α → M Bool} (g : α → Bool) {l} (d : ∀ a ∈ l, Den ω (f a) (g a)) :
    DenS ω t (needAll t f l) fun _ => ∀ a ∈ l, g a :=
  .den (Den.each g l d) (by simpa using DenS.need (ω := ω) (t := t) ((l.map g).all id))
theorem DenS.got {α β} {x : Option α} {y} {f : α → M β} {Q} (e : x = some y) (b : DenS ω t (f y) Q) :
    DenS ω t (got t x >>= f) Q := e ▸ .den (.pure rfl) b
theorem DenS.imp {α} {m : M α} {Q Q'} (a : DenS ω t m Q) (g : ∀ x, Q x → Q' x) : DenS ω t m Q' :=
  a.imp_right fun ⟨x, q, d⟩ => ⟨x, g x q, d⟩
theorem DenS.each {α β} {f : α → M β} {Q : α → β → Prop} : ∀ l : List α, (∀ a ∈ l, DenS ω t (f a) (Q a)) →
    DenS ω t (each f l) (List.Forall₂ Q l)
  | [], _ => .of (.pure rfl) .nil
  | a :: l, g => (g a (.head _)).bind fun _ q => (DenS.each l fun b m => g b (.tail _ m)).bind fun _ q' =>
      .of (.pure rfl) (.cons q q')
def resA (adr : List (Nat × Nat)) (a : Nat ⊕ Nat) : Option Nat := a.elim some (adr.lookup ·)
def Old (τ : Nat) (ld : List Nat) : Hd → Prop | .given g => g < τ | .rest u => u ∈ ld | .slot u _ => u ∈ ld
theorem Old.mono {τ' ld' x} (o : Old τ ld x) (g : τ ≤ τ') (l : ld ⊆ ld') : Old τ' ld' x := by
  cases x; exacts [Nat.lt_of_lt_of_le o g, l o, l o]
theorem f2_lookup {α β γ : Type} [BEq α] [LawfulBEq α] {Q : α × β → α × γ → Prop} {l l' x z}
    (f : List.Forall₂ (fun y z => y.1 = z.1 ∧ Q y z) l l') (e : l'.lookup x = some z) :
    ∃ y, l.lookup x = some y ∧ Q (x, y) (x, z) := by
  induction f with
  | nil => cases e
  | @cons a b _ _ g _ ih =>
    obtain ⟨a, a'⟩ := a; obtain ⟨b, b'⟩ := b; obtain ⟨rfl, g⟩ := g
    by_cases c : x = a
    · subst c; simp at e; subst e; exact ⟨a', by simp, g⟩
    · have : (x == a) = false := by simpa using c
      simp only [List.lookup, this] at e ⊢; exact ih e
theorem mapM_f2 {α β} {f : α → Option β} {l l'} (g : List.Forall₂ (fun a b => f a = some b) l l') : l.mapM f = some l' := by
  induction g with
  | nil => rfl
  | cons a _ ih => simp [List.mapM_cons, a, ih]
theorem mapM_none {α β} {f : α → Option β} {x} : ∀ {l : List α}, x ∈ l → f x = none → l.mapM f = none
  | y :: l, m, e => by
    rcases List.mem_cons.1 m with rfl | m
    · simp [List.mapM_cons, e]
    · simp [List.mapM_cons, mapM_none m e]
theorem f2_eq {α β} {f : α → β} {l l'} (g : List.Forall₂ (fun a b => b = f a) l l') : l' = l.map f := by
  induction g <;> simp_all
theorem f2_perm {α β} {f : α → List β} {l l'} (g : List.Forall₂ (fun a b => List.Perm b (f a)) l l') :
    l'.flatten.Perm (l.flatMap f) := by
  induction g with
  | nil => exact .nil
  | cons a _ ih => exact a.append ih
theorem sum_perm {α β γ} (f : α → γ) (g : β → γ) : ∀ l : List (α ⊕ β),
    (l.map (·.elim f g)).Perm ((l.filterMap (·.getLeft?)).map f ++ (l.filterMap (·.getRight?)).map g)
  | [] => .nil
  | .inl _ :: l => (sum_perm f g l).cons _
  | .inr _ :: l => ((sum_perm f g l).cons _).trans List.perm_middle.symm
theorem f2_flat {α β γ} {Q : β → γ → Prop} {f : α → List β} {g : α → List γ} : ∀ l : List α,
    (∀ a ∈ l, List.Forall₂ Q (f a) (g a)) → List.Forall₂ Q (l.flatMap f) (l.flatMap g)
  | [], _ => .nil
  | a :: l, h => List.rel_append (h a (.head _)) (f2_flat l fun b m => h b (.tail _ m))
theorem fold_st {α β γ} {St : List β → γ → Prop} {f : γ → α → γ} {g : α → List β} {Q : β → β → Prop} : ∀ (l : List α) (ns x),
    (∀ a ∈ l, ∀ ns x, St ns x → (∀ x ∈ g a, ∀ y ∈ ns, Q y x) → (g a).Pairwise Q → St (ns ++ g a) (f x a)) → St ns x →
    (∀ x ∈ l.flatMap g, ∀ y ∈ ns, Q y x) → (l.flatMap g).Pairwise Q → St (ns ++ l.flatMap g) (l.foldl f x)
  | [], _, _, _, e, _, _ => by simpa using e
  | a :: l, ns, x, h, e, b, c => by
    rw [List.flatMap_cons] at b c ⊢
    obtain ⟨c1, c2, c3⟩ := List.pairwise_append.1 c
    rw [List.foldl_cons, ← List.append_assoc]
    exact fold_st l _ _ (fun a m => h a (.tail _ m)) (h a (.head _) ns x e (fun x m => b x (List.mem_append_left _ m)) c1)
      (fun x m y m' => (List.mem_append.1 m').elim (b x (List.mem_append_right _ m) y) fun m' => c3 y m' x m) c2
end PrivacyGame.Logged
