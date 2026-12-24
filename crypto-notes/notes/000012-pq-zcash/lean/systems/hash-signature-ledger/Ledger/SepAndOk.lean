import Ledger.LastGameGuesses
/-! Ways to establish Sep and Ok -/
namespace KeyedHops
open Function
variable {τ ν X : Type} [DecidableEq τ] [DecidableEq ν] [DecidableEq X] {K : ν}
def Qt.Sp (K : ν) : Qt ν X → Prop → Prop → Prop
  | .ret _, _, _ => True
  | .read c k, rd, us => (c = K → ¬ us) ∧ ∀ v, (k v).Sp K (rd ∨ c = K) us
  | .call _ _ k, rd, _ => ¬ rd ∧ ∀ v, (k v).Sp K rd True
  | .test _ k, rd, _ => ¬ rd ∧ k.Sp K rd True
theorem Qt.Sp.anti : ∀ {q : Qt ν X} {r u r' u' : Prop}, q.Sp K r u → (r' → r) → (u' → u) → q.Sp K r' u'
  | .ret _, _, _, _, _, _, _, _ => trivial
  | .read .., _, _, _, _, h, a, b => ⟨fun e c => h.1 e (b c), fun v => (h.2 v).anti (.imp_left a) b⟩
  | .call .., _, _, _, _, h, a, _ => ⟨fun c => h.1 (a c), fun v => (h.2 v).anti a id⟩
  | .test .., _, _, _, _, h, a, _ => ⟨fun c => h.1 (a c), h.2.anti a id⟩
theorem Qt.Sp.noRead : ∀ {q : Qt ν X} {r : Prop}, q.Sp K r True → q.NoRead K
  | .ret _, _, _ => trivial
  | .read .., _, h => ⟨fun e => h.1 e trivial, fun v => (h.2 v).noRead⟩
  | .call .., _, h => fun v => (h.2 v).noRead
  | .test .., _, h => h.2.noRead
theorem Qt.Sp.noUse : ∀ {q : Qt ν X} {r u : Prop}, q.Sp K r u → r → q.NoUse
  | .ret _, _, _, _, _ => trivial
  | .read .., _, _, h, a => fun v => (h.2 v).noUse (.inl a)
  | .call .., _, _, h, a => h.1 a
  | .test .., _, _, h, a => h.1 a
theorem Qt.Sp.sep : ∀ {q : Qt ν X} {r u : Prop}, q.Sp K r u → q.Sep K
  | .ret _, _, _, _ => trivial
  | .read c k, _, _, h => fun v => by split; exacts [(h.2 v).noUse (.inr ‹_›), (h.2 v).sep]
  | .call .., _, _, h => fun v => (h.2 v).noRead
  | .test .., _, _, h => h.2.noRead
theorem Qt.Sp.other {c} {f : Nat → Qt ν X} {r u} (n : c ≠ K) (h : ∀ v, (f v).Sp K r u) : (Qt.read c f).Sp K r u :=
  ⟨fun e => absurd e n, fun v => (h v).anti (·.resolve_right n) id⟩
/-- Ok along the answers ρ -/
def Qt.OkAt (x₀ : X) (ρ : ν → Nat) : Qt ν X → Nat → Log ν X → Prop
  | .ret _, _, _ => True
  | .call c x k, Q, l => x ≠ x₀ ∧ (∀ e ∈ l, e.1 = c ↔ e.2.1 = some x) ∧ (k (ρ c)).OkAt x₀ ρ Q ((c, some x, ρ c) :: l)
  | .read c k, Q, l => (∀ e ∈ l, e.1 = c → e.2.1 = none) ∧ (k (ρ c)).OkAt x₀ ρ Q ((c, none, ρ c) :: l)
  | .test _ k, Q, l => 0 < Q ∧ k.OkAt x₀ ρ (Q - 1) l
theorem Qt.ok {x₀ : X} (q : Qt ν X) : ∀ Q l (ρ0 : ν → Nat), (∀ e ∈ l, ρ0 e.1 = e.2.2) →
    (∀ ρ, (∀ e ∈ l, ρ e.1 = e.2.2) → q.OkAt x₀ ρ Q l) → q.Ok x₀ Q l := by
  have st : ∀ {l : Log ν X} {ρ0 : ν → Nat} {c x v}, (∀ e ∈ l, ρ0 e.1 = e.2.2) → (∀ e ∈ l, e.1 = c → e.2.2 = v) →
      ∀ e ∈ (c, x, v) :: l, update ρ0 c v e.1 = e.2.2 := fun {l ρ0 c x v} a b =>
    List.forall_mem_cons.2 ⟨by simp, fun e m => by by_cases h : e.1 = c <;> simp [h, a e m, b e m]⟩
  induction q with
  | ret => intros; trivial
  | test w k ih => exact fun Q l ρ0 a h => ⟨(h ρ0 a).1, ih _ _ ρ0 a fun ρ b => (h ρ b).2⟩
  | call c x k ih =>
    exact fun Q l ρ0 a h => ⟨(h ρ0 a).1, (h ρ0 a).2.1, fun v b => ih v _ _ _ (st a b) fun ρ g => by
      obtain rfl : ρ c = v := g _ (.head _); exact (h ρ fun e m => g e (.tail _ m)).2.2⟩
  | read c k ih =>
    exact fun Q l ρ0 a h => ⟨(h ρ0 a).1, fun v b => ih v _ _ _ (st a b) fun ρ g => by
      obtain rfl : ρ c = v := g _ (.head _); exact (h ρ fun e m => g e (.tail _ m)).2⟩
variable {H : τ → List Nat → Nat} {pos : τ → Nat} {S : List ν} {ρ : ν → Nat} {x₀ : τ × List Nat}
/-- the input of x, if it is a call under K -/
def KT.inp (H : τ → List Nat → Nat) (pos : τ → Nat) (S : List ν) (K : ν) (ρ : ν → Nat) : KT τ ν → Option (τ × List Nat)
  | .k _ t key a => if key.name = some K then some (t, KT.evs H pos (K :: S) ρ a) else none
  | _ => none
structure Fam (H : τ → List Nat → Nat) (pos : τ → Nat) (S : List ν) (K : ν) (ρ : ν → Nat) (x₀ : τ × List Nat)
    (A : KT τ ν → Prop) : Prop where
  nK : K ∉ S
  h : ∀ t a, A (.h t a) → ∀ x ∈ a, A x
  k : ∀ c t key a, A (.k c t key a) → A key ∧ ∀ x ∈ a, A x
  inj : ∀ x y c, A x → A y → x.name = some c → y.name = some c → x = y
  ap : ∀ x y i, A x → A y → x.inp H pos S K ρ = some i → i ≠ x₀ ∧ (y.inp H pos S K ρ = some i → x.name = y.name)
def Lg (H : τ → List Nat → Nat) (pos : τ → Nat) (S : List ν) (K : ν) (ρ : ν → Nat) (A : KT τ ν → Prop)
    (l : Log ν (τ × List Nat)) : Prop := ∀ e ∈ l, ∃ x, A x ∧ x.name = some e.1 ∧ e.2.1 = x.inp H pos S K ρ
variable {A : KT τ ν → Prop} (F : Fam H pos S K ρ x₀ A) {Q : Nat}
theorem under_cons (x : KT τ ν) : x.under (K :: S) = (x.name = some K || x.under S) := by
  unfold KT.under; cases x.name <;> simp
include F
theorem Fam.read {x c f l} (a : A x) (n : x.name = some c) (i : x.inp H pos S K ρ = none) (g : Lg H pos S K ρ A l)
    (h : ∀ l, Lg H pos S K ρ A l → (f (ρ c)).OkAt x₀ ρ Q l) : (Qt.read c f).OkAt x₀ ρ Q l :=
  ⟨fun e m r => by obtain ⟨y, b, n', i'⟩ := g e m; rw [i', F.inj y x c b a (r ▸ n') n, i],
    h _ (List.forall_mem_cons.2 ⟨⟨x, a, n, i.symm⟩, g⟩)⟩
mutual
theorem Fam.q : ∀ (x : KT τ ν) f l, A x → Lg H pos S K ρ A l →
    (∀ l, Lg H pos S K ρ A l → (f (x.ev H pos (K :: S) ρ)).OkAt x₀ ρ Q l) → (x.q H pos S K f).OkAt x₀ ρ Q l
  | .w _, _, _, _, g, e => e _ g
  | .atom _, _, _, a, g, e => F.read a rfl rfl g e
  | .h t b, _, _, a, g, e => Fam.qs b _ _ (F.h _ _ a) g e
  | .k c t key b, f, l, a, g, e => by
    simp only [KT.q, KT.ev, under_cons] at e ⊢
    by_cases u : key.under S = true
    · have : key.name ≠ some K := fun n => by simp [KT.under, n, F.nK] at u
      rw [if_pos u]; exact F.read a rfl (by simp [KT.inp, this]) g (by simpa [u] using e)
    rw [if_neg u]; split
    · rename_i n
      refine Fam.qs b _ _ (F.k _ _ _ _ a).2 g fun l g => ?_
      have i : (KT.k c t key b).inp H pos S K ρ = some (t, KT.evs H pos (K :: S) ρ b) := by simp [KT.inp, n]
      refine ⟨(F.ap _ _ _ a a i).1, fun e m => ?_, by
        simpa [n] using e _ (List.forall_mem_cons.2 ⟨⟨_, a, rfl, i.symm⟩, g⟩)⟩
      obtain ⟨y, d, n', i'⟩ := g e m
      exact ⟨fun r => by rw [i', F.inj y _ c d a (r ▸ n') rfl, i], fun r => by
        have := (F.ap _ _ _ a d i).2 (i' ▸ r); rw [n'] at this; exact (Option.some.inj this).symm⟩
    · rename_i n
      exact Fam.q key _ _ (F.k _ _ _ _ a).1 g fun l g => Fam.qs b _ _ (F.k _ _ _ _ a).2 g (by simpa [u, n] using e)
theorem Fam.qs : ∀ (b : List (KT τ ν)) f l, (∀ x ∈ b, A x) → Lg H pos S K ρ A l →
    (∀ l, Lg H pos S K ρ A l → (f (KT.evs H pos (K :: S) ρ b)).OkAt x₀ ρ Q l) → (KT.qs H pos S K b f).OkAt x₀ ρ Q l
  | [], _, _, _, g, e => e _ g
  | x :: b, _, _, a, g, e => Fam.q x _ _ (a _ (.head _)) g fun _ g => Fam.qs b _ _ (fun y m => a y (.tail _ m)) g e
end
end KeyedHops
