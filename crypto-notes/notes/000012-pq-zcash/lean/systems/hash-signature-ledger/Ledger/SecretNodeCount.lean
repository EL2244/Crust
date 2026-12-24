import Ledger.BoundCounters
/-! The counter Z of secret nodes does not grow with the adversary's queries. -/
namespace Hide
variable {τ : Type} [DecidableEq τ] {N Q Z : Nat}
/-- On every run the second noted counter stays within Z. -/
def Noted (Z : Nat) : O τ → Prop
  | .ret _ => True
  | .ask _ k | .coin k => ∀ v, Noted Z (k v)
  | .note _ z k => z ≤ Z ∧ Noted Z k
  | .flag _ _ k => Noted Z k
theorem Noted.bounded {Z'} : ∀ (p : O τ) T, Noted Z p → Bounded N Q Z' p T → Bounded N Q Z p T
  | .ret _, _, _, _ => trivial
  | .ask c k, T, h, b => by
    simp only [Bounded] at b ⊢
    cases e : T c <;> simp only [e] at b ⊢
    exacts [fun v l => Noted.bounded _ _ (h v) (b v l), Noted.bounded _ _ (h _) b]
  | .coin k, T, h, b => fun v l => Noted.bounded _ _ (h v) (b v l)
  | .note _ _ k, T, h, b => ⟨b.1, h.1, Noted.bounded k T h.2 b.2.2⟩
  | .flag _ _ k, T, h, b => Noted.bounded k T h b
/-- The terms of honest code have written size at most z in all; a query costs nothing. -/
def HonestSize : Play τ → Nat → Prop
  | .ret _, _ => True
  | .ask _ _ k, z => ∀ v, HonestSize (k v) z
  | .shw x k, z | .dec x k, z => x.sz ≤ z ∧ ∀ v, HonestSize (k v) (z - x.sz)
  | .test x y k, z => x.sz + y.sz ≤ z ∧ ∀ v, HonestSize (k v) (z - (x.sz + y.sz))
theorem nt_H {g} {c : K τ Nat} {k : Nat → O τ} (h : ∀ v, Noted Z (k v)) : Noted Z (LeakSimulator.H g c k) := by
  unfold LeakSimulator.H; split
  exacts [h _, h]
theorem nt_look {σ : St τ} {p k} (h : ∀ v σ', σ'.next = σ.next → Noted Z (k v σ')) : Noted Z (σ.look p k) :=
  nt_H fun v => h v _ rfl
theorem nt_node {σ : St τ} {c : K τ Ref} {k} (h : ∀ r σ', σ'.next ≤ σ.next + 1 → Noted Z (k r σ')) :
    Noted Z (node c σ k) := by
  unfold node
  dsimp only; split
  · exact nt_look fun v σ' g => h _ _ (g.trans_le (Nat.le_succ _))
  · split
    exacts [h _ _ (Nat.le_succ _), h _ _ le_rfl]
mutual
theorem nt_ev : ∀ (x : Tm τ) {σ : St τ} {k}, (∀ r σ', σ'.next ≤ σ.next + x.sz → Noted Z (k r σ')) → Noted Z (evI x σ k)
  | .w _, _, _, h => h _ _ le_rfl
  | .atom i, _, _, h => nt_node (c := .atom i) fun r σ' g => h r σ' (by simp only [Tm.sz]; omega)
  | .h t a, σ, k, h => by
    simp only [evI, Tm.sz] at *
    exact nt_evs a fun rs σ' g => nt_node fun r σ2 g2 => h _ _ (by omega)
theorem nt_evs : ∀ (a : List (Tm τ)) {σ : St τ} {k},
    (∀ rs σ', σ'.next ≤ σ.next + Tm.szs a → Noted Z (k rs σ')) → Noted Z (evIs a σ k)
  | [], _, _, h => h _ _ le_rfl
  | x :: a, σ, k, h => by
    simp only [evIs, Tm.szs] at *
    exact nt_ev x fun r σ' g => nt_evs a fun rs σ2 g2 => h _ _ (by omega)
end
theorem nt_settle {k : St τ → O τ} : ∀ n (σ : St τ), σ.next ≤ Z → (∀ σ', σ'.next = σ.next → Noted Z (k σ')) →
    Noted Z (settle n σ k)
  | 0, _, _, h => h _ rfl
  | n + 1, σ, m, h => by
    unfold settle
    cases pick σ.tab with
    | none => exact h _ rfl
    | some x =>
      obtain ⟨p, r, l⟩ := x
      cases r with
      | w v => exact nt_settle n _ m h
      | s i => exact ⟨m, nt_H fun v => nt_settle n _ m h⟩
theorem nt_play (p : Play τ) : ∀ (σ : St τ) z, HonestSize p z → σ.next + z ≤ Z → Noted Z (ideal p σ) := by
  have dr : ∀ (x : Tm τ) (k : Nat → Play τ), (∀ v (σ : St τ) z, HonestSize (k v) z → σ.next + z ≤ Z → Noted Z (ideal (k v) σ)) →
      ∀ (σ : St τ) z, HonestSize (.dec x k) z → σ.next + z ≤ Z → Noted Z (ideal (.dec x k) σ) := fun x k ih σ z s m => by
    rw [ideal]; have := s.1
    refine nt_ev x fun r σ' g => ?_
    cases r with
    | w v => exact ih v _ _ (s.2 v) (by omega)
    | s i =>
      have l : σ'.next ≤ Z := by omega
      exact ⟨l, fun v => nt_settle _ _ l fun σ2 g2 => ih v _ _ (s.2 v) (by
        have : σ2.next = σ'.next := g2
        omega)⟩
  induction p with
  | ret => exact fun σ z _ m => ⟨by omega, trivial⟩
  | ask t a k ih => exact fun σ z s m => nt_look fun v σ' g => ih v _ _ (s v) (by have : σ'.next = σ.next := g; omega)
  | shw x k ih =>
    intro σ z s m
    have e : ideal (.shw x k) σ = ideal (.dec x k) σ := by rw [ideal, ideal]; congr 1
    rw [e]; exact dr x k ih σ z s m
  | dec x k ih => exact dr x k ih
  | test x y k ih =>
    intro σ z s m; rw [ideal]; have := s.1
    exact nt_ev x fun r σ' g => nt_ev y fun r' σ2 g2 => ih _ _ _ (s.2 _) (by show σ2.next + _ ≤ Z; omega)
/-- Q comes from the size of the whole play, and Z from the size of the honest terms alone. -/
theorem split_bounded (p : Play τ) (c z) (s : Small p c) (h : HonestSize p z) :
    Bounded N (c + 1) z (ideal p .init) (fun _ => none) ∧ Counted N (c + 1) (ideal p .init) fun _ => none :=
  ⟨Noted.bounded _ _ (nt_play p _ z h (by simp [St.init])) (small_bounded p c s).1, (small_bounded p c s).2⟩
end Hide

namespace PrunedLedger
open Hide
/-- at most q queries on a run, each with at most r words, and at most c other steps, each on terms of size at most m;
a seed or a fresh word has size 3, whatever its number -/
def Split (r m : Nat) : Play Tag → Nat → Nat → Prop
  | .ret _, _, _ => True
  | .ask _ a k, q, c => 0 < q ∧ a.length ≤ r ∧ ∀ v, Split r m (k v) (q - 1) c
  | .shw x k, q, c | .dec x k, q, c => 0 < c ∧ x.sz ≤ m ∧ ∀ v, Split r m (k v) q (c - 1)
  | .test x y k, q, c => 0 < c ∧ x.sz ≤ m ∧ y.sz ≤ m ∧ ∀ v, Split r m (k v) q (c - 1)
variable {r m : Nat}
theorem Fit.sz {x} (h : Fit m x) : x.sz ≤ m := (sz_le x).1.trans h.le
theorem Split.sizes : ∀ (p : Play Tag) q c d z, Split r m p q c → q * (r + 2) + c * (2 * m + 2) ≤ d → c * (2 * m) ≤ z →
    Small p d ∧ HonestSize p z
  | .ret _, _, _, _, _, _, _, _ => ⟨trivial, trivial⟩
  | .ask _ a k, q + 1, c, d, z, h, l, l' => by
    have := h.2.1; rw [Nat.succ_mul] at l
    have i := fun v => Split.sizes _ q c (d - (a.length + 2)) z (h.2.2 v) (by omega) l'
    exact ⟨⟨by omega, fun v => (i v).1⟩, fun v => (i v).2⟩
  | .shw x k, q, c + 1, d, z, h, l, l' | .dec x k, q, c + 1, d, z, h, l, l' => by
    have := h.2.1; rw [Nat.succ_mul] at l l'
    have i := fun v => Split.sizes _ q c (d - (x.sz + 1)) (z - x.sz) (h.2.2 v) (by omega) (by omega)
    exact ⟨⟨by omega, fun v => (i v).1⟩, by omega, fun v => (i v).2⟩
  | .test x y k, q, c + 1, d, z, h, l, l' => by
    have := h.2.1; have := h.2.2.1; rw [Nat.succ_mul] at l l'
    have i := fun v => Split.sizes _ q c (d - (x.sz + y.sz + 2)) (z - (x.sz + y.sz)) (h.2.2.2 v) (by omega) (by omega)
    exact ⟨⟨by omega, fun v => (i v).1⟩, by omega, fun v => (i v).2⟩
  | .ask .., 0, _, _, _, h, _, _ | .shw .., _, 0, _, _, h, _, _ | .dec .., _, 0, _, _, h, _, _
  | .test .., _, 0, _, _, h, _, _ => absurd h.1 (Nat.lt_irrefl 0)
theorem Short.split : ∀ (p : Play Tag) n q c, Short m p n → n ≤ q → n ≤ c → Split m m p q c
  | .ret _, _, _, _, _, _, _ => trivial
  | .ask _ _ k, n + 1, q, c, h, a, b =>
    ⟨by omega, h.1.len, fun v => Short.split _ n _ _ (h.2 v) (by omega) (by omega)⟩
  | .shw _ k, n + 1, q, c, h, a, b | .dec _ k, n + 1, q, c, h, a, b =>
    ⟨by omega, h.1.sz, fun v => Short.split _ n _ _ (h.2 v) (by omega) (by omega)⟩
  | .test _ _ k, n + 1, q, c, h, a, b =>
    ⟨by omega, h.1.sz, h.2.1.sz, fun v => Short.split _ n _ _ (by cases v; exacts [h.2.2.2, h.2.2.1]) (by omega) (by omega)⟩
  | .ask .., 0, _, _, h, _, _ | .shw .., 0, _, _, h, _, _ | .dec .., 0, _, _, h, _, _ | .test .., 0, _, _, h, _, _ =>
    h.elim
end PrunedLedger
