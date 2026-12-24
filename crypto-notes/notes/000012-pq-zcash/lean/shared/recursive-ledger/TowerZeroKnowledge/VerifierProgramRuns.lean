import TowerProofs.MaskedSealSoundness
import TowerZeroKnowledge.TaggedProvers
/-! A verifier program with the prover's words beside it; its runs on a tape of words and coins, and against any strategy; three small logics. -/
open Finset Classical
set_option linter.unusedSectionVars false
namespace TowerProofs.ReferenceVerifier
open VO (cut)
/-- m = the prover's message; tst = a test that only the prover makes (nothing is released if it fails) -/
inductive AP (α : Type) | ret (a : α) | rej | rcv (n : ℕ) (m : ℕ → Q) (k : (ℕ → Q) → AP α) | ch (g : ℕ) (k : Q → AP α) | chv (n : ℕ) (k : (Fin n → Q) → AP α) | tst (p : Prop) (k : AP α)
variable {α β γ Θ : Type}
namespace VP
theorem assoc (p : VP α) (f : α → VP β) (g : β → VP γ) : (p.bind f).bind g = p.bind fun a => (f a).bind g := by induction p <;> simp only [bind, *]
/-- result and next place of a run on the tape Z -/
def out (Z : ℕ → Q) : VP α → ℕ → Option (α × ℕ)
  | ret a, o => some (a, o) | rej, _ => none | rcv n k, o => out Z (k (cut Z o n)) (o + n) | ch _ k, o => out Z (k (Z o)) (o + 1) | chv n k, o => out Z (k fun i => Z (o + i)) (o + n)
theorem out_bind (Z) (p : VP α) (f : α → VP β) (o) : out Z (p.bind f) o = (out Z p o).bind fun x => out Z (f x.1) x.2 := by induction p generalizing o <;> simp only [bind, out, *] <;> rfl
/-- the coins in v are those that S draws; v ends with the run -/
def cns (S : List Q → Option (ℕ → Q)) (v : List Q) : VP α → ℕ → Prop
  | ret _, o => v.length = o | rej, _ => False
  | rcv n k, o => o + n ≤ v.length ∧ cns S v (k (cut (v.getD · 0) o n)) (o + n)
  | ch _ k, o => ∃ w, S (v.take o) = some w ∧ (o + 1 ≤ v.length ∧ ∀ i < 1, v.getD (o + i) 0 = w i) ∧ cns S v (k (v.getD o 0)) (o + 1)
  | chv n k, o => ∃ w, S (v.take o) = some w ∧ (o + n ≤ v.length ∧ ∀ i < n, v.getD (o + i) 0 = w i) ∧ cns S v (k fun i => v.getD (o + i) 0) (o + n)
end VP
namespace AP
open VP (out out_bind cns)
def bind : AP α → (α → AP β) → AP β
  | ret a, f => f a | rej, _ => rej | rcv n m k, f => rcv n m fun w => (k w).bind f | ch g k, f => ch g fun x => (k x).bind f | chv n k, f => chv n fun x => (k x).bind f | tst p k, f => tst p (k.bind f)
/-- the verifier -/
def er : AP α → VP α
  | ret a => .ret a | rej => .rej | rcv n _ k => .rcv n fun w => er (k w) | ch g k => .ch g fun x => er (k x) | chv n k => .chv n fun x => er (k x) | tst _ k => er k
/-- The view: all words and coins of a released run; S maps the view so far to the next coins or gives up (all hashing and grinding are inside S) -/
noncomputable def play (S : List Q → Option (ℕ → Q)) : AP α → List Q → Option (List Q)
  | ret _, h => some h | rej, _ => none
  | rcv n m k, h => play S (k (trunc n m)) (h ++ PT.vec n m)
  | ch _ k, h => (S h).bind fun w => play S (k (w 0)) (h ++ PT.vec 1 w)
  | chv n k, h => (S h).bind fun w => play S (k fun i => w i) (h ++ PT.vec n w)
  | tst p k, h => if p then play S k h else none
/-- the words on the tape are the prover's -/
def ok (Z : ℕ → Q) : AP α → ℕ → Prop
  | ret _, _ => True | rej, _ => False
  | rcv n m k, o => (∀ i < n, Z (o + i) = m i) ∧ ok Z (k (cut Z o n)) (o + n)
  | ch _ k, o => ok Z (k (Z o)) (o + 1) | chv n k, o => ok Z (k fun i => Z (o + i)) (o + n) | tst p k, o => p ∧ ok Z k o
theorem er_bind (p : AP α) (f : α → AP β) : er (p.bind f) = (er p).bind fun a => er (f a) := by induction p <;> simp only [bind, er, VP.bind, *]
theorem ok_bind {Z} {p : AP α} {f : α → AP β} {o} : ok Z (p.bind f) o ↔ ok Z p o ∧ ∃ x, out Z (er p) o = some x ∧ ok Z (f x.1) x.2 := by
  induction p generalizing o <;> simp [bind, ok, er, out, and_assoc, *]
theorem pre_vec {h v : List Q} {n} {m : ℕ → Q} : h ++ PT.vec n m <+: v ↔ h <+: v ∧ h.length + n ≤ v.length ∧ ∀ i < n, v.getD (h.length + i) 0 = m i := by
  refine ⟨fun ⟨t, e⟩ => e ▸ ⟨⟨_, (List.append_assoc ..).symm⟩, by simp [PT.vec], fun i l => by simp [PT.vec, List.getElem?_append_right, List.getElem?_append_left, l]⟩, fun ⟨⟨t, e⟩, a, b⟩ => ?_⟩
  subst e; rw [List.prefix_append_right_inj, List.prefix_iff_eq_take]; simp only [List.length_append] at a
  exact List.ext_getElem (by simp [PT.vec]; omega) fun i u _ => by
    have u : i < n := by simpa [PT.vec] using u
    have := b i u; simp [List.getElem?_append_right, show i < t.length by omega] at this; simp [PT.vec, this]
theorem play_iff {S v} (p : AP α) : ∀ h, play S p h = some v ↔ h <+: v ∧ ok (v.getD · 0) p h.length ∧ cns S v (er p) h.length := by
  have l : ∀ (h : List Q) n m, (h ++ PT.vec n m).length = h.length + n := by simp [PT.vec]
  induction p with
  | ret => exact fun h => ⟨fun e => by cases e; exact ⟨List.prefix_rfl, trivial, rfl⟩, fun e => congrArg _ (e.1.eq_of_length e.2.2.symm)⟩
  | rej => simp [play, ok]
  | tst p k i => intro h; simp only [play, ok, er]; split <;> simp [*]
  | rcv n m k i =>
    intro h; simp only [play, ok, er, cns, i, l, pre_vec]
    have : (∀ i < n, v.getD (h.length + i) 0 = m i) → trunc n m = cut (v.getD · 0) h.length n := fun e => funext fun i => by unfold trunc cut; split <;> simp only [*]
    exact ⟨fun ⟨⟨a, b, c⟩, d⟩ => by rw [this c] at d; exact ⟨a, ⟨c, d.1⟩, b, d.2⟩, fun ⟨a, ⟨c, d⟩, b, e⟩ => by rw [this c]; exact ⟨⟨a, b, c⟩, d, e⟩⟩
  | ch g k i =>
    intro h; simp only [play, ok, er, cns, i, l, pre_vec, Option.bind_eq_some_iff]
    exact ⟨fun ⟨w, s, ⟨a, b⟩, d⟩ => by rw [← b.2 0 one_pos] at d; exact ⟨a, d.1, w, List.prefix_iff_eq_take.1 a ▸ s, b, d.2⟩, fun ⟨a, d, w, s, b, e⟩ => ⟨w, (List.prefix_iff_eq_take.1 a).symm ▸ s, ⟨a, b⟩, by rw [← b.2 0 one_pos]; exact ⟨d, e⟩⟩⟩
  | chv n k i =>
    intro h; simp only [play, ok, er, cns, i, l, pre_vec, Option.bind_eq_some_iff]
    have : ∀ w : ℕ → Q, (∀ i < n, v.getD (h.length + i) 0 = w i) → (fun i : Fin n => w i) = fun i : Fin n => v.getD (h.length + i) 0 := fun w e => funext fun i => (e i i.2).symm
    exact ⟨fun ⟨w, s, ⟨a, b⟩, d⟩ => by rw [this w b.2] at d; exact ⟨a, d.1, w, List.prefix_iff_eq_take.1 a ▸ s, b, d.2⟩, fun ⟨a, d, w, s, b, e⟩ => ⟨w, (List.prefix_iff_eq_take.1 a).symm ▸ s, ⟨a, b⟩, by rw [this w b.2]; exact ⟨d, e⟩⟩⟩
/-- equal laws on every tape give equal laws of the view against every strategy -/
theorem view_eq {Ω : Type} [Fintype Ω] {A B : Ω → AP α} {V} (a : ∀ ω, er (A ω) = V) (b : ∀ ω, er (B ω) = V) {E F : Ω → Prop} (h : ∀ Z, (pr fun ω => ok Z (A ω) 0 ∧ E ω) = pr fun ω => ok Z (B ω) 0 ∧ F ω) (S v) :
    (pr fun ω => play S (A ω) [] = some v ∧ E ω) = pr fun ω => play S (B ω) [] = some v ∧ F ω := by
  simp only [play_iff, a, b, List.nil_prefix, true_and, List.length_nil]; by_cases c : cns S v V 0 <;> simp only [c, and_true, and_false, false_and, h]
theorem pr_shift {Ω : Type} [Fintype Ω] [AddGroup Ω] {P : Θ → Ω → Prop} (e : ∀ τ τ' a, P τ a → ∃ b, P τ' b) (s : ∀ τ τ' a b c, P τ a → P τ b → P τ' c → P τ' (a + b + c)) (τ τ') : pr (P τ) = pr (P τ') := by
  have : ∀ τ τ', #{a | P τ a} ≤ #{a | P τ' a} := fun τ τ' => by
    by_cases n : ∃ b, P τ b; swap; rw [filter_false_of_mem fun a _ x => n ⟨a, x⟩]; exact Nat.zero_le _
    obtain ⟨b, x⟩ := n; obtain ⟨c, y⟩ := e τ τ' b x
    exact card_le_card_of_injOn (· + b + c) (fun a m => by simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at m ⊢; exact s _ _ _ _ _ m x y) fun _ _ _ _ z => by simpa using z
  unfold pr; rw [(this τ τ').antisymm (this τ' τ)]
/-- completeness: every released run ends in φ -/
def Cmp (φ : α → Prop) : AP α → Prop
  | ret a => φ a | rej => True | rcv n m k => ∀ w, (∀ i < n, w i = m i) → Cmp φ (k w) | ch _ k => ∀ x, Cmp φ (k x) | chv _ k => ∀ x, Cmp φ (k x) | tst p k => p → Cmp φ k
theorem Cmp.bind {φ ψ} {p : AP α} {f : α → AP β} (a : Cmp φ p) (b : ∀ x, φ x → Cmp ψ (f x)) : Cmp ψ (p.bind f) := by
  induction p with
  | ret => exact b _ a
  | rej => trivial
  | rcv _ _ _ i => exact fun w e => i w (a w e)
  | ch _ _ i | chv _ _ i => exact fun w => i w (a w)
  | tst _ _ i => exact fun e => i (a e)
theorem bind_ret (p : AP α) : p.bind ret = p := by induction p <;> simp only [bind, *]
theorem Cmp.mono {φ ψ} {p : AP α} (a : Cmp φ p) (b : ∀ x, φ x → ψ x) : Cmp ψ p := p.bind_ret ▸ a.bind b
theorem Cmp.out {φ Z x} {p : AP α} (a : Cmp φ p) : ∀ {o}, ok Z p o → out Z (er p) o = some x → φ x.1 := by
  induction p with
  | ret => intro _ _ e; cases e; exact a
  | rej => nofun
  | rcv _ _ _ i => exact fun u => i _ (a _ fun j l => (if_pos l).trans (u.1 j l)) u.2
  | ch _ _ i | chv _ _ i => exact i _ (a _)
  | tst _ _ i => exact fun u => i (a u.1) u.2
/-- whatever the table τ', one value of the pads r - 1 (if r > 0) and j .. nx - 1 gives the words of a released run -/
def Tri (V : VP α) (A : Θ → (ℕ → Q) → AP α) (r j : ℕ) (nx : α → ℕ) : Prop := (∀ τ d, er (A τ d) = V) ∧
  ∀ Z o τ d, ok Z (A τ d) o → ∃ x, out Z V o = some x ∧ j ≤ nx x.1 ∧ ∀ τ', ∃ e : ℕ → Q, ∀ d', ok Z (A τ' d') o ↔ ∀ i, i + 1 = r ∨ j ≤ i ∧ i < nx x.1 → d' i = e i
variable {V : VP α} {A : Θ → (ℕ → Q) → AP α} {r j : ℕ} {nx : α → ℕ}
theorem Tri.ret {a} (e : nx a = j) : Tri (.ret a) (fun (_ : Θ) _ => ret a) 0 j nx := ⟨fun _ _ => rfl, fun _ _ _ _ _ => ⟨_, rfl, e.ge, fun _ => ⟨0, fun _ => ⟨fun _ _ u => by dsimp only at u; omega, fun _ => trivial⟩⟩⟩⟩
theorem Tri.rej : Tri (.rej) (fun (_ : Θ) _ => rej) r j nx := ⟨fun _ _ => rfl, nofun⟩
theorem Tri.ch {g k} {K : Θ → _ → Q → AP α} (h : ∀ x, Tri (k x) (K · · x) r j nx) : Tri (.ch g k) (fun τ d => ch g (K τ d)) r j nx := ⟨fun τ d => congrArg _ (funext fun x => (h x).1 τ d), fun Z o => (h _).2 Z _⟩
theorem Tri.tst {p} (e : ∀ τ d, er (A τ d) = V) (h : p → Tri V A r j nx) : Tri V (fun τ d => tst p (A τ d)) r j nx :=
  ⟨e, fun Z o τ d u => ((h u.1).2 Z o τ d u.2).imp fun _ => .imp_right (.imp_right fun y τ' => (y τ').imp fun _ z d' => (and_iff_right u.1).trans (z d'))⟩
theorem Tri.bind {F : α → VP β} {G : Θ → _ → α → AP β} {ny} (a : Tri V A r j nx) (c : r ≤ j) (b : ∀ x, Tri (F x) (G · · x) 0 (nx x) ny) : Tri (V.bind F) (fun τ d => (A τ d).bind (G τ d)) r j ny := by
  refine ⟨fun τ d => by rw [er_bind, a.1]; exact congrArg _ (funext fun x => (b x).1 τ d), fun Z o τ d u => ?_⟩
  obtain ⟨u, x, e, v⟩ := ok_bind.1 u; obtain ⟨_, e', l, p⟩ := a.2 Z o τ d u; rw [a.1, e'] at e; cases e
  obtain ⟨y, f, l', q⟩ := (b _).2 Z _ τ d v
  refine ⟨y, by rw [out_bind, e']; exact f, l.trans l', fun τ' => ?_⟩
  obtain ⟨s, p⟩ := p τ'; obtain ⟨t, q⟩ := q τ'
  refine ⟨fun i => if i < nx x.1 then s i else t i, fun d' => ?_⟩
  simp only [ok_bind, a.1, e', Option.some.injEq, exists_eq_left', p, q]
  exact ⟨fun z i c => by split; exacts [z.1 i (by omega), z.2 i (by omega)], fun z => ⟨fun i c => (z i (by omega)).trans (if_pos (by omega)), fun i c => (z i (by omega)).trans (if_neg (by omega))⟩⟩
/-- b words, each plus the next pad, that read pad r - 1 only; then clear words that all tables share -/
theorem Tri.pad {n k} (b) {μ : Θ → _ → ℕ → Q} {K : Θ → _ → _ → AP α} (l : b ≤ n) (c : r ≤ j) (h1 : ∀ τ d d', (∀ i, i + 1 = r → d i = d' i) → ∀ i < b, μ τ d i + d (j + i) = μ τ d' i + d' (j + i))
    (h2 : ∀ τ d τ' d', ∀ i < n, b ≤ i → μ τ d i = μ τ' d' i) (h : ∀ w, Tri (k w) (K · · w) r (j + b) nx) : Tri (.rcv n k) (fun τ d => rcv n (μ τ d) (K τ d)) r j nx := by
  refine ⟨fun τ d => congrArg _ (funext fun x => (h x).1 τ d), fun Z o τ d u => ((h _).2 Z _ τ d u.2).imp fun x y => ⟨y.1, by omega, fun τ' => ?_⟩⟩
  obtain ⟨e, p⟩ := y.2.2 τ'; have := y.2.1
  refine ⟨fun i => if j ≤ i ∧ i < j + b then Z (o + (i - j)) + μ τ' e (i - j) + e i else e i, fun d' => (and_congr_right' (p d')).trans ⟨fun z i c => ?_, fun z => ?_⟩⟩
  · dsimp only; split; swap; exact z.2 i (by omega)
    have := h1 τ' d' e (fun i c => z.2 i (.inl c)) (i - j) (by omega); rw [show j + (i - j) = i by omega] at this
    rw [z.1 _ (by omega), add_assoc, ← this, CharTwo.add_cancel_left]
  have c : ∀ i, i + 1 = r ∨ j + b ≤ i ∧ i < nx x.1 → d' i = e i := fun i c => (z i (by omega)).trans (if_neg (by omega))
  refine ⟨fun i m => ?_, c⟩
  by_cases t : i < b; swap; rw [u.1 i m]; exact h2 _ _ _ _ _ m (not_lt.1 t)
  have := h1 τ' d' e (fun i u => c i (.inl u)) i t
  rw [(z (j + i) (by omega)).trans (if_pos (by omega)), Nat.add_sub_cancel_left] at this
  linear_combination this - μ τ' d' i * two0 (K := Q)
/-- a clear word that holds pad t -/
theorem Tri.clr {k t x} {a : Θ → Q} {K : Θ → _ → _ → AP α} (l : t < j) (n : x ≠ 0) (h : ∀ w, Tri (k w) (K · · w) 0 j nx) : Tri (.rcv 1 k) (fun τ d => rcv 1 (fun _ => a τ + x * d t) (K τ d)) (t + 1) j nx := by
  refine ⟨fun τ d => congrArg _ (funext fun x => (h x).1 τ d), fun Z o τ d u => ((h _).2 Z _ τ d u.2).imp fun y => .imp_right (.imp_right fun z τ' => ?_)⟩
  obtain ⟨e, p⟩ := z τ'
  refine ⟨fun i => if i = t then (Z o - a τ') / x else e i, fun d' => (and_congr_right' (p d')).trans ⟨fun z i c => ?_, fun z => ⟨fun i m => ?_, fun i c => (z i (by omega)).trans (if_neg (by omega))⟩⟩⟩
  · dsimp only; split; swap; exact z.2 i (by omega)
    rw [show Z o = _ from z.1 0 one_pos, ‹i = t›]; field_simp; ring
  · rw [show i = 0 by omega, (z t (.inl rfl)).trans (if_pos rfl), add_zero]; field_simp; ring
theorem Tri.close (h : Tri V A (j + 1) (j + 1) nx) : Tri V A 0 j nx :=
  ⟨h.1, fun Z o τ d u => (h.2 Z o τ d u).imp fun _ y => ⟨y.1, by omega, fun τ' => (y.2.2 τ').imp fun _ z d' => (z d').trans (forall_congr' fun i => imp_congr_left (by have := y.2.1; omega))⟩⟩
/-- the words of D are the sum of those of A, B, C -/
def Af3 (A B C D : AP α) : Prop := (er B = er A ∧ er C = er A ∧ er D = er A) ∧ ∀ Z o, ok Z A o → ok Z B o → ok Z C o → ok Z D o
theorem Af3.rfl {A : AP α} : Af3 A A A A := ⟨⟨.refl _, .refl _, .refl _⟩, fun _ _ _ _ => id⟩
theorem Af3.bind {A B C D : AP α} {E F G H : α → AP β} (a : Af3 A B C D) (b : ∀ x, Af3 (E x) (F x) (G x) (H x)) : Af3 (A.bind E) (B.bind F) (C.bind G) (D.bind H) := by
  refine ⟨by simp only [er_bind, a.1, fun x => (b x).1, and_self], fun Z o => ?_⟩
  simp only [ok_bind, a.1]; rintro ⟨p, x, e, u⟩ ⟨q, _, e', v⟩ ⟨r, _, e'', w⟩; cases e.symm.trans e'; cases e.symm.trans e''
  exact ⟨a.2 _ _ p q r, x, e, (b _).2 _ _ u v w⟩
theorem Af3.rcv {n a b c d} {E F G H : _ → AP α} (m : ∀ i < n, d i = a i + b i + c i) (h : ∀ x, Af3 (E x) (F x) (G x) (H x)) : Af3 (rcv n a E) (rcv n b F) (rcv n c G) (rcv n d H) :=
  ⟨by simp only [er, fun x => (h x).1, and_self], fun Z o p q r => ⟨fun i l => by rw [m i l, ← p.1 i l, ← q.1 i l, ← r.1 i l, CharTwo.add_self_eq_zero, zero_add], (h _).2 _ _ p.2 q.2 r.2⟩⟩
theorem Af3.ch {g} {E F G H : _ → AP α} (h : ∀ x, Af3 (E x) (F x) (G x) (H x)) : Af3 (ch g E) (ch g F) (ch g G) (ch g H) := ⟨by simp only [er, fun x => (h x).1, and_self], fun _ _ => (h _).2 _ _⟩
theorem Af3.chv {g} {E F G H : _ → AP α} (h : ∀ x, Af3 (E x) (F x) (G x) (H x)) : Af3 (chv g E) (chv g F) (chv g G) (chv g H) := ⟨by simp only [er, fun x => (h x).1, and_self], fun _ _ => (h _).2 _ _⟩
theorem Af3.tst {p} {A B C D : AP α} (h : Af3 A B C D) : Af3 (tst p A) (tst p B) (tst p C) (tst p D) := ⟨h.1, fun _ _ a b c => ⟨a.1, h.2 _ _ a.2 b.2 c.2⟩⟩
end AP
end TowerProofs.ReferenceVerifier
