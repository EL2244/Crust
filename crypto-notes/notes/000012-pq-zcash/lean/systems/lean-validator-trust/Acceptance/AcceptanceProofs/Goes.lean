import Acceptance.AcceptanceProofs.Reach
import Authority.AuthorityProofs.Tree
/-! Explicit trees: from the log g and marks ms, t ends in Φ within n calls, all in S, or its marks hold a pair, but for chance ε. -/
open Finset Classical
set_option linter.deprecated false
namespace ByteValidator
open TapeTheorems _root_.ByteValidator.Core
def Stl (ms : List Mark) : Prop := Pair (·.take 60) fun s => ∃ n ∈ ms, s = n.c1
theorem Stl.mono {ms ms'} (h : ms ⊆ ms') : Stl ms → Stl ms' := Pair.mono fun _ => .imp fun _ => .imp_left (@h _)
variable {α β : Type}
def Q.Goes (S : Pt → Prop) (Φ : α → Log → List Mark → Prop) : Q α → ℕ → Log → List Mark → ℝ → Prop
  | .done x, _, g, ms, ε => ind (¬ (Stl ms ∨ Φ x g ms)) ≤ ε
  | .ask .., 0, _, ms, ε => ind (¬ Stl ms) ≤ ε
  | .ask p m k, n + 1, g, ms, ε => ind (¬ Stl ms) ≤ ε ∨
    S p ∧ ∃ e : Ans → ℝ, (U Ans).E e ≤ ε ∧ ∀ a, (k ((g p).getD a)).Goes S Φ n (g.put p a) (ms ++ m.toList) (e a)
namespace Q.Goes
variable {S S' : Pt → Prop} {Φ Φ' : α → Log → List Mark → Prop} {Ψ : β → Log → List Mark → Prop} {t : Q α} {n n' : ℕ} {g : Log} {ms : List Mark} {ε ε' : ℝ}
theorem stop (x : ind (¬ Stl ms) ≤ ε) : ∀ t n, Goes S Φ t n g ms ε
  | .done _, _ => (ind_mono (mt .inl)).trans x
  | .ask .., 0 => x
  | .ask .., _ + 1 => .inl x
theorem stl (x : Stl ms) (e : 0 ≤ ε) : Goes S Φ t n g ms ε := stop ((ind_neg (not_not.2 x)).trans_le e) _ _
theorem one : Goes S Φ t n g ms 1 := stop (ind_le_one _) _ _
theorem here {x} (h : Φ x g ms) : Goes S Φ (.done x) n g ms 0 := (ind_neg (not_not.2 (.inr h))).le
theorem le : ∀ {t n n' g ms ε ε'}, Goes S Φ t n g ms ε → n ≤ n' → ε ≤ ε' → Goes S Φ t n' g ms ε'
  | .done _, _, _, _, _, _, _, x, _, e => le_trans x e
  | .ask .., 0, _, _, _, _, _, x, _, e => stop (le_trans x e) _ _
  | .ask .., _ + 1, _ + 1, _, _, _, _, x, l, e => x.imp (le_trans · e) fun ⟨s, f, v, w⟩ => ⟨s, f, v.trans e, fun a => le (w a) (by omega) le_rfl⟩
theorem bind0 {f : α → Q β} (s : ∀ p, S p → S' p) (e0 : 0 ≤ ε') : ∀ {t n g ms ε}, Goes S Φ t n g ms ε →
    (∀ x h ms', Grow S g h → ms ⊆ ms' → Φ x h ms' → Goes S' Ψ (f x) n' h ms' ε') → Goes S' Ψ (t.bind f) (n' + n) g ms (ε + ε')
  | .done x, _, g, ms, _, h, t => by
    by_cases q : Φ x g ms
    · exact (t x g ms (.refl g) (fun _ => id) q).le (by omega) (le_add_of_nonneg_left ((ind_nonneg _).trans h))
    · exact stop (((ind_mono fun a b => b.elim a q).trans h).trans (le_add_of_nonneg_right e0)) _ _
  | .ask .., 0, _, _, _, h, _ => stop (le_trans h (le_add_of_nonneg_right e0)) _ _
  | .ask p .., _ + 1, _, _, _, h, t => h.imp (le_trans · (le_add_of_nonneg_right e0)) fun ⟨a, e, v, w⟩ => ⟨s p a, fun b => e b + ε',
      by rw [Law.E_add, Law.E_const]; linarith, fun b => bind0 s e0 (w b) fun x h ms' y z => t x h ms' ((Grow.put a b).trans y) fun _ u => z (List.mem_append_left _ u)⟩
theorem bind {f : α → Q β} (x : Goes S Φ t n g ms ε) (s : ∀ p, S p → S' p) (e0 : 0 ≤ ε')
    (h : ∀ x h ms', Grow S g h → ms ⊆ ms' → Φ x h ms' → Goes S' Ψ (f x) n' h ms' ε') : Goes S' Ψ (t.bind f) (n + n') g ms (ε + ε') := Nat.add_comm n n' ▸ bind0 s e0 x h
theorem sure {f : α → Q β} (x : Goes S Φ t n g ms 0) (s : ∀ p, S p → S' p) (e0 : 0 ≤ ε')
    (h : ∀ x h ms', Grow S g h → ms ⊆ ms' → Φ x h ms' → Goes S' Ψ (f x) n' h ms' ε') : Goes S' Ψ (t.bind f) (n + n') g ms ε' := (x.bind s e0 h).le le_rfl (zero_add _).le
theorem bind_done : ∀ t : Q α, t.bind .done = t
  | .done _ => rfl
  | .ask _ _ k => congrArg _ (funext fun a => bind_done (k a))
theorem mono (x : Goes S Φ t n g ms ε) (s : ∀ p, S p → S' p) (q : ∀ x h ms', Grow S g h → ms ⊆ ms' → Φ x h ms' → Φ' x h ms') : Goes S' Φ' t n g ms ε :=
  bind_done t ▸ (x.bind (n' := 0) s le_rfl fun x h m a b c => here (q x h m a b c)).le le_rfl (add_zero _).le
theorem put_get (g : Log) (p a) : g.put p a p = some ((g p).getD a) := by rw [Log.put, if_pos rfl]; cases g p <;> rfl
/-- One call, whatever its answer. -/
theorem ask {p m k} (s : S p) (h : ∀ a h, Grow (· = p) g h → h p = some a → Goes S Φ (k a) n h (ms ++ m.toList) ε) : Goes S Φ (.ask p m k) (n + 1) g ms ε :=
  .inr ⟨s, fun _ => ε, (Law.E_const _ _).le, fun a => h _ _ (.put (S := (· = p)) rfl a) (put_get g p a)⟩
/-- One new call. -/
theorem new {p m k} (s : S p) (u : g p = none) (e : Ans → ℝ) (v : (U Ans).E e ≤ ε) (h : ∀ a, Goes S Φ (k a) n (g.put p a) (ms ++ m.toList) (e a)) :
    Goes S Φ (.ask p m k) (n + 1) g ms ε := .inr ⟨s, e, v, fun a => by rw [u]; exact h a⟩
theorem chain {a m e} (s : ∀ p, Inn a p → S p) : ∀ k i f r c p d o g, f < 2 → (∀ h z, Grow (Inn a) g h → gbGo h a k i f r c p d o = some z → Goes S Φ (.ask z.1 m e) n h ms ε) →
    Goes S Φ (chainQ a m e k i f r c p d) (n + k) g ms ε
  | 0, _, _, _, _, _, _, _, g, _, t => t g _ (.refl g) rfl
  | k + 1, i, f, r, c, p, d, o, g, l, t => have u : Inn a (gpt a f r i c p) := ⟨rfl, (Nat.mod_le _ _).trans_lt l⟩
    ask (s _ u) fun y h x v => (List.append_nil ms).symm ▸ chain s k _ _ _ _ _ _ (_ :: o) h (by decide) fun h' z x' w =>
      t h' z ((x.mono fun _ e => e ▸ u).trans x') (by rw [gbGo, x'.1 _ _ v]; exact w)
/-- The inner calls of a long input; the last call is left. -/
theorem call {a ro d m e} (s : ∀ p, Inn a p → S p) (t : ∀ h z, Grow (Inn a) g h → gb h a (role ro) d = some z → Goes S Φ (.ask z.1 m e) n h ms ε) :
    Goes S Φ (callQ a ro d m e) (n + d.length / 80) g ms ε := (chain s _ _ _ _ _ _ _ [] g (by decide) t).le (by omega) le_rfl
theorem go_let {a} : ∀ {k i f r c p d o z}, gbGo g a k i f r c p d o = some z → Let a z.1
  | 0, _, _, _, _, _, _, _, _, h => Option.some.inj h ▸ rfl
  | _ + 1, _, _, _, _, _, _, _, _, h => let ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h; go_let h
/-- All calls of a long input, whatever the answers. -/
theorem whole {a ro d m e} (s : ∀ p, Let a p → S p) (t : ∀ h z y, Grow (Let a) g h → gb h a (role ro) d = some z → h z.1 = some y →
    Goes S Φ (e y) n h (ms ++ m.toList) ε) : Goes S Φ (callQ a ro d m e) (n + 1 + d.length / 80) g ms ε :=
  call (fun p u => s p u.1) fun _ z x v => ask (s _ (go_let v)) fun y h x' w =>
    t h z y ((x.mono fun _ u => u.1).trans (x'.mono fun _ e => e ▸ go_let v)) ((Sq.gb' _ _ _).mono x'.1 v) w
end Q.Goes
end ByteValidator
