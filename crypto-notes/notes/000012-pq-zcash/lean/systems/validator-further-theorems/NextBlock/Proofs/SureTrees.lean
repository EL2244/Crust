import Acceptance.AcceptanceProofs.Goes
/-! From ANY log g and on all answers, t ends in Φ within n calls, or on the way its marks hold a pair or the log meets B. -/
open Classical
set_option linter.deprecated false
namespace ByteValidator
open TapeTheorems _root_.ByteValidator.Core
variable {α β : Type}
def Q.Sure (B : Log → Prop) (Φ : α → Log → List Mark → Prop) : Q α → ℕ → Log → List Mark → Prop
  | .done x, _, g, ms => (Stl ms ∨ B g) ∨ Φ x g ms
  | .ask .., 0, g, ms => Stl ms ∨ B g
  | .ask p m k, n + 1, g, ms => (Stl ms ∨ B g) ∨ ∀ a, (k ((g p).getD a)).Sure B Φ n (g.put p a) (ms ++ m.toList)
variable {B : Log → Prop} {Φ Φ' : α → Log → List Mark → Prop} {Ψ : β → Log → List Mark → Prop} {t : Q α} {n n' : ℕ} {g : Log} {ms : List Mark}
theorem Q.Goes.nonneg {S} : ∀ {t n g ms ε}, Goes S Φ t n g ms ε → 0 ≤ ε
  | .done _, _, _, _, _, h => (ind_nonneg _).trans h
  | .ask .., 0, _, _, _, h => (ind_nonneg _).trans h
  | .ask .., _ + 1, _, _, _, h => h.elim (ind_nonneg _).trans fun ⟨_, _, v, w⟩ => (((U Ans).E_const 0).ge.trans (Law.E_mono _ fun a => nonneg (w a))).trans v
theorem of_ind {p : Prop} (h : ind (¬ p) ≤ 0) : p := by_contra fun q => by rw [ind_pos q] at h; linarith
/-- What cannot fail is sure. -/
theorem Q.Goes.toSure {S} : ∀ {t n g ms}, Goes S Φ t n g ms 0 → t.Sure B Φ n g ms
  | .done _, _, _, _, h => (of_ind h).imp_left .inl
  | .ask .., 0, _, _, h => .inl (of_ind h)
  | .ask .., _ + 1, _, _, h => h.imp (.inl <| of_ind ·) fun ⟨_, e, v, w⟩ a => toSure <| (w a).le le_rfl <| by
      rw [E_eq, div_le_iff₀ (by exact_mod_cast Fintype.card_pos), zero_mul] at v
      exact (Finset.single_le_sum (fun b _ => (w b).nonneg) (Finset.mem_univ a)).trans v
namespace Q.Sure
theorem stop (x : Stl ms ∨ B g) : ∀ t n, Sure B Φ t n g ms
  | .done _, _ => .inl x
  | .ask .., 0 => x
  | .ask .., _ + 1 => .inl x
theorem here {x} (h : Φ x g ms) : Sure B Φ (.done x) n g ms := .inr h
theorem le : ∀ {t n n' g ms}, Sure B Φ t n g ms → n ≤ n' → Sure B Φ t n' g ms
  | .done _, _, _, _, _, x, _ => x
  | .ask .., 0, _, _, _, x, _ => stop x _ _
  | .ask .., _ + 1, _ + 1, _, _, x, l => x.imp_right fun w a => le (w a) (by omega)
theorem wide {B' : Log → Prop} (h : ∀ g, B g → B' g) : ∀ {t n g ms}, Sure B Φ t n g ms → Sure B' Φ t n g ms
  | .done _, _, _, _, x => x.imp_left (.imp_right (h _))
  | .ask .., 0, _, _, x => x.imp_right (h _)
  | .ask .., _ + 1, _, _, x => x.imp (.imp_right (h _)) fun w a => wide h (w a)
theorem bind0 {f : α → Q β} : ∀ {t n g ms}, Sure B Φ t n g ms →
    (∀ x h ms', g.Le h → ms ⊆ ms' → Φ x h ms' → Sure B Ψ (f x) n' h ms') → Sure B Ψ (t.bind f) (n' + n) g ms
  | .done x, _, g, ms, h, t => h.elim (stop · _ _) fun q => (t x g ms (.refl g) (fun _ => id) q).le (by omega)
  | .ask .., 0, _, _, h, _ => stop h _ _
  | .ask p .., _ + 1, g, _, h, t => h.imp_right fun w b => bind0 (w b) fun x h ms' y z => t x h ms' ((g.le_put p b).trans y) fun _ u => z (List.mem_append_left _ u)
theorem bind {f : α → Q β} (x : Sure B Φ t n g ms) (h : ∀ x h ms', g.Le h → ms ⊆ ms' → Φ x h ms' → Sure B Ψ (f x) n' h ms') :
    Sure B Ψ (t.bind f) (n + n') g ms := Nat.add_comm n n' ▸ bind0 x h
theorem mono (x : Sure B Φ t n g ms) (q : ∀ x h ms', g.Le h → ms ⊆ ms' → Φ x h ms' → Φ' x h ms') : Sure B Φ' t n g ms :=
  Goes.bind_done t ▸ x.bind (n' := 0) fun x h m a b c => here (q x h m a b c)
theorem ask {p m k} (h : ∀ a h, g.Le h → h p = some a → Sure B Φ (k a) n h (ms ++ m.toList)) : Sure B Φ (.ask p m k) (n + 1) g ms :=
  .inr fun a => h _ _ (g.le_put p a) (Goes.put_get g p a)
theorem chain {a m e} : ∀ k i f r c p d o g, (∀ h z, g.Le h → gbGo h a k i f r c p d o = some z → Sure B Φ (.ask z.1 m e) n h ms) →
    Sure B Φ (chainQ a m e k i f r c p d) (n + k) g ms
  | 0, _, _, _, _, _, _, _, g, t => t g _ (.refl g) rfl
  | k + 1, _, _, _, _, _, _, o, _, t => ask fun y h x v => (List.append_nil ms).symm ▸ chain k _ _ _ _ _ _ (_ :: o) h fun h' z x' w =>
      t h' z (x.trans x') (by rw [gbGo, x' _ _ v]; exact w)
/-- All calls of a long input. -/
theorem whole {a ro d m e} (t : ∀ h z y, g.Le h → gb h a (role ro) d = some z → h z.1 = some y → Sure B Φ (e y) n h (ms ++ m.toList)) :
    Sure B Φ (callQ a ro d m e) (n + 1 + d.length / 80) g ms :=
  (chain _ _ _ _ _ _ _ [] g fun _ z x v => ask fun y h x' w => t h z y (x.trans x') ((Sq.gb' _ _ _).mono x' v) w).le (by omega)
end Q.Sure
/-- φ bounds the chance of B; a call adds at most δ. -/
structure Pot (B : Log → Prop) (φ : Log → ℝ) (δ : ℝ) : Prop where
  pos : ∀ g, 0 ≤ φ g
  one : ∀ g, B g → 1 ≤ φ g
  step : ∀ (g : Log) p, (U Ans).E (fun a => φ (g.put p a)) ≤ φ g + δ
end ByteValidator
