import TowerProofs.DatabaseLemma
import TowerProofs.LazySampling
/-! Compilation of any family of IOPs under any hash layout that is binding and closed; many proofs, one log. -/
open Finset Classical
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype
namespace TowerProofs
noncomputable def pick {α : Type} (p : α → Prop) : Option α := if h : ∃ a, p a then some h.choose else none
theorem pick_spec {α : Type} {p : α → Prop} {a} (h : pick p = some a) : p a := by
  unfold pick at h; split_ifs at h with e; exact Option.some.inj h ▸ e.choose_spec
theorem pick_eq {α : Type} {p : α → Prop} {a} (h : p a) (u : ∀ b, p b → b = a) : pick p = some a := by
  have e : ∃ a, p a := ⟨a, h⟩
  rw [pick, dif_pos e, u _ e.choose_spec]
/-- one item of a transcript: a clear message, the root of a table, the cell of a coin -/
inductive Itm (Msg R Out : Type) | msg (m : Msg) | root (r : R) | coin (y : Out)
def roots {Msg R Out : Type} : List (Itm Msg R Out) → List R
  | [] => []
  | .root r :: t => r :: roots t
  | .msg _ :: t => roots t
  | .coin _ :: t => roots t
theorem roots_append {Msg R Out : Type} (a b : List (Itm Msg R Out)) : roots (a ++ b) = roots a ++ roots b := by
  induction a with
  | nil => rfl
  | cons x a ih => cases x <;> simp [roots, ih]
/-- A hash layout. X = statements (with key, format, rank). Chain B x tr z: with calls in B, the statement x and the
history tr lead to the coin input z. Opens B x l r i s: with calls in B, root r of table l opens to s at position i. -/
structure Fmt {In Out : Type} (σ : Sig In Out) (X Msg S : Type) where
  R : Type
  ptr : X → ℕ → R → σ.C → σ.Dg → Prop
  Chain : Log In Out → X → List (Itm Msg R Out) → In → Prop
  Opens : Log In Out → X → ℕ → R → ℕ → S → Prop
  chain_mono : ∀ {B B' x tr z}, (∀ e, B e → B' e) → Chain B x tr z → Chain B' x tr z
  opens_mono : ∀ {B B' x l r i s}, (∀ e, B e → B' e) → Opens B x l r i s → Opens B' x l r i s
  chain_cl : ∀ {B x tr z}, Chain B x tr z → Chain (σ.Reach B (σ.W z)) x tr z
  chain_ptr : ∀ {B x tr z l r}, Chain B x tr z → (roots tr)[l]? = some r → ∀ c d, ptr x l r c d → σ.Named B (σ.W z) c d
  chain_uniq : ∀ {B x x' tr tr' z}, ¬ σ.Col B → Chain B x tr z → Chain B x' tr' z → x = x' ∧ tr = tr'
  opens_cl : ∀ {B x l r i s}, Opens B x l r i s → Opens (σ.Reach B (ptr x l r)) x l r i s
  opens_uniq : ∀ {B x l r i s s'}, ¬ σ.Col B → Opens B x l r i s → Opens B x l r i s' → s = s'
namespace Fmt
variable {In Out X Msg S α : Type} {σ : Sig In Out} (F : Fmt σ X Msg S)
abbrev Tr := List (Itm Msg F.R Out)
/-- The compiled verifier accepts with output a: pre is the history, suf the rest of the transcript; every call is in B. -/
inductive Acc (B : Log In Out) (x : X) : IOP Msg Out S α → F.Tr → F.Tr → α → Prop
  | ret {a pre} : Acc B x (.ret a) pre [] a
  | send {n k pre m suf a} : Acc B x (k m) (pre ++ [.msg m]) suf a → Acc B x (.send n k) pre (.msg m :: suf) a
  | commit {n k pre r suf a} : Acc B x k (pre ++ [.root r]) suf a → Acc B x (.commit n k) pre (.root r :: suf) a
  | coin {n k pre z y suf a} : F.Chain B x pre z → B (z, y) → Acc B x (k y) (pre ++ [.coin y]) suf a → Acc B x (.coin n k) pre (.coin y :: suf) a
  | read {l i k pre r s suf a} : (roots pre)[l]? = some r → F.Opens B x l r i s → Acc B x (k s) pre suf a → Acc B x (.read l i k) pre suf a
theorem Acc.mono {B B' : Log In Out} (h : ∀ e, B e → B' e) {x} {p : IOP Msg Out S α} {pre suf a} (c : F.Acc B x p pre suf a) : F.Acc B' x p pre suf a := by
  induction c with
  | ret => exact .ret
  | send _ ih => exact .send ih
  | commit _ ih => exact .commit ih
  | coin a b _ ih => exact .coin (F.chain_mono h a) (h _ b) ih
  | read a b _ ih => exact .read a (F.opens_mono h b) ih
/-- the table that the log B holds under the root r -/
noncomputable def tab (B : Log In Out) (x : X) (l : ℕ) (r : F.R) : Tab S := fun i => pick (F.Opens (σ.Reach B (F.ptr x l r)) x l r i)
noncomputable def tabs (B : Log In Out) (x : X) (tr : F.Tr) : List (Tab S) := (roots tr).mapIdx (F.tab B x)
/-- off collisions the table is the set of all openings inside the log, so a walk of look-ups computes it -/
theorem tab_iff {B x l r i s} (h : ¬ σ.Col B) : F.tab B x l r i = some s ↔ F.Opens B x l r i s :=
  ⟨fun e => F.opens_mono (fun _ => Sig.Reach.mem) (pick_spec e), fun o => pick_eq (F.opens_cl o) fun _ o' =>
    F.opens_uniq h (F.opens_mono (fun _ => Sig.Reach.mem) o') o⟩
variable [Fintype Out] (ε : ℝ)
/-- replay the history; the cell y of the next coin leaves the safe set -/
def badAt (Φ : List (Tab S) → α → Prop) (τ : ℕ → F.R → Tab S) (y : Out) : IOP Msg Out S α → F.Tr → List (Tab S) → Prop
  | .ret _, _, _ => False
  | .rej, _, _ => False
  | .send _ k, tr, T => ∃ m t, tr = .msg m :: t ∧ badAt Φ τ y (k m) t T
  | .commit _ k, tr, T => ∃ r t, tr = .root r :: t ∧ badAt Φ τ y k t (T ++ [τ T.length r])
  | .coin n k, tr, T => (tr = [] ∧ (IOP.coin n k).Safe ε Φ T ∧ ¬ (k y).Safe ε Φ T) ∨ ∃ c t, tr = .coin c :: t ∧ badAt Φ τ y (k c) t T
  | .read l i k, tr, T => ∃ s, (T[l]?.bind fun u => u i) = some s ∧ badAt Φ τ y (k s) tr T
theorem card_mono {β} [Fintype β] {p q : β → Prop} {_ : DecidablePred p} {_ : DecidablePred q} (h : ∀ y, p y → q y) :
    (#{y | p y} : ℝ) ≤ #{y | q y} := Nat.cast_le.mpr (card_le_card fun y hy => by simp only [mem_filter, mem_univ, true_and] at hy ⊢; exact h y hy)
theorem card_of_ex {β} [Fintype β] {p : β → Prop} {_ : DecidablePred p} {e : ℝ} (he : 0 ≤ e) (h : ∀ y0, p y0 → (#{y | p y} : ℝ) ≤ e * Fintype.card β) :
    (#{y | p y} : ℝ) ≤ e * Fintype.card β := by
  by_cases c : ∃ y, p y
  · exact h _ c.choose_spec
  · rw [filter_false_of_mem fun y _ m => c ⟨y, m⟩, card_empty, Nat.cast_zero]; positivity
variable {ε}
theorem badAt_density (he : 0 ≤ ε) (Φ τ) (p : IOP Msg Out S α) (tr T) : (#{y | F.badAt ε Φ τ y p tr T} : ℝ) ≤ ε * Fintype.card Out := by
  induction p generalizing tr T with
  | ret => exact card_of_ex he fun _ h => h.elim
  | rej => exact card_of_ex he fun _ h => h.elim
  | send _ k ih => exact card_of_ex he fun _ ⟨m, t, e, _⟩ => le_trans (card_mono fun y ⟨_, _, e', h⟩ => by cases e; cases e'; exact h) (ih m t T)
  | commit _ k ih => exact card_of_ex he fun _ ⟨m, t, e, _⟩ => le_trans (card_mono fun y ⟨_, _, e', h⟩ => by cases e; cases e'; exact h) (ih t (T ++ [τ T.length m]))
  | coin _ k ih =>
    refine card_of_ex he fun _ h => ?_
    rcases h with ⟨rfl, s, -⟩ | ⟨c, t, rfl, -⟩
    · refine le_trans (card_mono fun y h => ?_) s
      rcases h with h | ⟨_, _, e, _⟩
      exacts [h.2.2, nomatch e]
    · refine le_trans (card_mono fun y h => ?_) (ih c t T)
      rcases h with h | ⟨_, _, e, h⟩
      exacts [(nomatch h.1), by cases e; exact h]
  | read l i k ih => exact card_of_ex he fun _ ⟨s, e, _⟩ => le_trans (card_mono fun y ⟨_, e', h⟩ => by cases e.symm.trans e'; exact h) (ih s tr T)
theorem badAt_congr {Φ τ τ' y} {p : IOP Msg Out S α} {tr T} (h : ∀ j r, (roots tr)[j]? = some r → τ (T.length + j) r = τ' (T.length + j) r) :
    F.badAt ε Φ τ y p tr T → F.badAt ε Φ τ' y p tr T := by
  induction p generalizing tr T with
  | ret => exact id
  | rej => exact id
  | send _ k ih => rintro ⟨m, t, rfl, b⟩; exact ⟨m, t, rfl, ih m h b⟩
  | commit _ k ih =>
    rintro ⟨r, t, rfl, b⟩
    have := h 0 r rfl
    refine ⟨r, t, rfl, ih (fun j r' e => ?_) (by rw [add_zero] at this; exact this ▸ b)⟩
    simpa [add_assoc, add_comm 1 j] using h (j + 1) r' e
  | coin _ k ih => exact Or.imp id (by rintro ⟨m, t, rfl, b⟩; exact ⟨m, t, rfl, ih m h b⟩)
  | read l i k ih => exact fun ⟨s, e, b⟩ => ⟨s, e, ih s h b⟩
theorem acc_split {B x Φ} (hc : ¬ σ.Col B) {p : IOP Msg Out S α} {pre suf a} (h : F.Acc B x p pre suf a) (s : p.Safe ε Φ (F.tabs B x pre)) :
    Φ (F.tabs B x (pre ++ suf)) a ∨ ∃ s1 z y, F.Chain B x (pre ++ s1) z ∧ B (z, y) ∧ F.badAt ε Φ (F.tab B x) y p s1 (F.tabs B x pre) := by
  induction h with
  | ret => exact .inl (by rw [List.append_nil]; exact s)
  | @send n k pre m suf a _ ih =>
    have e : F.tabs B x (pre ++ [.msg m]) = F.tabs B x pre := by simp [tabs, roots_append, roots]
    rw [e] at ih
    exact (ih (s m)).imp (by simp) fun ⟨s1, z, y, c, b, d⟩ => ⟨.msg m :: s1, z, y, by simpa using c, b, m, s1, rfl, d⟩
  | @commit n k pre r suf a _ ih =>
    have e : F.tabs B x (pre ++ [.root r]) = F.tabs B x pre ++ [F.tab B x (F.tabs B x pre).length r] := by simp [tabs, roots_append, roots]
    rw [e] at ih
    exact (ih (s _)).imp (by simp) fun ⟨s1, z, y, c, b, d⟩ => ⟨.root r :: s1, z, y, by simpa using c, b, r, s1, rfl, d⟩
  | @coin n k pre z y suf a c b _ ih =>
    have e : F.tabs B x (pre ++ [.coin y]) = F.tabs B x pre := by simp [tabs, roots_append, roots]
    rw [e] at ih
    by_cases g : (k y).Safe ε Φ (F.tabs B x pre)
    · exact (ih g).imp (by simp) fun ⟨s1, z, y', c, b, d⟩ => ⟨.coin y :: s1, z, y', by simpa using c, b, .inr ⟨y, s1, rfl, d⟩⟩
    · exact .inr ⟨[], z, y, by simpa using c, b, .inl ⟨rfl, s, g⟩⟩
  | @read l i k pre r u suf a m o _ ih =>
    have e : ((F.tabs B x pre)[l]?.bind fun t => t i) = some u := by simp [tabs, m, (F.tab_iff hc).mpr o]
    exact (ih (s u e)).imp id fun ⟨s1, z, y, c, b, d⟩ => ⟨s1, z, y, c, b, u, e, d⟩
variable (ε) (ver : X → IOP Msg Out S α) (Φ : X → List (Tab S) → α → Prop)
/-- the entry is a coin of some statement's transcript, read from B, and its cell is bad -/
def Bad (B : Log In Out) (e : In × Out) : Prop := ¬ σ.Col B ∧ ∃ x tr, F.Chain B x tr e.1 ∧ F.badAt ε (Φ x) (F.tab B x) e.2 (ver x) tr []
variable {ε}
theorem bad_density (he : 0 ≤ ε) (B z) : (#{y | F.Bad ε ver Φ B (z, y)} : ℝ) ≤ ε * Fintype.card Out :=
  card_of_ex he fun _ ⟨c, x, tr, h, _⟩ => le_trans (card_mono fun y ⟨_, _, _, h', b⟩ => by
    obtain ⟨rfl, rfl⟩ := F.chain_uniq c h h'; exact b) (F.badAt_density he (Φ x) (F.tab B x) (ver x) tr [])
variable {ver Φ}
/-- Read-out: off the bad event, every proof that is accepted inside the log has its conclusion on the tables of the log. -/
theorem readout {Bad' : Log In Out → In × Out → Prop} (hb : ∀ B e, F.Bad ε ver Φ B e → Bad' B e) {D : Finset (In × Out)} (hD : ¬ σ.Rb Bad' D)
    {x tr a} (s : (ver x).Safe ε (Φ x) []) (h : F.Acc (· ∈ D) x (ver x) [] tr a) : Φ x (F.tabs (· ∈ D) x tr) a := by
  have hc : ¬ σ.Col (· ∈ D) := fun c => hD (.inl c)
  refine (F.acc_split hc h s).elim id fun ⟨s1, z, y, c, b, d⟩ => (hD (.inr ⟨(z, y), b, hb _ _ ⟨fun k => hc (k.mono fun _ => Sig.Reach.mem), x, s1, F.chain_cl c, ?_⟩⟩)).elim
  refine F.badAt_congr (fun j r e => ?_) d
  simp only [List.length_nil, zero_add]
  funext i; rw [tab, tab, Sig.reach_reach (F.chain_ptr c e)]
end Fmt

theorem rf_Step {In Out : Type} [Fintype In] [Fintype Out] [Nonempty Out] {R : Finset (In × Out) → Prop} {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : ∀ D x, ¬ R D → (#{y | R (insert (x, y) D)} : ℝ) ≤ (u + v * #D) * Fintype.card Out) (M) : (rf In Out).Step R M u v :=
  fun D x _ hD => by convert rf_step (β := u + v * #D) (by positivity) hD fun _ => h D x hD
/-- weights of a signature: a digest value has density p; an old entry forbids at most w digests, a new input at most w0 -/
structure Sig.Wt {In Out : Type} [Fintype Out] (σ : Sig In Out) (p : ℝ) (w w0 : ℕ) : Prop where
  p0 : 0 ≤ p
  hp : ∀ x d, (#{y | σ.dg (x, y) = d} : ℝ) ≤ p * Fintype.card Out
  hw : ∀ c e, #(σ.forb c e) ≤ w
  h0 : ∀ x, #(σ.win x (σ.cls x)) ≤ w0
theorem Sig.Wt.fwd {In Out : Type} [Fintype Out] {σ : Sig In Out} {p ε : ℝ} {w w0} (W : σ.Wt p w w0) {Bad : Log In Out → In × Out → Prop}
    (hB : ∀ B x, (#{y | Bad B (x, y)} : ℝ) ≤ ε * Fintype.card Out) (D x) (hD : ¬ σ.Rb Bad D) :
    (#{y | σ.Rb Bad (insert (x, y) D)} : ℝ) ≤ (ε + w0 * p + w * p * #D) * Fintype.card Out := by
  refine (Sig.flip_in W.hp hB hD x).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have : (#(σ.L1 D x) : ℝ) ≤ w0 + w * #D := by exact_mod_cast Sig.L1_card W.hw W.h0 D x
  have := W.p0
  nlinarith
/-- The probability of the bad database event for a random function: no factor for proofs, formats, ranks or rounds. -/
theorem rb_bound {In Out α : Type} [Fintype In] [Fintype Out] [Nonempty Out] {σ : Sig In Out} {Bad : Log In Out → In × Out → Prop}
    {p ε : ℝ} {w w0 Q : ℕ} (W : σ.Wt p w w0) (e0 : 0 ≤ ε) (hB : ∀ B x, (#{y | Bad B (x, y)} : ℝ) ≤ ε * Fintype.card Out)
    (A : OP In (In × Out) α) (hQ : ∀ H, (A.calls ((rf In Out).ans H)).length ≤ Q) :
    (rf In Out).Pr (fun H => σ.Rb Bad ((rf In Out).log H A ∅)) ≤ Q * (ε + w0 * p) + w * p * (Q ^ 2 / 2) := by
  have := W.p0
  have := (rf In Out).bound (R := σ.Rb Bad) (u := ε + w0 * p) (v := w * p) (by positivity) (by positivity)
    (rf_Step (by positivity) (by positivity) (W.fwd hB) Q) Sig.not_rb_empty (by simp) A hQ
  simpa [Ideal.PrC_empty] using this
end TowerProofs
