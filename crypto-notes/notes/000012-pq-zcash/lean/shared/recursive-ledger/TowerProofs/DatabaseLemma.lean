import TowerProofs.ProofCore
/-! The database lemma: windows, closure, flip sets. -/
open Finset Classical
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype
namespace TowerProofs
/-- How entries point at each other. An input of the oracle has a class; an entry has a digest;
win z c = the digests that the input z names in class c. -/
structure Sig (In Out : Type) where
  (C Dg : Type)
  cls : In → C
  dg : In × Out → Dg
  win : In → C → Finset Dg
abbrev Log (In Out : Type) := In × Out → Prop
namespace Sig
variable {In Out : Type} (σ : Sig In Out)
def Col (B : Log In Out) : Prop := ∃ e e', B e ∧ B e' ∧ e ≠ e' ∧ σ.cls e.1 = σ.cls e'.1 ∧ σ.dg e = σ.dg e'
def W (z : In) (c : σ.C) (d : σ.Dg) : Prop := d ∈ σ.win z c
/-- the entries of B that are read backwards from the pointers P -/
inductive Reach (B : Log In Out) (P : σ.C → σ.Dg → Prop) : Log In Out
  | base {e} : B e → P (σ.cls e.1) (σ.dg e) → Reach B P e
  | step {e' e} : Reach B P e' → B e → σ.W e'.1 (σ.cls e.1) (σ.dg e) → Reach B P e
/-- the pointer is one of P or lies in a window of an entry read from P -/
def Named (B : Log In Out) (P : σ.C → σ.Dg → Prop) (c : σ.C) (d : σ.Dg) : Prop := P c d ∨ ∃ e, σ.Reach B P e ∧ σ.W e.1 c d
variable {σ}
theorem Col.mono {B B' : Log In Out} (s : ∀ e, B e → B' e) : σ.Col B → σ.Col B' :=
  fun ⟨e, e', a, b, r⟩ => ⟨e, e', s _ a, s _ b, r⟩
theorem uniq {B : Log In Out} (h : ¬ σ.Col B) {e e'} (a : B e) (b : B e') (c : σ.cls e.1 = σ.cls e'.1) (d : σ.dg e = σ.dg e') : e = e' :=
  by_contra fun n => h ⟨e, e', a, b, n, c, d⟩
theorem Reach.mem {B P e} (h : σ.Reach B P e) : B e := by cases h <;> assumption
theorem Reach.mono {B B' : Log In Out} {P e} (s : ∀ e, B e → B' e) (h : σ.Reach B P e) : σ.Reach B' P e := by
  induction h with
  | base a b => exact .base (s _ a) b
  | step _ a b ih => exact .step ih (s _ a) b
theorem Named.reach {B P e} (h : σ.Named B P (σ.cls e.1) (σ.dg e)) (m : B e) : σ.Reach B P e :=
  h.elim (.base m) fun ⟨_, a, b⟩ => .step a m b
theorem Reach.trans {B P P' e} (n : ∀ c d, P' c d → σ.Named B P c d) (h : σ.Reach B P' e) : σ.Reach B P e := by
  induction h with
  | base a b => exact (n _ _ b).reach a
  | step _ a b ih => exact .step ih a b
theorem reach_reach {B P P'} (n : ∀ c d, P' c d → σ.Named B P c d) : σ.Reach (σ.Reach B P) P' = σ.Reach B P' := by
  funext e
  refine propext ⟨fun h => h.mono fun _ => Reach.mem, fun h => ?_⟩
  induction h with
  | base a b => exact .base ((n _ _ b).reach a) b
  | step r a b ih => exact .step ih (.step (r.trans n) a b) b
variable (σ)
/-- the digests that the old entry e forbids to a new entry of class c -/
noncomputable def forb (c : σ.C) (e : In × Out) : Finset σ.Dg := (if σ.cls e.1 = c then {σ.dg e} else ∅) ∪ σ.win e.1 c
/-- the flip set L1: digests that collide with an old entry, or that an old entry or the new input names -/
noncomputable def L1 (D : Finset (In × Out)) (x : In) : Finset σ.Dg := σ.win x (σ.cls x) ∪ D.biUnion (σ.forb (σ.cls x))
variable {σ}
theorem reach_insert {D : Finset (In × Out)} {n} (hy : σ.dg n ∉ σ.L1 D n.1) {e0} (h0 : e0 ∈ insert n D) :
    σ.Reach (· ∈ insert n D) (σ.W e0.1) = σ.Reach (· ∈ D) (σ.W e0.1) := by
  have no : ∀ u ∈ insert n D, ¬ σ.W u.1 (σ.cls n.1) (σ.dg n) := fun u hu w => hy <| by
    rcases mem_insert.mp hu with rfl | hu
    exacts [mem_union_left _ w, mem_union_right _ (mem_biUnion.mpr ⟨u, hu, mem_union_right _ w⟩)]
  funext e
  refine propext ⟨fun h => ?_, fun h => h.mono fun _ => mem_insert_of_mem⟩
  induction h with
  | base m c => rcases mem_insert.mp m with rfl | m; exacts [absurd c (no _ h0), .base m c]
  | step r m c ih => rcases mem_insert.mp m with rfl | m; exacts [absurd c (no _ r.mem), .step ih m c]
theorem col_insert {D : Finset (In × Out)} {n} (hy : σ.dg n ∉ σ.L1 D n.1) (h : σ.Col (· ∈ insert n D)) : σ.Col (· ∈ D) := by
  have nc : ∀ u ∈ D, σ.cls u.1 = σ.cls n.1 → σ.dg u ≠ σ.dg n := fun u hu t v =>
    hy (mem_union_right _ (mem_biUnion.mpr ⟨u, hu, mem_union_left _ (by simp [t, v])⟩))
  obtain ⟨e, e', he, he', ne, t, v⟩ := h
  rcases mem_insert.mp he with rfl | h1 <;> rcases mem_insert.mp he' with rfl | h2
  exacts [absurd rfl ne, absurd v.symm (nc _ h2 t.symm), absurd v (nc _ h1 t), ⟨e, e', h1, h2, ne, t, v⟩]
variable (σ) (Bad : Log In Out → In × Out → Prop)
/-- the bad database event: a collision inside a class, or an entry that is bad for what is read below its input -/
def Rb (D : Finset (In × Out)) : Prop := σ.Col (· ∈ D) ∨ ∃ e ∈ D, Bad (σ.Reach (· ∈ D) (σ.W e.1)) e
variable {σ Bad}
/-- Off L1 a new entry changes the event only through its own badness (both directions of the flip). -/
theorem flip {D : Finset (In × Out)} {n} (hy : σ.dg n ∉ σ.L1 D n.1) :
    σ.Rb Bad (insert n D) ↔ σ.Rb Bad D ∨ Bad (σ.Reach (· ∈ D) (σ.W n.1)) n := by
  constructor
  · rintro (h | ⟨e, he, b⟩)
    · exact .inl (.inl (col_insert hy h))
    · rw [reach_insert hy he] at b
      rcases mem_insert.mp he with rfl | he
      exacts [.inr b, .inl (.inr ⟨e, he, b⟩)]
  · rintro ((h | ⟨e, he, b⟩) | b)
    · exact .inl (h.mono fun _ => mem_insert_of_mem)
    · exact .inr ⟨e, mem_insert_of_mem he, by rwa [reach_insert hy (mem_insert_of_mem he)]⟩
    · exact .inr ⟨n, mem_insert_self _ _, by rwa [reach_insert hy (mem_insert_self _ _)]⟩
theorem not_rb_empty : ¬ σ.Rb Bad ∅ := by simp [Rb, Col]
theorem L1_card {w w0 : ℕ} (hw : ∀ c e, #(σ.forb c e) ≤ w) (h0 : ∀ x, #(σ.win x (σ.cls x)) ≤ w0) (D x) : #(σ.L1 D x) ≤ w0 + w * #D :=
  (card_union_le _ _).trans (add_le_add (h0 x) ((card_biUnion_le_card_mul _ _ _ fun e _ => hw _ e).trans (mul_comm _ _).le))
variable [Fintype Out]
theorem hit_card {p : ℝ} (hp : ∀ x d, (#{y | σ.dg (x, y) = d} : ℝ) ≤ p * Fintype.card Out) (x) (L : Finset σ.Dg) :
    (#{y | σ.dg (x, y) ∈ L} : ℝ) ≤ #L * p * Fintype.card Out := by
  rw [card_eq_sum_card_fiberwise (f := fun y => σ.dg (x, y)) (t := L) (s := {y | σ.dg (x, y) ∈ L}) fun y m => (mem_filter.mp m).2, Nat.cast_sum, mul_assoc, ← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun d _ => le_trans (Nat.cast_le.mpr (card_le_card fun y m => ?_)) (hp x d)
  simp only [mem_filter, mem_univ, true_and] at m ⊢; exact m.2
theorem flip_in {p ε : ℝ} (hp : ∀ x d, (#{y | σ.dg (x, y) = d} : ℝ) ≤ p * Fintype.card Out)
    (hB : ∀ B x, (#{y | Bad B (x, y)} : ℝ) ≤ ε * Fintype.card Out) {D} (hD : ¬ σ.Rb Bad D) (x) :
    (#{y | σ.Rb Bad (insert (x, y) D)} : ℝ) ≤ (ε + #(σ.L1 D x) * p) * Fintype.card Out := by
  rw [add_mul]
  refine le_trans ?_ (add_le_add (hB (σ.Reach (· ∈ D) (σ.W x)) x) (hit_card hp x (σ.L1 D x)))
  rw [← Nat.cast_add]
  refine Nat.cast_le.mpr ((card_le_card fun y m => ?_).trans (card_union_le _ _))
  simp only [mem_filter, mem_univ, true_and, mem_union] at m ⊢
  exact or_iff_not_imp_right.mpr fun n => ((flip (n := (x, y)) n).mp m).resolve_left hD
theorem flip_out {p : ℝ} (hp : ∀ x d, (#{y | σ.dg (x, y) = d} : ℝ) ≤ p * Fintype.card Out) {D} (hD : σ.Rb Bad D) (x) :
    (#{y | ¬ σ.Rb Bad (insert (x, y) D)} : ℝ) ≤ #(σ.L1 D x) * p * Fintype.card Out := by
  refine le_trans (Nat.cast_le.mpr (card_le_card fun y m => ?_)) (hit_card hp x (σ.L1 D x))
  simp only [mem_filter, mem_univ, true_and] at m ⊢
  exact by_contra fun n => m ((flip (n := (x, y)) n).mpr (.inl hD))
end Sig
end TowerProofs
