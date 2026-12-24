import Mathlib
import BlockCiphers.Definitions.AnyShallowCipher
import BlockCiphers.Scheme.FromThreeXors

/-! Formulas over F₂: the depth of sums, products and compositions, and the circuit that evaluates a formula. -/

noncomputable section
namespace BlockCiphers.AnyShallowCipher
open ThreeXors ThreeXors.Bridge ThreeXors.Split ThreeXors.Nat' Filter Pke Pke.Keys Pke.Natural Classical
variable {ι κ : Type}

def Dep (d : ℕ) (f : (ι → F2) → F2) : Prop := ∃ φ : Formula ι, φ.depth ≤ d ∧ ∀ x, f x = φ.val x

theorem Dep.mono {d d' : ℕ} {f : (ι → F2) → F2} (h : Dep d f) (le : d ≤ d') : Dep d' f :=
  let ⟨φ, a, b⟩ := h; ⟨φ, a.trans le, b⟩
theorem Dep.congr {d : ℕ} {f g : (ι → F2) → F2} (h : Dep d f) (e : ∀ x, g x = f x) : Dep d g :=
  let ⟨φ, a, b⟩ := h; ⟨φ, a, fun x => (e x).trans (b x)⟩
theorem Dep.var (d : ℕ) (i : ι) : Dep d fun x : ι → F2 => x i := ⟨.var i, Nat.zero_le _, fun _ => rfl⟩
theorem Dep.const (d : ℕ) (c : F2) : Dep d fun _ : ι → F2 => c := ⟨.const c, Nat.zero_le _, fun _ => rfl⟩
theorem Dep.op {d : ℕ} (o : F2 → F2 → F2) {f g : (ι → F2) → F2} (hf : Dep d f) (hg : Dep d g) : Dep (d + 1) fun x => o (f x) (g x) :=
  let ⟨φ, a, b⟩ := hf; let ⟨ψ, a', b'⟩ := hg
  ⟨.gate o φ ψ, Nat.succ_le_succ (Nat.max_le.2 ⟨a, a'⟩), fun x => by simp only [Formula.val, b x, b' x]⟩

theorem Dep.formula {d : ℕ} {g : κ → (ι → F2) → F2} (hg : ∀ i, Dep d (g i)) (φ : Formula κ) :
    Dep (d + φ.depth) fun x => φ.val fun i => g i x := by
  induction φ with
  | var i => exact hg i
  | const c => exact Dep.const _ c
  | gate o l r a b =>
    exact (Dep.op o (a.mono (Nat.add_le_add_left (Nat.le_max_left _ _) d)) (b.mono (Nat.add_le_add_left (Nat.le_max_right _ _) d)))
theorem Dep.comp {d e : ℕ} {f : (κ → F2) → F2} {g : κ → (ι → F2) → F2} (hf : Dep e f) (hg : ∀ i, Dep d (g i)) :
    Dep (d + e) fun x => f fun i => g i x :=
  let ⟨φ, a, b⟩ := hf; ((Dep.formula hg φ).mono (Nat.add_le_add_left a d)).congr fun _ => b _

theorem split_half {τ : Type} (T : Finset τ) {e : ℕ} (h : T.card ≤ 2 ^ (e + 1)) :
    ∃ A B : Finset τ, Disjoint A B ∧ A ∪ B = T ∧ A.card ≤ 2 ^ e ∧ B.card ≤ 2 ^ e := by
  obtain ⟨A, sub, c⟩ := Finset.exists_subset_card_eq (s := T) (n := T.card / 2) (Nat.div_le_self _ _)
  refine ⟨A, T \ A, Finset.disjoint_sdiff, Finset.union_sdiff_of_subset sub, by rw [pow_succ] at h; omega, ?_⟩
  rw [Finset.card_sdiff_of_subset sub]; rw [pow_succ] at h; omega

theorem Dep.sum {τ : Type} {d : ℕ} {g : τ → (ι → F2) → F2} (hg : ∀ i, Dep d (g i)) : ∀ (e : ℕ) (T : Finset τ), T.card ≤ 2 ^ e →
    Dep (d + e) fun x => ∑ i ∈ T, g i x
  | 0, T, h => by
    rcases T.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · exact (Dep.const _ 0).congr fun _ => Finset.sum_empty
    · obtain rfl : T = {a} := Finset.ext fun b => ⟨fun hb => Finset.mem_singleton.2 (Finset.card_le_one.1 h b hb a ha), fun hb => Finset.mem_singleton.1 hb ▸ ha⟩
      exact (hg a).congr fun _ => Finset.sum_singleton ..
  | e + 1, T, h => by
    obtain ⟨A, B, dj, rfl, a, b⟩ := split_half T h
    exact (Dep.op (· + ·) (Dep.sum hg e A a) (Dep.sum hg e B b)).congr fun _ => Finset.sum_union dj

theorem Dep.prod {τ : Type} {d : ℕ} {g : τ → (ι → F2) → F2} (hg : ∀ i, Dep d (g i)) : ∀ (e : ℕ) (T : Finset τ), T.card ≤ 2 ^ e →
    Dep (d + e) fun x => ∏ i ∈ T, g i x
  | 0, T, h => by
    rcases T.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · exact (Dep.const _ 1).congr fun _ => Finset.prod_empty
    · obtain rfl : T = {a} := Finset.ext fun b => ⟨fun hb => Finset.mem_singleton.2 (Finset.card_le_one.1 h b hb a ha), fun hb => Finset.mem_singleton.1 hb ▸ ha⟩
      exact (hg a).congr fun _ => Finset.prod_singleton ..
  | e + 1, T, h => by
    obtain ⟨A, B, dj, rfl, a, b⟩ := split_half T h
    exact (Dep.op (· * ·) (Dep.prod hg e A a) (Dep.prod hg e B b)).congr fun _ => Finset.prod_union dj

theorem Dep.table : ∀ (r : ℕ) (f : V r → F2), Dep (2 * r) f
  | 0, f => (Dep.const _ (f 0)).congr fun x => congrArg f (Subsingleton.elim _ _)
  | r + 1, f => by
    have h (b : F2) : Dep (2 * r) fun x : V (r + 1) => f (Fin.cons b fun i => x i.succ) := by
      simpa using (Dep.table r fun y => f (Fin.cons b y)).comp fun i => Dep.var 0 (Fin.succ i)
    refine (Dep.op (· + ·) (Dep.op (fun a b => (a + 1) * b) (Dep.var _ 0) (h 0)) (Dep.op (· * ·) (Dep.var _ 0) (h 1))).congr fun x => ?_
    have e : f x = f (Fin.cons (x 0) fun i => x i.succ) := congrArg f (funext fun i => Fin.cases rfl (fun _ => rfl) i)
    rw [e]
    have : ∀ b : F2, b = 0 ∨ b = 1 := by decide
    rcases this (x 0) with z | z <;> rw [z]
    · simp
    · rw [show ((1 : F2) + 1) = 0 by decide]; simp

def ev (φ : Formula κ) (x : κ → F2) : F2 := φ.val x

theorem circ_formula {α : Type} [Pke.Bits α] {g : κ → α → F2} (hg : ∀ i, IsProj (g i)) (φ : Formula κ) :
    ∃ s, s + 1 ≤ 2 ^ φ.depth ∧ HasCirc (fun a => ev φ fun i => g i a) s := by
  induction φ with
  | var i => exact ⟨0, le_rfl, (hg i).hasCirc⟩
  | const c => exact ⟨0, le_rfl, (IsProj.const (β := F2) c).hasCirc⟩
  | gate o l r a b =>
    obtain ⟨s, hs, a⟩ := a
    obtain ⟨t, ht, b⟩ := b
    refine ⟨s + t + 1, ?_, HasCirc.op o a b⟩
    have := Nat.pow_le_pow_right two_pos (Nat.le_max_left l.depth r.depth)
    have := Nat.pow_le_pow_right two_pos (Nat.le_max_right l.depth r.depth)
    simp only [Formula.depth, pow_succ]; omega
end BlockCiphers.AnyShallowCipher
