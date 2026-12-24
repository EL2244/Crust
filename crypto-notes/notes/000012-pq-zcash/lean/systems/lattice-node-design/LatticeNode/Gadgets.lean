import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import LatticeNode.Evidence
/-! Two gadgets that the evidence half abstracts: the prefix test of Bind and the running sponge state. -/
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LatticeNode
/-- L = number of ones among t 0..t (N-1); S = sum of the running counts -/
def cntL (t : Nat → Bool) : Nat → Nat | 0 => 0 | k+1 => cntL t k + (t k).toNat
def cntS (t : Nat → Bool) : Nat → Nat | 0 => 0 | k+1 => cntS t k + cntL t (k+1)
theorem cntL_le (t) (N) : cntL t N ≤ N := by
  induction N with
  | zero => simp [cntL]
  | succ N ih => have := Bool.toNat_le (t N); simp only [cntL]; omega
theorem cntL_full (t) (N) (h : cntL t N = N) : ∀ k, k < N → t k = true := by
  induction N with
  | zero => intro k hk; omega
  | succ N ih =>
    have := cntL_le t N
    cases hb : t N <;> simp only [cntL, hb, Bool.toNat_true, Bool.toNat_false] at h
    · omega
    · intro k hk
      by_cases e : k = N
      · exact e ▸ hb
      · exact ih (by omega) k (by omega)
theorem cntS_le (t) (N) : 2 * cntS t N + cntL t N * cntL t N ≤ cntL t N * (2 * N + 1) := by
  induction N with
  | zero => simp [cntL, cntS]
  | succ N ih =>
    have := cntL_le t N
    cases hb : t N <;> simp only [cntL, cntS, hb, Bool.toNat_true, Bool.toNat_false] <;> nlinarith
/-- the row L (2N+1-L) = 2S forces the ones to be a prefix (over the integers; prefix_row lifts it from the field) -/
theorem prefix_test (t) (N) (h : 2 * cntS t N + cntL t N * cntL t N = cntL t N * (2 * N + 1)) :
    ∀ k, k < N → (t k = true ↔ k < cntL t N) := by
  induction N with
  | zero => intro k hk; omega
  | succ N ih =>
    have h1 := cntL_le t N
    have h2 := cntS_le t N
    cases hb : t N <;> simp only [cntL, cntS, hb, Bool.toNat_true, Bool.toNat_false] at h ⊢
    · intro k hk
      by_cases e : k = N
      · subst e; simp [hb]; omega
      · exact ih (by nlinarith) k (by omega)
    · have e : cntL t N = N := by nlinarith
      intro k hk
      refine ⟨fun _ => by omega, fun _ => ?_⟩
      by_cases e' : k = N
      · exact e' ▸ hb
      · exact cntL_full t N e k (by omega)

variable {F : Type} [Field F] {σ : Type} (π : σ → σ) (add : σ → Nat → F → σ)
/-- the same row as the circuit states it, in the field -/
theorem prefix_row {F : Type} [Field F] (E : Env F) (t) (N) (hN : N < 2^20)
    (h : ((2 * cntS t N + cntL t N * cntL t N : Nat) : F) = ((cntL t N * (2 * N + 1) : Nat) : F)) :
    2 * cntS t N + cntL t N * cntL t N = cntL t N * (2 * N + 1) := by
  have b : cntL t N * (2 * N + 1) ≤ 2^20 * 2^21 :=
    Nat.mul_le_mul (by have := cntL_le t N; omega) (by omega)
  have c := cntS_le t N
  exact E.cast _ _ (by omega) (by omega) h

/-- word-wise sponge: word number i goes to slot i mod 4, a permutation follows every fourth word -/
def absorb (s : σ) : Nat → List F → σ
  | _, [] => s
  | i, x :: l => absorb (if i % 4 = 3 then π (add s (i % 4) x) else add s (i % 4) x) (i + 1) l
theorem absorb_app (s : σ) (i : Nat) (l m : List F) :
    absorb π add s i (l ++ m) = absorb π add (absorb π add s i l) (i + l.length) m := by
  induction l generalizing s i with
  | nil => rfl
  | cons x l ih => simp only [List.cons_append, absorb, ih, List.length_cons]; congr 1; omega
theorem absorb_mod (s : σ) (i j : Nat) (h : i % 4 = j % 4) (l : List F) :
    absorb π add s i l = absorb π add s j l := by
  induction l generalizing s i j with
  | nil => rfl
  | cons x l ih => simp only [absorb, h]; exact ih _ _ _ (by omega)
/-- the lazy state of Seg: permute when a new group starts, except on the first value -/
inductive Lazy (iv : σ) (g : Nat) : List F → σ → Prop
  | init {x} : Lazy iv g [x] (add iv (g % 4) x)
  | ext {xs s x} : Lazy iv g xs s → Lazy iv g (xs ++ [x])
      (add (if (g + xs.length) % 4 = 0 then π s else s) ((g + xs.length) % 4) x)
theorem Lazy.eager {iv g} {xs : List F} {s} (h : Lazy π add iv g xs s) :
    absorb π add iv g xs = if (g + xs.length) % 4 = 0 then π s else s := by
  induction h with
  | init => simp only [absorb, List.length_singleton]; split <;> split <;> first | rfl | omega
  | ext _ ih =>
    rw [absorb_app, ih]
    simp only [absorb, List.length_append, List.length_singleton]
    split <;> split <;> first | rfl | omega | (split <;> first | rfl | omega)
/-- the digest of the lazy state is the sponge state after the aligned, zero padded list enc g xs -/
theorem Lazy.digest (h0 : ∀ s i, add s i 0 = s) {iv g} {xs : List F} {s} (h : Lazy π add iv g xs s) :
    absorb π add iv 0 (enc g xs) = π s := by
  have lead : absorb π add iv 0 (List.replicate (g % 4) (0 : F)) = iv := by
    have : g % 4 = 0 ∨ g % 4 = 1 ∨ g % 4 = 2 ∨ g % 4 = 3 := by omega
    rcases this with e | e | e | e <;> simp [e, List.replicate, absorb, h0]
  unfold enc
  rw [absorb_app, absorb_app, lead, absorb_mod π add iv _ g (by simp), h.eager,
    absorb_mod π add _ _ ((g + xs.length) % 4) (by simp)]
  have : ∀ r, (g + xs.length) % 4 = r → (g + xs.length + 3) % 4 = (r + 3) % 4 := by omega
  have c : (g + xs.length) % 4 = 0 ∨ (g + xs.length) % 4 = 1 ∨ (g + xs.length) % 4 = 2 ∨
    (g + xs.length) % 4 = 3 := by omega
  rcases c with e | e | e | e <;> rw [this _ e, e] <;> simp [List.replicate, absorb, h0]
theorem Path.congr {E : Env F} {β β' k' nm k X} (h : Path E β k' nm k X) (e : ∀ i, k ≤ i → β' i = β i) :
    Path E β' k' nm k X := by
  induction h with
  | stop => exact .stop
  | down h _ ih =>
    refine .down h ?_
    rw [e _ (le_refl _), e _ (by omega)]
    exact ih (fun i hi => e i (by omega))
/-- a path without class bits (levels may be skipped, bits are free): the active levels -/
inductive PathFree (E : Env F) (nm : F) : F → Prop
  | stop : PathFree E nm nm
  | down {X c0 c1 c2 c3 b0 b1} : E.Hs .node [c0, c1, c2, c3] X → PathFree E nm (sel4 b0 b1 c0 c1 c2 c3) → PathFree E nm X
theorem PathFree.path {E : Env F} {nm X} (h : PathFree E nm X) (k : Nat) : ∃ β k', Path E β k' nm k X := by
  induction h generalizing k with
  | stop => exact ⟨fun _ => false, k, .stop⟩
  | @down X c0 c1 c2 c3 b0 b1 h _ ih =>
    obtain ⟨β, k', p⟩ := ih (k + 2)
    refine ⟨fun i => if i = k then b0 else if i = k + 1 then b1 else β i, k', .down h ?_⟩
    simp only [if_true, Nat.succ_ne_self, if_false]
    exact p.congr (fun i hi => by rw [if_neg (by omega), if_neg (by omega)])
theorem PathFree.mpath {E : Env F} {nm X} (h : PathFree E nm X) : MPath E nm X := by
  induction h with
  | stop => exact .stop
  | @down X c0 c1 c2 c3 b0 b1 h _ ih => exact .down h (by cases b0 <;> cases b1 <;> simp [sel4]) ih
#print axioms PathFree.path
#print axioms PathFree.mpath
#print axioms prefix_test
#print axioms Lazy.digest
end LatticeNode
