import PermutablePRP.Background.Digits
import PermutablePRP.Trapdoor.Hybrids

/-!
# The cipher on strings

The trapdoor permutation uses the cipher with `N = 2 ^ λ`, and identifies the numbers below `N` with strings of λ bits. This file
carries the algorithms across that identification, and turns them into circuits.
-/

noncomputable section
namespace PermutablePRP.Trapdoor
open Complexity Cryptography Equiv Finset Shared

/-- The transposition of the numbers that two strings stand for. -/
def transposition {n : ℕ} (y y' : Str n) : Perm (Fin (2 ^ n)) := swap ((binEquiv n).symm y) ((binEquiv n).symm y')

section
variable {α : Type} {e : α → Tree} {n : α → ℕ} {x y : ∀ a, Str (n a)}

/-- An algorithm on points is an algorithm on strings. -/
theorem ptime_onStrings {K : ℕ → Type} [∀ lam, Coded (K lam)] {f : ∀ lam N, K lam → Fin N → Fin N} (h : EfficientOnPoints f)
    {k : ∀ a, K (n a)} (hn : PTime e n) (hk : PTime e k) (hx : PTime e x) :
    PTime e fun a => binEquiv (n a) (f (n a) (2 ^ n a) (k a) ((binEquiv (n a)).symm (x a))) := by
  have image : BTime e fun a => (f (n a) (2 ^ n a) (k a) ((binEquiv (n a)).symm (x a))).val :=
    (PolyTime.ptime h).pull (fun a => ⟨n a, ⟨2 ^ n a⟩, k a, ⟨(binEquiv (n a)).symm (x a)⟩⟩)
      (PTree.node hn (PTree.node (BTime.powNat (.const 2) hn) (PTree.node hk (btime_num hn hx))))
  exact ptime_bin hn image

/-- A transposition is listed in polynomial time. -/
theorem ptime_transposition (hn : PTime e n) (hx : PTime e x) (hy : PTime e y) :
    PTime e fun a => Listing.mk (transposition (x a) (y a)) := by
  have first : PTime e fun a => Binary.mk ((binEquiv (n a)).symm (x a)) := btime_num hn hx
  have second : PTime e fun a => Binary.mk ((binEquiv (n a)).symm (y a)) := btime_num hn hy
  change PTime e fun a => (Listing.mk (transposition (x a) (y a))).pairs
  refine (PTime.ite (.eq hx hy) .empty ((first.pair second).insert (second.pair first).singleton)).congr fun a => ?_
  by_cases h : x a = y a
  · simp [Listing.pairs, transposition, h]
  · simp [Listing.pairs, transposition, h, Perm.support_swap ((binEquiv (n a)).symm.injective.ne h)]

/-- The length of a permuted key is found by making one. -/
theorem ptime_keyLength {P : ∀ lam N, Cipher lam N} (efficient : Cipher.IsEfficient P) {Γ : ∀ a, Listing (2 ^ n a)}
    (hn : PTime e n) (hx : PTime e x) (hΓ : PTime e Γ) : PTime e fun a => (P (n a) (2 ^ n a)).keyLength #(Γ a).perm.support := by
  have key : PTime e fun a => List.ofFn ((P (n a) (2 ^ n a)).permute .outputs (x a) (Γ a).perm false) :=
    (efficient.permute .outputs).ptime.pull (fun a => ⟨n a, ⟨2 ^ n a⟩, x a, Γ a, false⟩)
      (PTree.node hn (PTree.node (BTime.powNat (.const 2) hn) (hx.pair (hΓ.pair (.const false)))))
  exact key.length.congr fun _ => List.length_ofFn.symm

/-- With permuted keys of a known length, Eval and Eval⁻¹ have circuits of polynomial size. -/
theorem hasCirc_onStrings {f : ∀ lam N : ℕ, List F2 → Fin N → Fin N} (h : EfficientOnPoints f) {m : α → ℕ} (hn : PTime e n)
    (hm : PTime e m) : ∃ s, PBound e s ∧ ∀ a, HasCirc (fun p : Str (m a) × Str (n a) =>
      binEquiv (n a) (f (n a) (2 ^ n a) (List.ofFn p.1) ((binEquiv (n a)).symm p.2))) (s a) :=
  PTime.hasCirc (ptime_onStrings (e := ext e fun a => Str (m a) × Str (n a)) (n := fun p => n p.1)
    (k := fun p => List.ofFn p.2.1) h hn.weaken (by ptime) PTime.var.snd) (.prod (.cube hm) (.cube hn)) (.cube hn)

end

variable {P : ∀ lam N, Cipher lam N}

theorem efficient_onStrings (h : Cipher.IsEfficient P) : Efficient fun n => Function.uncurry fun k => ⇑((P n (2 ^ n)).onStrings k) :=
  efficient_iff.2 (ptime_onStrings h.perm PTime.self.weaken PTime.var.fst PTime.var.snd)

theorem efficient_onStrings_symm (h : Cipher.IsEfficient P) :
    Efficient fun n => Function.uncurry fun k => ⇑((P n (2 ^ n)).onStrings k).symm :=
  efficient_iff.2 (ptime_onStrings h.permInv PTime.self.weaken PTime.var.fst PTime.var.snd)

/-- The cipher for `N = 2 ^ n` is output-permutable for all transpositions, against the tests `C`. -/
def SwapsHidden (C : Tests) (P : ∀ lam N, Cipher lam N) (n S : ℕ) (ε : ℝ) : Prop := ∀ y y',
  C.Indist S ε ((P n (2 ^ n)).permutedKey .outputs (swap y y') false) ((P n (2 ^ n)).permutedKey .outputs (swap y y') true)

theorem SwapsHidden.mono {C : Tests} {n S T : ℕ} {ε δ : ℝ} (h : SwapsHidden C P n S ε) (hS : T ≤ S) (hε : ε ≤ δ) :
    SwapsHidden C P n T δ := fun y y' => (h y y').mono hS hε

/-- Blocks of `n` bits are among the domains that an attacker may choose. -/
theorem on_blocks {L : Level} [L.IsStandard] {Q R : ℕ → ℕ → ℕ → ℝ → Prop}
    (h : L fun lam S ε => ∀ N ≤ 2 ^ S, Q lam N S ε ∧ R lam N S ε) (mono : Monotonic fun n => Q n (2 ^ n)) :
    L fun n => Q n (2 ^ n) := by
  refine Level.of_reduces h ⟨1, .of_forall fun n S T pos le h => ?_⟩
  rw [pow_one, max_le_iff] at le
  exact mono (h _ (Nat.pow_le_pow_right two_pos le.2)).1 le.1 (one_div_natCast_le pos le.1)

/-- A transposition moves polynomially many points. -/
theorem swapsHidden_of_permutable {C : Tests} {L : Level} [L.IsStandard] {strong : ℕ → ℕ → ℕ → ℝ → Prop}
    (h : L fun lam S ε => ∀ N ≤ 2 ^ S, strong lam N S ε ∧ ∀ side Γ, #Γ.support ≤ S →
      C.Indist S ε ((P lam N).permutedKey side Γ false) ((P lam N).permutedKey side Γ true)) : L (SwapsHidden C P) := by
  refine Level.of_reduces h ⟨1, (Filter.eventually_ge_atTop 2).mono fun n two S T pos le h y y' => ?_⟩
  rw [pow_one, max_le_iff] at le
  have few : #(swap y y').support ≤ 2 := by by_cases same : y = y' <;> simp [same]
  exact ((h _ (Nat.pow_le_pow_right two_pos le.2)).2 _ _ (by omega)).mono le.1 (one_div_natCast_le pos le.1)

/-- Swapping two strings is swapping the numbers that they stand for. -/
theorem permuted_onStrings {n : ℕ} (P : Cipher n (2 ^ n)) (y y' : Str n) (b : Bool) (k : Str n) :
    permuted .outputs (swap y y') b (P.onStrings k) =
      (binEquiv n).permCongr (permuted .outputs (transposition y y') b (P.perm k)) := by
  cases b
  · rfl
  · simp only [permuted, permCongr_mul, Cipher.onStrings]
    rw [permCongr_def _ (transposition y y'), transposition, symm_trans_swap_trans, apply_symm_apply, apply_symm_apply]

/-- The permuted keys for transpositions have polynomial length, and circuits of polynomial size evaluate them. -/
theorem exists_conceals (efficient : Cipher.IsEfficient P) (correct : ∀ lam N, (P lam N).Correct) (C : Tests) :
    ∃ b, PolyBounded b ∧ ∀ {n c T ε}, b n ≤ c → SwapsHidden C P n T ε →
      ∀ y y', Conceals C (P n (2 ^ n)).onStrings (swap y y') c T ε := by
  have hn : PTime (ext enc fun n => Str n × Str n) fun a => a.1 := PTime.self.weaken
  have pair : PTime (ext enc fun n => Str n × Str n) fun a => a.2 := PTime.var
  have listed := ptime_transposition hn pair.fst pair.snd
  have hm := ptime_keyLength efficient hn pair.fst listed
  obtain ⟨s, hs, forward⟩ := hasCirc_onStrings efficient.eval hn hm
  obtain ⟨t, ht, backward⟩ := hasCirc_onStrings efficient.evalInv hn hm
  obtain ⟨b, hb, le⟩ := (hm.pbound.add (hs.add ht)).exists_forall_le (by ptime)
  refine ⟨b, polyBounded_of_pbound hb, fun {n c T ε} large hides y y' => ?_⟩
  have le := (le ⟨n, y, y'⟩).trans large
  have forward := (forward ⟨n, y, y'⟩).mono (t := c) (by omega)
  have backward := (backward ⟨n, y, y'⟩).mono (t := c) (by omega)
  dsimp only at le forward backward
  refine ⟨_, (Nat.le_add_right ..).trans le, fun b k => (P n (2 ^ n)).permute .outputs k (transposition y y') b,
    fun key x => binEquiv n ((P n (2 ^ n)).eval (List.ofFn key) ((binEquiv n).symm x)),
    fun key x => binEquiv n ((P n (2 ^ n)).evalInv (List.ofFn key) ((binEquiv n).symm x)),
    forward, backward, fun b k => ?_, hides ((binEquiv n).symm y) ((binEquiv n).symm y')⟩
  obtain ⟨eval, evalInv⟩ := correct n (2 ^ n) .outputs k (transposition y y') b
  simp only [permuted_onStrings, eval, evalInv]
  exact ⟨rfl, rfl⟩

end PermutablePRP.Trapdoor
