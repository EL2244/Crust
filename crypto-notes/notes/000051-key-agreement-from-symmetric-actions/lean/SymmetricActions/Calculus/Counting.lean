import SymmetricActions.Calculus.Rules
import SymmetricActions.Calculus.Moments

/-! # Counting in derivations (Section 9)

The formula `atLeast j Z Ψ` says that `Z p` holds for at least `j` points `p`, or else `Ψ` holds. The sizes of disjoint sets
add, and no set has more than `n` points. -/

noncomputable section
namespace SymmetricActions
open Complexity Formula Threshold

/-- An odd prime above `n`. -/
def modulus (n : ℕ) : ℕ := Nat.find (Nat.exists_prime_lt_and_le_two_mul (n + 2) (Nat.succ_ne_zero _))

theorem modulus_spec (n : ℕ) : (modulus n).Prime ∧ n + 2 < modulus n ∧ modulus n ≤ 2 * (n + 2) :=
  Nat.find_spec (Nat.exists_prime_lt_and_le_two_mul (n + 2) (Nat.succ_ne_zero _))

instance (n : ℕ) : Fact (modulus n).Prime := ⟨(modulus_spec n).1⟩

@[ptime] theorem ptime_modulus {α : Type} {e : α → Tree} {n : α → ℕ} (hn : PTime e n) : PTime e fun a => modulus (n a) :=
  PTime.find _ (by ptime) ((show PTime e fun a => 2 * (n a + 2) by ptime).pbound.of_le fun a => (modulus_spec (n a)).2.2)

attribute [irreducible] modulus

section Meaning
variable {n i j : ℕ} {Z Z' Z'' : Fin n → Formula n} {A Ψ Ψ' : Formula n}

/-- The threshold formula (Definition 9.1). Each equation on the moments has a slack variable that carries `Ψ`. -/
def atLeast (j : ℕ) (Z : Fin n → Formula n) (Ψ : Formula n) : Formula n :=
  gate (ι := Fin n × ZMod (modulus n) ⊕ Fin j × ZMod (modulus n)) (κ := Fin j × ZMod (modulus n))
    (fun k => Sum.elim
      (fun i => (if i.2 = k.2 + k.1.val * i.1.val then 1 else 0) - if i.2 = k.1.val * i.1.val then 1 else 0)
      fun slack => if slack = k then 1 else 0)
    (fun k => if k.1.val + 1 = j then (if k.2 = 0 then 1 else 0) - 1 else 0)
    (Sum.elim (fun i => Z i.1) fun _ => Ψ)

theorem carries_atLeast {M : Type} [AddCommGroup M] [Module F2 M] {J : Claim n → Submodule F2 M} {s : M} :
    (atLeast j Z Ψ).Carries J s ↔ ∃ c : Fin n → ZMod (modulus n) → M,
      (∀ p x, (Z p).Carries J (c p x)) ∧ Shares (fun p : Fin n => p.val) (Ψ.carried J) j c s := by
  have target (e : ℕ) (x : ZMod (modulus n)) : (if e + 1 = j then (if x = 0 then 1 else 0) - 1 else 0 : F2) • s =
      spike (if e + 1 = j then s else 0) x - spike (if e + 1 = j then s else 0) (0 : ZMod (modulus n)) := by
    simp only [spike_apply, ite_true]
    split_ifs <;> simp only [sub_smul, one_smul, zero_smul, sub_self]
  simp only [atLeast, carries_gate, target]
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, sub_smul, ite_smul, one_smul, zero_smul,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [Fintype.sum_prod_type, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Sum.forall, Sum.elim_inl, Sum.elim_inr]
  constructor
  · refine fun ⟨t, eq, hZ, hΨ⟩ => ⟨fun p x => t (.inl (p, x)), fun p x => hZ (p, x), fun e he x => ?_⟩
    simp only [Pi.sub_apply, moment_apply, zero_add]
    rw [sub_sub_sub_comm, ← eq (⟨e, he⟩, x), sub_add_cancel_left]
    exact neg_mem (hΨ _)
  · rintro ⟨c, hZ, h⟩
    let gap (e : ℕ) := moment (fun p : Fin n => (p.val : ZMod (modulus n))) c e - spike (if e + 1 = j then s else 0)
    refine ⟨Sum.elim (fun i => c i.1 i.2) fun k => -(gap k.1 k.2 - gap k.1 0), fun k => ?_, fun _ => hZ _ _,
      fun k => neg_mem (h k.1 k.1.2 k.2)⟩
    simp only [gap, Sum.elim_inl, Sum.elim_inr, Pi.sub_apply, moment_apply, zero_add]
    abel

theorem Entails.atLeast_one : Entails (Formula.any Z) (atLeast 1 Z Ψ) := ⟨fun h => by
  obtain ⟨t, ⟨⟩, ht⟩ := carries_any.1 h
  exact carries_atLeast.2 ⟨_, fun p x => by rw [spike_apply]; split; exacts [ht p, .zero], shares_one t⟩⟩

theorem Entails.too_many (h : n < j) : Entails (atLeast j Z Ψ) Ψ := ⟨fun hs => by
  obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  obtain ⟨c, -, shares⟩ := carries_atLeast.1 hs
  exact shares.mem_of_card_le .univ (by simpa using Nat.le_of_lt_succ h) (by simp)⟩

theorem Give.atLeast (hZ : ∀ p, Give A (Z p) (Z' p)) (hΨ : Entails Ψ Ψ') : Give A (atLeast j Z Ψ) (atLeast j Z' Ψ') :=
  .gate fun | .inl i => hZ i.1 | .inr _ => .right hΨ

/-- The rule "merge": two counts add, unless the counted sets meet (Lemma 9.4). -/
theorem Give.merge (hi : 0 < i) (hj : 0 < j) (left : ∀ p, Entails (Z p) (Z'' p)) (right : ∀ p, Entails (Z' p) (Z'' p))
    (meet : ∀ p, Give (Z p) (Z' p) Ψ) :
    Give (SymmetricActions.atLeast i Z Ψ) (SymmetricActions.atLeast j Z' Ψ) (SymmetricActions.atLeast (i + j) Z'' Ψ) := ⟨by
  intro M M' _ _ _ _ J K r s t hs ht
  obtain ⟨i, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  obtain ⟨c, hc, shares⟩ := carries_atLeast.1 hs
  obtain ⟨c', hc', shares'⟩ := carries_atLeast.1 ht
  obtain ⟨prime, large, -⟩ := modulus_spec n
  have val (p : Fin n) : (p.val : ZMod (modulus n)).val = p := ZMod.val_natCast_of_lt (by omega)
  exact carries_atLeast.2 <| shares.product shares' (U' := Ψ.carried K) (V := fun p => (Z'' p).carried K)
    (prime.odd_of_ne_two (by omega)) (fun p p' eq => Fin.ext (by simpa only [val] using congrArg ZMod.val eq)) r.comm
    (fun s u hu => r.comm u s ▸ r.carries_mul hu s) (fun p x y => (meet p).carries r (hc p x) (hc' p y))
    (fun p x => r.carries_mul ((left p).carries (hc p x)))
    fun p x s => r.comm _ s ▸ r.carries_mul ((right p).carries (hc' p x)) s⟩

end Meaning

variable {α : Type} {e : α → Tree} {n j w : α → ℕ} {Ψ Ψ' : ∀ a, Formula (n a)}

/-- A derivation may be applied to the alternative. -/
theorem Derives.alternative {Z : ∀ a, Fin (n a) → Formula (n a)} (hn : PTime e n) (hj : PTime e j) (hZ : PTime e Z)
    (h : Derives e Ψ Ψ') : Derives e (fun a => atLeast (j a) (Z a) (Ψ a)) fun a => atLeast (j a) (Z a) (Ψ' a) := by
  have := h.source
  refine .gate (by ptime) (by ptime) (by ptime) (.by_cases (c := fun p => p.2.getLeft? = none) (by ptime) ?_ ?_)
  · refine ((h.pull Sigma.fst ptree_ext).pull Subtype.val ptree_sub).congr ?_ ?_ <;> rintro ⟨⟨_, _ | _⟩, h⟩ <;> first | rfl | cases h
  · refine (Derives.refl (by ptime)).congr (fun _ => rfl) ?_
    rintro ⟨⟨_, _ | _⟩, h⟩
    exacts [rfl, (h rfl).elim]

@[ptime] theorem ptime_atLeast {Z : ∀ a, Fin (n a) → Formula (n a)} (hn : PTime e n) (hj : PTime e j)
    (hZ : PTime (ext e fun a => Fin (n a)) fun p => Z p.1 p.2) (hΨ : PTime e Ψ) : PTime e fun a => atLeast (j a) (Z a) (Ψ a) :=
  (Derives.alternative hn hj (.lam (.fin hn) hZ) (.refl hΨ)).source

/-- **Counting** (Corollary 9.5). If `w + 1` sets have at least `j` points each, and a common point of two of them gives `Ψ`,
then their union has at least `(w + 1) * j` points. The sets are added one at a time. -/
theorem Derives.count {Z : ∀ a, Fin (w a + 1) → Fin (n a) → Formula (n a)} (hn : PTime e n) (hj : PTime e j) (hw : PTime e w)
    (hZ : PTime e Z) (hΨ : PTime e Ψ) (pos : ∀ a, 0 < j a)
    (meet : Derives (ext e fun a => {x : Fin (w a + 1) × Fin (w a + 1) × Fin (n a) // x.1 ≠ x.2.1})
      (fun p => Z p.1 p.2.1.1 p.2.1.2.2 ⋏ Z p.1 p.2.1.2.1 p.2.1.2.2) fun p => Ψ p.1) :
    Derives e (fun a => ⋀ b, atLeast (j a) (Z a b) (Ψ a)) fun a => atLeast ((w a + 1) * j a) (fun p => ⋁ b, Z a b p) (Ψ a) := by
  -- While counting, a common point is simply recorded in the alternative.
  obtain ⟨Ψ', back, keep, record⟩ : ∃ Ψ' : ∀ a, Formula (n a), Derives e Ψ' Ψ ∧ (∀ a, Entails (Ψ a) (Ψ' a)) ∧
      ∀ a b b' p, b ≠ b' → Give (Z a b p) (Z a b' p) (Ψ' a) := by
    have common : Derives e (fun a => ⋁ x : {x : Fin (w a + 1) × Fin (w a + 1) × Fin (n a) // x.1 ≠ x.2.1},
        Z a x.1.1 x.1.2.2 ⋏ Z a x.1.2.1 x.1.2.2) Ψ := .any_elim (by ptime) hΨ meet
    exact ⟨_, (refl hΨ).or_elim common, fun _ => .inl, fun a b b' p ne => .any false (.any ⟨(b, b', p), ne⟩ .both)⟩
  have hΨ' := back.source
  have loop := steps (A := fun a k => (⋀ b, atLeast (j a) (Z a b) (Ψ' a)) ⋏
      atLeast ((k + 1) * j a) (fun p => ⋁ b : {b : Fin (w a + 1) // b.val ≤ k}, Z a b p) (Ψ' a)) hw (by ptime) fun a k hk => by
    refine ((Give.left .rfl).and (.at' ⟨k + 1, by omega⟩ (.symm ?_))).step
    rw [Nat.succ_mul (k + 1)]
    exact .merge (Nat.mul_pos k.succ_pos (pos a)) (pos a) (fun p => .cases fun b => .any ⟨b.1, b.2.step⟩ .rfl)
      (fun p => .any ⟨⟨k + 1, by omega⟩, le_rfl⟩ .rfl) fun p => .symm <| .cases fun b =>
        record a _ _ p (Fin.ne_of_val_ne (Nat.lt_succ_of_le b.2).ne')
  have start := refl (show PTime e fun a => ⋀ b, atLeast (j a) (Z a b) (Ψ a) by ptime)
  have finish := alternative (j := fun a => (w a + 1) * j a) (Z := fun a p => ⋁ b, Z a b p) hn (by ptime) (by ptime) back
  refine (start.give ((start.give start (fun a => ?_) loop.source).trans loop) (fun a => ?_) finish.source).trans finish
  · rw [Nat.zero_add, Nat.one_mul]
    exact .and (.all fun b => .at' b (.symm (.atLeast (fun _ => .right .rfl) (keep a))))
      (.at' 0 (.symm (.atLeast (fun _ => .right (.any ⟨0, le_rfl⟩ .rfl)) (keep a))))
  · refine .symm (.at' false (.symm ?_))
    rw [Bool.cond_false]
    exact .atLeast (fun _ => .right (.cases fun b => .any b.1 .rfl)) .rfl

end SymmetricActions
