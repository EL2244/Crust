import NoAdvice.Parities.Votes
import ThreeXors.AnyPredicate.NoisyParities.WeakPseudorandomFunction

/-! # The weak pseudorandom function

Let the entries of a pseudorandom table be, up to rare errors, sums of products of inner products between public and
secret vectors. The key of the function masks the secret vectors of many copies of the table. A point carries the masked
vectors and the public vectors of one entry. The function unmasks, evaluates, votes and adds up. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 2048
namespace NoAdvice
open Pke Unif Finset NoisyParity

variable {α : Type} [HasInput α] {e : α → Unif.Tree} {n w σ : α → ℕ} {D : ℕ}

/-- Keys and points may be indexed by any listed sets. -/
theorem HasFunction.of_listed {I N Ω : α → Type} [∀ a, Coded (I a)] [∀ a, Fintype (I a)] [∀ a, Coded (N a)]
    [∀ a, Fintype (N a)] [∀ a, Coded (Ω a)] [∀ a, Finite (Ω a)] [∀ a, Nonempty (Ω a)]
    {f : ∀ a, (I a → F2) → (N a → F2) → F2} (P : ∀ a, Ω a → (I a → F2) → V (4 * n a + 3) → N a → F2)
    (shallow : Formula e (fun a => 2 ^ σ a) D fun a (p : (I a → F2) × (N a → F2)) => f a p.1 p.2) (hn : LogSize e n)
    (hI : Listed e I) (hN : Listed e N) (hΩ : Coins e Ω)
    (hP : PTime (ext (ext e Ω) fun p => I p.1 → F2) fun q => P q.1.1 q.1.2 q.2) (shift : ∀ a ω, IsShift (P a ω))
    (sizes : ∀ a, Fintype.card (I a) ≤ 2 ^ w a ∧ Fintype.card (N a) ≤ 2 ^ w a) (le : ∀ a, σ a * D ≤ w a)
    (secure : Secure e (fun a => law fun p : Ω a × (I a → F2) => (P a p.1 p.2, fun i => f a p.2 (P a p.1 p.2 i)))
      fun a => law fun p : (Ω a × (I a → F2)) × (V (4 * n a + 3) → F2) => (P a p.1.1 p.1.2, p.2)) :
    HasFunction e n w fun _ => D := by
  obtain ⟨key, hkey, -⟩ := hI.exists_equivFin
  obtain ⟨point, hpoint, hback⟩ := hN.exists_equivFin
  have := ((hn.const_mul 4).add (.const 3)).cube
  have read : UAffine e fun a (p : V (Fintype.card (I a)) × V (Fintype.card (N a))) =>
    (fun i => p.1 (key a i), fun i => p.2 (point a i)) := by ptime
  have size (a) : (2 ^ σ a) ^ D ≤ 2 ^ w a := (pow_mul ..).ge.trans (Nat.pow_le_pow_right two_pos (le a))
  obtain ⟨⟨W, _, _, base, c, out, hW, hbase, hc, hout, computes⟩, program⟩ := shallow
  refine ⟨_, _, fun a k x => f a (fun i => k (key a i)) fun i => x (point a i), .fintypeCard hI, .fintypeCard hN, sizes,
    ⟨W, inferInstance, inferInstance, _, c, out, hW, hbase.comp read (by ptime), hc, hout,
      fun a => ⟨(computes a).1.trans (size a), fun _ => (computes a).2 _⟩⟩,
    (program.comp_affine read (by ptime)).mono size, Ω, inferInstance, inferInstance, inferInstance,
    fun a ω k x j => P a ω (fun i => k (key a i)) x ((point a).symm j), hΩ, by ptime,
    fun a ω => .pi fun x => .pi fun j =>
      (IsShift.apply _).comp ((IsShift.apply x).comp ((shift a ω).comp (.pi fun i => IsShift.apply (key a i)))), ?_⟩
  refine (secure.map fun a y => (fun x j => y.1 x ((point a).symm j), y.2)).congr (fun a => ?_) fun a => ?_ <;>
    have keys := law_pair_unif (X := fun ω : Ω a => ω) law_id fun _ => law_restrict (Ω := F2) (key a).injective
  · simp only [Equiv.symm_apply_apply]
    exact law_comp keys fun p => (fun x j => P a p.1 p.2 x ((point a).symm j), fun i => f a p.2 (P a p.1 p.2 i))
  · exact law_comp (law_pair_unif keys fun _ => law_id) fun p : (Ω a × (I a → F2)) × (V (4 * n a + 3) → F2) =>
      (fun x j => P a p.1.1 p.1.2 x ((point a).symm j), p.2)

/-- One more term, which adds the bit c if it meets `withBit 1`. -/
def withBit {J K U : Type} [DecidableEq U] [Zero U] (c : F2) (r : J × K × U → F2) (i : Option J × K × U) : F2 :=
  i.1.elim (if i.2.2 = 0 then c else 0) fun t => r (t, i.2)

theorem innerForm_withBit {J K U : Type} [Fintype J] [Fintype K] [Nonempty K] [Fintype U] [DecidableEq U] [Zero U]
    (c : F2) (r k : J × K × U → F2) : innerForm (withBit c r) (withBit 1 k) = c + innerForm r k := by
  rcases F2.eq_zero_or_one c with rfl | rfl <;> simp +contextual [innerForm, withBit, Fintype.sum_option]

omit [HasInput α] in
theorem ptime_withBit {J : α → Type} [∀ a, Coded (J a)] [∀ a, Fintype (J a)] {K : Type} [Coded K] [Fintype K]
    {u : α → ℕ} {c : α → F2} {r : ∀ a, J a × K × V (u a) → F2} (hJ : Listed e J) (hu : LogSize e u) (hc : PTime e c)
    (hr : PTime e r) : PTime e fun a => withBit (c a) (r a) := by
  have ⟨_, _, _, _⟩ := hu
  unfold withBit
  ptime

omit [HasInput α] in
/-- The function as a formula. The left half of a point holds the public vectors, and the right half the masked ones. -/
theorem Formula.votes {H J U : α → Type} [∀ a, Coded (H a)] [∀ a, Fintype (H a)] [∀ a, Coded (J a)] [∀ a, Fintype (J a)]
    [∀ a, Coded (U a)] [∀ a, Fintype (U a)] {K : Type} [Coded K] [Fintype K] [Nonempty K] {κ m l : ℕ} {Z : α → ℕ}
    (hH : Listed e H) (hJ : Listed e J) (hU : Listed e U) (wide : ∀ a, 2 < Z a) (hm : m + 1 = 2 ^ l)
    (few : Fintype.card K ≤ 2 ^ κ) (sizes : ∀ a, Fintype.card (H a) < Z a ∧ Fintype.card (J a) < Z a ∧
      Fintype.card (U a) < Z a ∧ 2 ^ (2 * m + 1) < Z a) :
    Formula e Z (2 + κ + 1 + l + 1 + 1) fun a (p : (H a × Fin (2 * m + 1) × J a × K × U a → F2) ×
        ((H a × Fin (2 * m + 1) × J a × K × U a) ⊕ (H a × Fin (2 * m + 1) × J a × K × U a) → F2)) =>
      ∑ h, Pke.majority fun j =>
        NoAdvice.innerForm (fun c => p.2 (.inl (h, j, c))) fun c => p.2 (.inr (h, j, c)) + p.1 (h, j, c) := by
  let I (a) := H a × Fin (2 * m + 1) × J a × K × U a
  have hX : Listed e fun a => Idx ((I a → F2) × (I a ⊕ I a → F2)) := by unfold I; ptime
  have vote := Formula.innerForm (e := ext (ext e H) fun _ => Fin (2 * m + 1))
    (X := fun q => (I q.1.1 → F2) × (I q.1.1 ⊕ I q.1.1 → F2)) (J := fun q => J q.1.1)
    (U := fun q => U q.1.1) hX.weaken.weaken (fun q => wide q.1.1) (r := fun q p c => p.2 (.inl (q.1.2, q.2, c)))
    (k := fun q p c => p.2 (.inr (q.1.2, q.2, c)) + p.1 (q.1.2, q.2, c)) (by unfold I; ptime)
    (by unfold I; ptime) hJ.weaken.weaken hU.weaken.weaken few fun q => ⟨(sizes _).2.1, (sizes _).2.2.1⟩
  have copy := Formula.majority (e := ext e H) (X := fun q => (I q.1 → F2) × (I q.1 ⊕ I q.1 → F2)) hX.weaken
    (fun q => wide q.1) (f := fun q j p => NoAdvice.innerForm (fun c => p.2 (.inl (q.2, j, c)))
      fun c => p.2 (.inr (q.2, j, c)) + p.1 (q.2, j, c)) hm vote fun q => (sizes _).2.2.2
  exact Formula.sum (by exact copy) hH hX fun a => (sizes a).1

/-- **A pseudorandom table of inner forms gives the weak pseudorandom function.** The function adds up 2^q copies, each
with 2^(l + 1) - 1 votes, and 2^σ bounds the length of every sum. -/
theorem LooksUniform.hasFunction {W Y : CoinSpace α} {J : IndexSets α} {K : Type} [Coded K] [Fintype K] [Nonempty K]
    {κ l : ℕ} {u ζ q : α → ℕ} {T : ∀ a, W.T a → Y.T a → V (4 * n a + 3) → F2}
    (h : LooksUniform e fun a (ω : W.T a × Y.T a) => (ω.1, T a ω.1 ω.2))
    (vector : ∀ a, W.T a → V (4 * n a + 3) → J.T a × K × V (u a) → F2) (secret : ∀ a, Y.T a → J.T a × K × V (u a) → F2)
    (near : ∀ a w i, ((unif (Y.T a)).pr fun y => T a w y i ≠ innerForm (vector a w i) (secret a y)) ≤ 1 / 2 ^ (ζ a + 2))
    (hn : LogSize e n) (hu : LogSize e u) (hq : LogSize e q) (hJ : Listed e J.T) (hW : Coins e W.T) (hY : Coins e Y.T)
    (hT : PTime (ext (ext e W.T) fun p => Y.T p.1) fun q => T q.1.1 q.1.2 q.2)
    (hvector : PTime (ext e W.T) fun p => vector p.1 p.2) (hsecret : PTime (ext e Y.T) fun p => secret p.1 p.2)
    (small : Negligible e fun a => 1 / 2 ^ 2 ^ q a) (few : Fintype.card K ≤ 2 ^ κ)
    (votes : ∀ a, 4 * n a + 5 ≤ ζ a * 2 ^ l)
    (sizes : ∀ a, Fintype.card (J.T a) + 1 < 2 ^ σ a ∧ u a < σ a ∧ q a < σ a ∧ κ + 2 * 2 ^ l ≤ σ a)
    (deep : κ + l + 6 ≤ D) (le : ∀ a, σ a * D ≤ w a) : HasFunction e n w fun _ => D := by
  obtain ⟨m, hm⟩ : ∃ m, m + 1 = 2 ^ l := ⟨_, Nat.sub_add_cancel Nat.one_le_two_pow⟩
  have hA := ((hn.const_mul 4).add (.const 3)).cube
  have ⟨_, _, _, _⟩ := hu
  have := hq.two_pow
  have below {a i} (lt : i < σ a) : 2 ^ i < 2 ^ σ a := Nat.pow_lt_pow_right one_lt_two lt
  have wide (a) : 2 < 2 ^ σ a := below (i := 1) (by have := sizes a; omega)
  -- The key bits I, the coins Ω, the tables that the coins show, and the evaluation points.
  let I (a) := Fin (2 ^ q a) × Fin (2 * m + 1) × Option (J.T a) × K × V (u a)
  let Ω (a) := Fin (2 ^ q a) → DcOne (V (4 * n a + 3)) (W.T a × Y.T a) m
  let Shown (a) := Fin (2 ^ q a) → Fin (2 * m + 1) → W.T a × (V (4 * n a + 3) → F2)
  let shown (a) (ω : Ω a) : Shown a :=
    fun h j => (((ω h).2 j).1, fun i => (ω h).1 i + T a ((ω h).2 j).1 ((ω h).2 j).2 i)
  let secrets (a) (ω : Ω a) (i : I a) : F2 := withBit 1 (secret a ((ω i.1).2 i.2.1).2) i.2.2
  let vectors (a) (s : Shown a) (x : V (4 * n a + 3)) (i : I a) : F2 :=
    withBit ((s i.1 i.2.1).2 x) (vector a (s i.1 i.2.1).1 x) i.2.2
  let point (a) (masked : I a → F2) (s : Shown a) (x : V (4 * n a + 3)) (j : I a ⊕ I a) : F2 :=
    Sum.elim (fun i => vectors a s x i) (fun i => masked i) j
  have hI : Listed e I := by unfold I; ptime
  have hshown : PTime (ext e Ω) fun p => shown p.1 p.2 := by dsimp only [shown, Ω, Shown]; ptime
  have hsecrets : PTime (ext e Ω) fun p => secrets p.1 p.2 := by dsimp only [secrets, withBit, I, Ω]; ptime
  have hvectors : PTime (ext e Shown) fun p => vectors p.1 p.2 := by
    have : PTime (ext (ext e fun a => W.T a × (V (4 * n a + 3) → F2)) fun p => V (4 * n p.1 + 3))
        fun q => withBit (q.1.2.2 q.2) (vector q.1.1 q.1.2.1 q.2) :=
      ptime_withBit hJ.weaken.weaken (hu.pull _ (ptree_ext.pull _ ptree_ext)) (by ptime) (by ptime)
    obtain ⟨G, hG, eq⟩ : ∃ G : ∀ a, W.T a × (V (4 * n a + 3) → F2) → V (4 * n a + 3) → _ → F2,
        PTime (ext e fun a => W.T a × (V (4 * n a + 3) → F2)) (fun p => G p.1 p.2) ∧
        ∀ a s, vectors a s = fun x i => G a (s i.1 i.2.1) x i.2.2 :=
      ⟨fun a s x => withBit (s.2 x) (vector a s.1 x), .lam hA.weaken this, fun _ _ => rfl⟩
    simp only [eq]
    dsimp only [I, Shown]
    ptime
  have hpoint : PTime (ext (ext e fun a => I a → F2) fun p => Shown p.1) fun q => point q.1.1 q.1.2 q.2 := by
    unfold point
    ptime
  -- The function is shallow, and its keys and points are short.
  refine .of_listed (σ := σ) (f := fun a (k : I a → F2) x =>
    ∑ h, majority fun j => innerForm (fun c => x (.inl (h, j, c))) fun c => x (.inr (h, j, c)) + k (h, j, c))
    (fun a ω k => point a (fun i => secrets a ω i + k i) (shown a ω)) ?_ hn hI (hI.sum hI) (by unfold Ω; ptime)
    (by clear_value point secrets shown; ptime)
    (fun a ω => .pi fun x => .pi (Sum.rec (fun _ => .const _) fun i => .const_add _ (IsShift.apply i)))
    (fun a => ?_) le ?_
  · exact (Formula.votes (κ := κ) (.fin hq.two_pow) hJ.option hu.cube wide hm few fun a =>
      ⟨by simpa using below (sizes a).2.2.1, by simpa using (sizes a).1, by simpa using below (sizes a).2.1,
        below (by have := sizes a; omega)⟩).mono (fun a => one_lt_two.trans (wide a)) (by omega)
  · obtain ⟨terms, _, _, _⟩ := sizes a
    have : 2 * Fintype.card (I a) ≤ 2 ^ w a := by
      simp only [I, Fintype.card_prod, Fintype.card_fin, Fintype.card_option, Fintype.card_fun, ZMod.card]
      refine (Nat.mul_le_mul (wide a).le (Nat.mul_le_mul (below ‹_›).le
        (Nat.mul_le_mul (Nat.lt_two_pow_self.trans (below (a := a) (by omega))).le (Nat.mul_le_mul terms.le
          (Nat.mul_le_mul (few.trans (below (a := a) (by omega)).le) (below ‹_›).le))))).trans ?_
      exact le_trans (le_of_eq (by ring))
        (Nat.pow_le_pow_right two_pos ((Nat.mul_le_mul_left _ (show 6 ≤ D by omega)).trans (le a)))
    rw [Fintype.card_sum]
    omega
  -- The masked vectors are uniform and independent of everything else.
  have masks (a) : (law fun p : Ω a × (I a → F2) => (secrets a p.1 + p.2, p.1)) = unif _ :=
    (law_comp (law_pair_unif law_id fun ω => law_add_left (secrets a ω)) Prod.swap).trans
      (law_bijective (Equiv.prodComm ..).bijective)
  refine (Secure.step (LooksUniform.votes (T' := fun a w y i => innerForm (vector a w i) (secret a y)) (m := m) h near
      (fun a => by simpa using dc_few (N := 4 * n a + 3) (K := m + 1) (hm ▸ votes a)) hA hq.two_pow small hW hY hT
      (by unfold innerForm; ptime))
    (fun a (masked : I a → F2) y => (point a masked y.1, y.2)) (by unfold I; ptime)
    (by clear_value point; dsimp only [Shown] at *; ptime)).congr (fun a => ?_) fun a => ?_
  · refine Eq.trans (law_congr fun p => Prod.ext ?_ (funext fun x => ?_)) (law_comp (masks a) _)
    · rfl
    dsimp only
    refine sum_congr rfl fun h _ => congrArg majority (funext fun j => ?_)
    have unmask (s k : F2) : s + k + k = s := by decide +revert
    simp only [point, vectors, secrets, shown, Sum.elim_inl, Sum.elim_inr, unmask, innerForm_withBit]
    exact add_assoc ..
  · have masked := law_comp (law_pair_unif (masks a) fun _ => law_id (Ω := V (4 * n a + 3) → F2))
      fun p => (point a p.1.1 (shown a p.1.2), p.2)
    have regrouped :=
      law_equiv (Equiv.prodAssoc (I a → F2) (Ω a) (V (4 * n a + 3) → F2)) fun p => (point a p.1 (shown a p.2.1), p.2.2)
    exact masked.trans regrouped

end NoAdvice
