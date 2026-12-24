import NoAdvice.Pads.Splitting
import NoAdvice.Objects.Notions

/-! # The pad of one node

A node needs a pseudorandom array that its owner can split. The random choices of the construction become a part of the
key. They fail with negligible probability, which changes the array by a negligible distance. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 2048
namespace NoAdvice
open Pke Pke.Keys Unif Finset

variable {α α' : Type} {e : α → Unif.Tree} {e' : α' → Unif.Tree} {J : Type} [Coded J] [Fintype J]

section
variable {n : α → ℕ} {A : α → Type} [∀ a, Coded (A a)] [∀ a, Fintype (A a)] {Y : ∀ a, Finset (Fin (n a))}
  {S : ∀ a, J → Finset (Fin (n a))} {M M' : ∀ a, Submodule F2 (Table (Fin (n a)))}

theorem Splits.pull {T : ∀ a, (A a × A a) × V (n a) → F2} (h : Splits e Y S M T) (φ : α' → α)
    (hφ : PTree e' fun a => e (φ a)) :
    Splits e' (fun a => Y (φ a)) (fun a => S (φ a)) (fun a => M (φ a)) fun a => T (φ a) :=
  let ⟨P, Q, hP, hQ, left, right, rest⟩ := h
  ⟨fun a => P (φ a), fun a => Q (φ a), hP.pull φ hφ, hQ.pull φ hφ, fun _ => left _, fun _ => right _, fun _ => rest _⟩

/-- A splitting that works under a condition is run under a clock, and then splits some array in every case. -/
theorem Splits.extend {c : α → Prop} {T : ∀ a, (A a × A a) × V (n a) → F2}
    (h : Splits (sub e c) (fun p => Y p.1) (fun p => S p.1) (fun p => M p.1) fun p => T p.1) (hn : LogSize e n)
    (hA : Listed e A) (hY : PTime e Y) (hS : PTime e S) : ∃ T', Splits e Y S M T' ∧ ∀ a, c a → T' a = T a := by
  classical
  obtain ⟨P, Q, hP, hQ, left, right, rest⟩ := h
  have ⟨_, _, _, _⟩ := hn
  have total {P : ∀ p : Subtype c, J → A p.1 → Table (Fin (n p.1))} (hP : PTime (sub e c) P)
      (W : ∀ a, J → Finset (Fin (n a))) (hW : PTime e W) (blind : ∀ p j x, P p j x ∈ Bl (W p.1 j)) :
      ∃ P' : ∀ a, J → A a → Table (Fin (n a)), PTime e P' ∧ (∀ a j x, P' a j x ∈ Bl (W a j)) ∧ ∀ p, P' p.1 = P p := by
    obtain ⟨G, hG, eq⟩ := exists_total hP.unlam.unlam.unlam
    have code : PTime e e := PTree.self
    refine ⟨fun a j x z => if G (enc (((e a, j), x), fun i => if i ∈ W a j then 0 else z i)) = enc (1 : F2)
      then 1 else 0, ?_, fun a j x z z' same => ?_, fun p => funext₃ fun j x z => ?_⟩
    · refine .lam (.const J)
        (.lam hA.weaken (.lam hn.cube.weaken.weaken (.ite (.eq (hG.call ?_) (.const _)) (.const _) (.const _))))
      exact show PTime _ fun q : Σ q : Σ p : Σ _ : α, J, A p.1, V (n q.1.1) =>
        (((e q.1.1.1, q.1.1.2), q.1.2), fun i => if i ∈ W q.1.1.1 q.1.1.2 then 0 else q.2 i) by ptime
    · simp only [show (fun i => if i ∈ W a j then 0 else z i) = fun i => if i ∈ W a j then 0 else z' i from
        funext fun i => ite_congr rfl (fun _ => rfl) (same i)]
    · have value : G (enc (((e p.1, j), x), fun i => if i ∈ W p.1 j then 0 else z i)) = enc (P p j x z) :=
        (eq ⟨⟨⟨p, j⟩, x⟩, _⟩).trans (congrArg enc (blind p j x _ _ fun _ out => ite_eq_right out))
      simp only [value, enc_injective.eq_iff]
      rcases F2.eq_zero_or_one (P p j x z) with bit | bit <;> simp [bit]
  obtain ⟨P', hP', left', sameP⟩ := total hP (fun a j => Y a \ S a j) (by ptime) left
  obtain ⟨Q', hQ', right', sameQ⟩ := total hQ (fun a j => Y a ∩ S a j) (by ptime) right
  refine ⟨fun a => if c a then T a else fun p => (∑ j, P' a j p.1.1 * Q' a j p.1.2) p.2,
    ⟨P', Q', hP', hQ', left', right', fun a x y => ?_⟩, fun _ ok => ite_eq_left ok⟩
  by_cases ok : c a <;> simp only [ok, ite_true, ite_false]
  · rw [sameP ⟨a, ok⟩, sameQ ⟨a, ok⟩]
    exact rest ⟨a, ok⟩ x y
  · exact (CharTwo.add_self_eq_zero (∑ j, P' a j x * Q' a j y)).symm ▸ zero_mem _

/-- A pseudorandom array with rows and columns A, which splits once its key is known. -/
def PadAtNode [HasInput α] (e : α → Unif.Tree) (A : α → Type) [∀ a, Coded (A a)] [∀ a, Fintype (A a)]
    (Y : ∀ a, Finset (Fin (n a))) (S : ∀ a, J → Finset (Fin (n a)))
    (M : ∀ a, Submodule F2 (Table (Fin (n a)))) : Prop :=
  ∃ (Ω : CoinSpace α) (F : ∀ a, Ω.T a → (A a × A a) × V (n a) → F2), Fair e Ω.T ∧ LooksUniform e F ∧
    Splits (ext e Ω.T) (fun p => Y p.1) (fun p => S p.1) (fun p => M p.1) fun p => F p.1 p.2

end

variable [HasInput α]

/-- One length of key serves all the nodes of a family. -/
theorem PadAtNode.exists_key {ι : α → Type} [∀ a, Coded (ι a)] {n : (Σ a, ι a) → ℕ} {A : (Σ a, ι a) → Type}
    [∀ p, Coded (A p)] [∀ p, Fintype (A p)] {Y : ∀ p, Finset (Fin (n p))} {S : ∀ p, J → Finset (Fin (n p))}
    {M : ∀ p, Submodule F2 (Table (Fin (n p)))} (h : PadAtNode (ext e ι) A Y S M) (hι : Bounded e ι) :
    ∃ (lam : α → ℕ) (F : ∀ p, V (lam p.1) → (A p × A p) × V (n p) → F2), PTime e lam ∧ LooksUniform (ext e ι) F ∧
      Splits (ext (ext e ι) fun p => V (lam p.1)) (fun q => Y q.1) (fun q => S q.1) (fun q => M q.1)
        fun q => F q.1 q.2 := by
  obtain ⟨Ω, F, hΩ, secure, splits⟩ := h
  obtain ⟨r, d, hr, hd, exact⟩ := hΩ.exists_bits
  obtain ⟨b, hb, le⟩ := PBound.exists_forall_le hr.pbound hι
  obtain ⟨lam, hlam, le'⟩ := hb.exists_ptime
  have long (p) : r p ≤ lam p.1 := (le p).trans (le' _)
  refine ⟨lam, fun p k => F p (d p fun j => k (j.castLE (long p))), hlam, ?_, ?_⟩
  · exact Secure.congr secure
      (fun p => law_comp ((law_comp (law_restrict (Fin.castLE_injective (long p))) (d p)).trans (exact p)) _)
      fun _ => rfl
  · exact splits.pull (fun q : Σ p : Σ a, ι a, V (lam p.1) => ⟨q.1, d q.1 fun j => q.2 (j.castLE (long q.1))⟩)
      (PTree.ext_mk ptree_ext (by dsimp only; ptime))

variable {n N : α → ℕ} {A : α → Type} [∀ a, Coded (A a)] [∀ a, Fintype (A a)] {Y : ∀ a, Finset (Fin (n a))}
  {S : ∀ a, J → Finset (Fin (n a))} {M : ∀ a, Submodule F2 (Table (Fin (n a)))} (hn : LogSize e n) (hA : Listed e A)
  (hY : PTime e Y) (hS : PTime e S)
include hn hA hY hS

/-- It is enough that the array splits for all but a negligible share of the keys. -/
theorem PadAtNode.of_most {Ω : α → Type} [∀ a, Coded (Ω a)] [∀ a, Finite (Ω a)] [∀ a, Nonempty (Ω a)]
    {U : ∀ a, Ω a → (A a × A a) × V (n a) → F2} {good : (Σ a, Ω a) → Prop} (hΩ : Fair e Ω) (secure : LooksUniform e U)
    (rare : Negligible e fun a => (unif (Ω a)).pr fun ω => ¬good ⟨a, ω⟩)
    (splits : Splits (sub (ext e Ω) good) (fun p => Y p.1.1) (fun p => S p.1.1) (fun p => M p.1.1)
      fun p => U p.1.1 p.1.2) :
    PadAtNode e A Y S M := by
  obtain ⟨F, splits, same⟩ := Splits.extend (e := ext e Ω) (n := fun p => n p.1) (A := fun p => A p.1)
    (c := good) (Y := fun p => Y p.1) (S := fun p => S p.1) (M := fun p => M p.1) (T := fun p => U p.1 p.2) splits
    (hn.pull Sigma.fst ptree_ext) hA.weaken hY.weaken hS.weaken
  let F' (a) (ω : Ω a) : (A a × A a) × V (n a) → F2 := F ⟨a, ω⟩
  have close : Secure e (fun a => law (F' a)) fun a => law (U a) :=
    Secure.of_close (fun a => close_of_agree (F' a) (U a) (fun ω => good ⟨a, ω⟩) fun ω => same ⟨a, ω⟩) rare
  exact ⟨⟨Ω⟩, F', hΩ, close.trans secure, splits⟩

/-- **Checked random choices may be assumed.** -/
theorem PadAtNode.choosing {ι : α → Type} [∀ a, Coded (ι a)] [∀ a, Finite (ι a)] {Ω : ∀ a, ι a → Type}
    [∀ a i, Coded (Ω a i)] [∀ a i, Finite (Ω a i)] [∀ a i, Nonempty (Ω a i)] {good : ∀ a i, Ω a i → Prop}
    (hι : Listed e ι) (hΩ : Coins (ext e ι) fun p => Ω p.1 p.2)
    (check : PDec (ext (ext e ι) fun p => Ω p.1 p.2) fun q => good q.1.1 q.1.2 q.2) (hN : PTime e N)
    (small : Negligible e fun a => 1 / 2 ^ N a)
    (h : ∀ {α' : Type} [HasInput α'] {e' : α' → Unif.Tree} {φ : α' → α}, Extends e' e φ →
      (Chooses e' fun a => good (φ a)) →
      PadAtNode e' (fun a => A (φ a)) (fun a => Y (φ a)) (fun a => S (φ a)) fun a => M (φ a)) :
    PadAtNode e A Y S M := by
  classical
  obtain ⟨b, f, hb, hf, rare⟩ := exists_checked hι hΩ check hN
  let Good (a) (y : V (b a)) : Prop := ∀ i, Rare 1 (fun ω => ¬good a i ω) → good a i (f a y i)
  obtain ⟨lam, F, hlam, secure, splits⟩ := (h (Extends.fst (ι := fun a => Subtype (Good a))) ⟨fun p => f p.1 p.2.1,
    hf.pull (fun p : Σ a, Subtype (Good a) => ⟨p.1, p.2.1⟩) .self, fun p => p.2.2⟩).exists_key (.subtype (by ptime))
  have := (hA.prod hA).prod hn.cube
  -- For the proof, a failure is answered by a uniform array.
  refine .of_most hn hA hY hS (Ω := fun a => V (b a) × V (lam a) × ((A a × A a) × V (n a) → F2))
    (U := fun a ω => if ok : Good a ω.1 then F ⟨a, ω.1, ok⟩ ω.2.1 else ω.2.2) (good := fun p => Good p.1 p.2.1)
    (by ptime) ?_ (small.mono fun a => (pr_unif_fst fun y => ¬Good a y).trans_le (rare a)) ?_
  · refine (Secure.law_prod (Y := fun a (p : V (b a) × ((A a × A a) × V (n a) → F2)) => p.2)
      (.of_sub (fun p => Good p.1 p.2) ?_ fun p bad => ?_)).congr (fun _ => rfl) fun a => (law_snd fun T => T).symm
    · refine (Secure.pull secure (fun p : {p : Σ a, V (b a) // Good p.1 p.2} => ⟨p.1.1, p.1.2, p.2⟩) .self).congr
        (fun p => ?_) fun _ => rfl
      simp only [dite_eq_left p.2]
      exact law_fst (F ⟨p.1.1, p.1.2, p.2⟩)
    · simp only [dite_eq_right bad]
      exact law_snd fun T => T
  · convert splits.pull (e' := sub (ext e _) _)
      (fun p : {p : Σ a, V (b a) × V (lam a) × ((A a × A a) × V (n a) → F2) // Good p.1 p.2.1} =>
        ⟨⟨p.1.1, p.1.2.1, p.2⟩, p.1.2.2.1⟩)
      ((PTree.self.fst.node PTree.self.snd.fst).node PTree.self.snd.snd.fst) using 1
    exact funext fun p => dite_eq_left p.2

end NoAdvice
