import BlockCiphers.SumsOfProducts.BilinearMasks.SplittingAmongPlayers
import BlockCiphers.SumsOfProducts.NormalForm.ComputableCaseDistinctions
import Foundations.Math.Triangular

/-! A question is an XOR of circuits that reads one window and earlier answers; ranked families of questions
(`UAsks`) compose sequentially and in parallel. A splitting (`USplits`) writes the indicator of each value of a word
as a sum of polynomial-time functions, each of the answers and one player's word. -/

open scoped Classical

noncomputable section

namespace Pke.UNormalForm

open Pke.Unif Pke.NormalForm

universe u

/-- The family of answers indexed by the empty type. -/
abbrev noAnswers {α : Type u} {Ω : α → Type} (a : α) (i : Empty) : Ω a → F2 := i.elim

variable {α α' : Type u} {e : α → Unif.Tree} {e' : α' → Unif.Tree} {Ω Ans Ans' New New' Wn Wn' ι κ K K' : α → Type}
  [∀ a, Coded (Ω a)] [∀ a, Coded (Ans a)] [∀ a, Finite (Ans a)] [∀ a, Coded (Ans' a)] [∀ a, Finite (Ans' a)]
  [∀ a, Coded (New a)] [∀ a, Fintype (New a)] [∀ a, Coded (New' a)] [∀ a, Fintype (New' a)] [∀ a, Coded (Wn a)]
  [∀ a, Coded (Wn' a)] [∀ a, Coded (ι a)] [∀ a, Coded (κ a)] [∀ a, Coded (K a)] [∀ a, Coded (K' a)]

/-- Following the answers `ans`, at most `n` questions `q` are asked; each is an XOR of `j`-circuits on one
window of `Win`. -/
def UAsks (D j : ℕ) (e : α → Unif.Tree) (m s n : α → ℕ) (Win : ∀ a, Wn a → Submodule F2 (Ω a → F2))
    (ans : ∀ a, Ans a → Ω a → F2) (q : ∀ a, New a → Ω a → F2) : Prop :=
  Listed e New ∧ (∀ a, Fintype.card (New a) ≤ n a) ∧ ∃ (rank : ∀ a, New a → ℕ) (win : ∀ a, New a → Wn a),
    PTime e rank ∧ PTime e win ∧
    UXC D j (ext e New) (fun p => m p.1) (fun p => s p.1)
      (fun p => Sum.elim (ans p.1) (Map.below (q p.1) (rank p.1) p.2)) (fun p => Win p.1 (win p.1 p.2))
      fun p => q p.1 p.2

variable {D D' j j' : ℕ} {m m' s s' n n' : α → ℕ} {Win : ∀ a, Wn a → Submodule F2 (Ω a → F2)}
  {Win' : ∀ a, Wn' a → Submodule F2 (Ω a → F2)} {ans : ∀ a, Ans a → Ω a → F2} {ans' : ∀ a, Ans' a → Ω a → F2}
  {q : ∀ a, New a → Ω a → F2} {q' : ∀ a, New' a → Ω a → F2}

theorem UAsks.listed (h : UAsks D j e m s n Win ans q) : Listed e New := h.1
theorem UAsks.mono (h : UAsks D j e m s n Win ans q) (hD : D ≤ D') (hm : ∀ a, m a ≤ m' a) (hs : ∀ a, s a ≤ s' a)
    (hn : ∀ a, n a ≤ n' a) : UAsks D' j e m' s' n' Win ans q :=
  let ⟨hN, card, rank, win, hrank, hwin, h⟩ := h
  ⟨hN, fun a => (card a).trans (hn a), rank, win, hrank, hwin,
    h.mono hD (fun _ => hm _) (fun _ => hs _) fun _ => le_rfl⟩
theorem UAsks.mono_count (h : UAsks D j e m s n Win ans q) (hn : ∀ a, n a ≤ n' a) : UAsks D j e m s n' Win ans q :=
  h.mono le_rfl (fun _ => le_rfl) (fun _ => le_rfl) hn
theorem UAsks.mono_level (h : UAsks D j e m s n Win ans q) (hm : ∀ a, 1 ≤ m a) (hs : ∀ a, 1 ≤ s a) (hj : j ≤ j') :
    UAsks D j' e m s n Win ans q :=
  let ⟨hN, card, rank, win, hrank, hwin, h⟩ := h
  ⟨hN, card, rank, win, hrank, hwin, h.mono_level (fun _ => hm _) (fun _ => hs _) hj⟩
/-- The windows may be replaced by another family if each of them lies in a computed window of that family. -/
theorem UAsks.mono_windows (h : UAsks D j e m s n Win ans q) {ρ : ∀ a, Wn a → Wn' a}
    (hρ : PTime (ext e Wn) fun p => ρ p.1 p.2) (hW : ∀ a w, Win a w ≤ Win' a (ρ a w)) : UAsks D j e m s n Win' ans q :=
  let ⟨hN, card, rank, win, hrank, hwin, h⟩ := h
  ⟨hN, card, rank, fun a i => ρ a (win a i), hrank, by ptime,
    h.mono le_rfl (fun _ => le_rfl) (fun _ => le_rfl) fun _ => hW ..⟩
theorem UAsks.of_knows (h : UAsks D j e m s n Win ans q) (hk : UKnows e ans' ans) : UAsks D j e m s n Win ans' q :=
  let ⟨hN, card, rank, win, hrank, hwin, h⟩ := h
  ⟨hN, card, rank, win, hrank, hwin, h.of_knows ((hk.pull _ ptree_ext).sumMap (hN.pull _ ptree_ext))⟩
theorem UAsks.empty : UAsks D j e m s n Win ans noAnswers :=
  ⟨.const _, fun _ => (Fintype.card_eq_zero.trans_le (Nat.zero_le _)), fun _ _ => 0, fun _ i => i.elim, by ptime,
    .lam (.const _) ((PTree.const .nil).congr fun p => p.2.elim), UXC.zero.congr fun p => p.2.elim⟩
/-- Questions whose only dependence on answers is on the old ones. -/
theorem UAsks.batch (hA : Listed e Ans) (hN : Listed e New) (hn : ∀ a, Fintype.card (New a) ≤ n a)
    {win : ∀ a, New a → Wn a} (hwin : PTime (ext e New) fun p => win p.1 p.2)
    (h : UXC D j (ext e New) (fun p => m p.1) (fun p => s p.1) (fun p => ans p.1) (fun p => Win p.1 (win p.1 p.2))
      fun p => q p.1 p.2) : UAsks D j e m s n Win ans q :=
  ⟨hN, hn, fun _ _ => 0, win, by ptime, .lam hN hwin, h.of_knows (.inl (hA.pull _ ptree_ext))⟩
/-- Sequential composition of two calls. -/
theorem UAsks.trans (hA : Listed e Ans) (h : UAsks D j e m s n Win ans q)
    (h' : UAsks D j e m s n' Win (fun a => Sum.elim (ans a) (q a)) q') :
    UAsks D j e m s (fun a => n a + n' a) Win ans fun a => Sum.elim (q a) (q' a) := by
  obtain ⟨hN, card, rank, win, hrank, hwin, h⟩ := h
  obtain ⟨hN', card', rank', win', hrank', hwin', h'⟩ := h'
  -- shift the ranks of the second call so that they exceed the ranks of the first
  have lt (a i i') : rank a i < rank' a i' + (∑ i, rank a i + 1) :=
    Nat.lt_add_left _ (Nat.lt_succ_of_le (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)))
  refine ⟨hN.sum hN', fun a => by simpa using Nat.add_le_add (card a) (card' a),
    fun a => Sum.elim (rank a) fun i => rank' a i + (∑ i, rank a i + 1), fun a => Sum.elim (win a) (win' a), by ptime,
    by ptime, UXC.sumIndex
      (ans := fun a x => Sum.elim (ans a) (Map.below (Sum.elim (q a) (q' a))
        (Sum.elim (rank a) fun i => rank' a i + (∑ i, rank a i + 1)) x))
      (U := fun a x => Win a (Sum.elim (win a) (win' a) x)) (f := fun a => Sum.elim (q a) (q' a))
      (h.of_knows ?_) (h'.of_knows ?_)⟩
  · refine .of_map (by ptime) (ρ := fun _ x => Sum.elim .inl (fun i => .inr (.inl i)) x) (by ptime) ?_
    rintro p (i | i) <;> rfl
  · refine .of_map (by ptime)
      (ρ := fun _ x => Sum.elim (Sum.elim .inl fun i => .inr (.inl i)) (fun i => .inr (.inr i)) x) (by ptime) ?_
    rintro p ((i | i) | i) <;> simp [Map.below, lt]
/-- Parallel composition of calls. -/
theorem UAsks.sigma [∀ a, Fintype (ι a)] {New : (Σ a, ι a) → Type} [∀ p, Coded (New p)] [∀ p, Fintype (New p)]
    {q : ∀ p, New p → Ω p.1 → F2} (hA : Listed e Ans) (hι : Listed e ι)
    (h : UAsks D j (ext e ι) (fun p => m p.1) (fun p => s p.1) (fun p => n p.1) (fun p => Win p.1)
      (fun p => ans p.1) q) :
    UAsks D j e m s (fun a => Fintype.card (ι a) * n a) Win ans
      fun a (x : Σ i, New ⟨a, i⟩) => q ⟨a, x.1⟩ x.2 := by
  obtain ⟨hN, card, rank, win, hrank, hwin, h⟩ := h
  have reassoc := ptree_ext_sigma (e := e) (δ := fun a i => New ⟨a, i⟩)
  have hS : Listed e fun a => Σ i, New ⟨a, i⟩ := hι.sigma hN
  refine ⟨hS, fun a => ?_, fun a x => rank ⟨a, x.1⟩ x.2, fun a x => win ⟨a, x.1⟩ x.2,
    .lam hS (hrank.unlam.pull _ reassoc), .lam hS (hwin.unlam.pull _ reassoc), (h.pull _ reassoc).of_knows ?_⟩
  · rw [Fintype.card_sigma]
    exact Finset.sum_le_card_nsmul _ _ _ fun i _ => card ⟨a, i⟩
  · refine .of_map ((hA.pull _ ptree_ext).sum (hN.pull _ reassoc.fst))
      (ρ := fun p x => Sum.elim .inl (fun y => .inr ⟨p.2.1, y⟩) x) (by ptime) ?_
    rintro p (i | i) <;> rfl

variable [∀ a, Fintype (ι a)] [∀ a, Finite (κ a)] [∀ a, Fintype (K a)] [∀ a, Fintype (K' a)]

open Classical in
/-- The indicator of each value of the word `w` is a sum of computed functions of the answers and of the
words `Y v`. -/
def USplits (e : α → Unif.Tree) (ans : ∀ a, Ans a → Ω a → F2) (w : ∀ a, ι a → Ω a → F2) (Y : ∀ a, K a → κ a → Ω a → F2) :
    Prop :=
  ∃ E : ∀ a, (ι a → F2) × K a → Ω a → F2,
    UDet (ext e fun a => (ι a → F2) × K a) (fun p => Sum.elim (ans p.1) (Y p.1 p.2.2)) (fun p => E p.1 p.2) ∧
    ∀ a b x, (if (fun i => w a i x) = b then 1 else 0) = ∑ v, E a (b, v) x

variable {w : ∀ a, ι a → Ω a → F2} {Y : ∀ a, K a → κ a → Ω a → F2}
omit [∀ a, Coded (Ω a)] in
theorem USplits.pull (h : USplits e ans w Y) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    USplits e' (fun a => ans (φ a)) (fun a => w (φ a)) fun a => Y (φ a) :=
  let ⟨_, hE, eq⟩ := h
  ⟨_, hE.pull _ (hφ.ext_map _), fun _ => eq _⟩
omit [∀ a, Coded (Ω a)] in
/-- Every computed function of the answers and of the word `w` decomposes into computed parts. -/
theorem USplits.exists_parts (h : USplits e ans w Y) (hι : Listed e ι)
    (bd : PBound e fun a => 2 ^ Fintype.card (ι a)) {f : ∀ a, Ω a → F2}
    (hf : UDet e (fun a => Sum.elim (ans a) (w a)) f) :
    ∃ p : ∀ a, K a → Ω a → F2, UDet (ext e K) (fun p => Sum.elim (ans p.1) (Y p.1 p.2)) (fun x => p x.1 x.2) ∧
      ∀ a, f a = ∑ v, p a v := by
  classical
  obtain ⟨E, hE, eq⟩ := h
  obtain ⟨F, hF, hf⟩ := hf.exists_fix
  have values : Listed e fun a => ι a → F2 := .tables hι bd
  refine ⟨fun a v => ∑ b, F a b * E a (b, v), .sum (by ptime) (.mul ?_ ?_), fun a => funext fun x => ?_⟩
  · exact (hF.pull (fun p : Σ x : Σ a, K a, ι x.1 → F2 => ⟨p.1.1, p.2⟩) (PTree.self.fst.fst.node PTree.self.snd)).inl
  · exact hE.pull (fun p : Σ x : Σ a, K a, ι x.1 → F2 => ⟨p.1.1, p.2, p.1.2⟩)
      (PTree.self.fst.fst.node (PTree.self.snd.node PTree.self.fst.snd))
  · simp only [Finset.sum_apply, Pi.mul_apply]
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, ← eq, hf]
omit [∀ a, Coded (Ω a)] in
/-- A splitting persists when answers are added and the players know more. -/
theorem USplits.of_knows {κ' : α → Type} [∀ a, Coded (κ' a)] [∀ a, Finite (κ' a)] {Y' : ∀ a, K a → κ' a → Ω a → F2}
    (h : USplits e ans w Y) (hans : UKnows e ans' ans)
    (hY : UKnows (ext e K) (fun p => Sum.elim (ans' p.1) (Y' p.1 p.2)) fun p => Y p.1 p.2) : USplits e ans' w Y' :=
  let ⟨E, hE, eq⟩ := h
  ⟨E, hE.of_knows ((hans.pull _ ptree_ext).weaken.sumElim
    (hY.pull (fun p : Σ a, (ι a → F2) × K a => ⟨p.1, p.2.2⟩) (PTree.self.fst.node PTree.self.snd.snd))), eq⟩
omit [∀ a, Coded (Ω a)] in
/-- A splitting persists when answers are added, `w` is replaced by a word computed from `w` and the answers,
and there are more players who know more. -/
theorem USplits.mono {ι' κ' : α → Type} [∀ a, Coded (ι' a)] [∀ a, Fintype (ι' a)] [∀ a, Coded (κ' a)]
    [∀ a, Finite (κ' a)] {w' : ∀ a, ι' a → Ω a → F2} {Y' : ∀ a, K' a → κ' a → Ω a → F2} (h : USplits e ans w Y)
    (hι : Listed e ι) (hK : Listed e K) (bd : PBound e fun a => 2 ^ Fintype.card (ι a)) (hans : UKnows e ans' ans)
    (hw : UKnows e (fun a => Sum.elim (ans' a) (w a)) w') {ρ : ∀ a, K a → K' a}
    (hρ : PTime (ext e K) fun p => ρ p.1 p.2)
    (hY : UKnows (ext e K) (fun p => Sum.elim (ans' p.1) (Y' p.1 (ρ p.1 p.2))) fun p => Y p.1 p.2) :
    USplits e ans' w' Y' := by
  classical
  have := hw.1
  have ind : UDet (ext e fun a => ι' a → F2) (fun p => w' p.1)
      fun p x => if (fun i => w' p.1 i x) = p.2 then 1 else 0 :=
    ⟨fun p y => if y = p.2 then 1 else 0, by unfold PEval; ptime, fun _ _ => rfl⟩
  obtain ⟨p, hp, eq⟩ := ((h.of_knows (Y' := fun a v => Y' a (ρ a v)) hans hY).pull _ ptree_ext).exists_parts
    (hι.pull _ ptree_ext) (bd.pull _ ptree_ext) (ind.of_knows (hw.pull _ ptree_ext))
  refine ⟨fun a x => ∑ v, if _h : ρ a v = x.2 then p ⟨a, x.1⟩ v else 0, .sum (by ptime) (.dite (by ptime) ?_ ?_),
    fun a b x => ?_⟩
  · refine (hp.pull (fun y : {y : Σ x : Σ a, (ι' a → F2) × K' a, K x.1 // ρ y.1.1 y.2 = y.1.2.2} =>
      ⟨⟨y.1.1.1, y.1.1.2.1⟩, y.1.2⟩) ((PTree.self.fst.fst.node PTree.self.fst.snd.fst).node PTree.self.snd)).congr_word
      fun y => by rw [← y.2]
  · exact .fixed (.const 0)
  · simp only [dite_eq_ite]
    rw [← Finset.sum_apply, Finset.sum_comm]
    simpa using congrFun (eq ⟨a, b⟩) x
omit [∀ a, Coded (Ω a)] in
/-- Case distinction on a computed element of a fixed finite type. -/
theorem USplits.constCases {I : Type} [Coded I] [Finite I] {i : α → I}
    {w : I → ∀ a, ι a → Ω a → F2} {Y : I → ∀ a, K a → κ a → Ω a → F2} (h : ∀ i, USplits e ans (w i) (Y i))
    (hi : PTime e i) : USplits e ans (fun a => w (i a) a) fun a => Y (i a) a := by
  choose E hE hsum using h
  choose Φ hΦ hEΦ using hE
  exact ⟨fun a => E (i a) a, ⟨fun p => Φ (i p.1) p,
    PTime.constCases (f := fun i (p : Σ p : Σ a, (ι a → F2) × K a, Ans p.1 ⊕ κ p.1 → F2) => Φ i p.1 p.2) hΦ
      hi.weaken.weaken, fun p => hEΦ (i p.1) p⟩, fun a => hsum (i a) a⟩
omit [∀ a, Coded (Ω a)] in
/-- Constantly many splittings combine into their product. -/
theorem USplits.pi {I : Type} [Coded I] [Fintype I] [DecidableEq I] {w : ∀ a, I → ι a → Ω a → F2}
    {Y : ∀ a, I → K a → κ a → Ω a → F2} (hA : Listed e Ans) (hι : Listed e ι) (hκ : Listed e κ)
    (h : USplits (ext e fun _ => I) (fun p => ans p.1) (fun p => w p.1 p.2) fun p => Y p.1 p.2) :
    USplits e ans (fun a (x : I × ι a) => w a x.1 x.2) fun a (v : I → K a) (x : I × κ a) => Y a x.1 (v x.1) x.2 := by
  classical
  obtain ⟨E, hE, eq⟩ := h
  refine ⟨fun a x => ∏ i, E ⟨a, i⟩ (fun k => x.1 (i, k), x.2 i), .prod (by ptime) ?_, fun a b x => ?_⟩
  · refine (hE.pull (fun p : Σ _x : Σ a, (I × ι a → F2) × (I → K a), I =>
      ⟨⟨p.1.1, p.2⟩, fun k => p.1.2.1 (p.2, k), p.1.2.2 p.2⟩)
      ((PTree.self.fst.fst.node PTree.self.snd).node (show PTime _ _ by ptime))).of_knows ?_
    refine .of_map (by ptime) (ρ := fun p x => Sum.elim .inl (fun k => .inr (p.2, k)) x) (by ptime) ?_
    rintro p (i | i) <;> rfl
  · have h := Finset.prod_univ_sum (fun _ : I => (Finset.univ : Finset (K a)))
      fun i v => E ⟨a, i⟩ (fun k => b (i, k), v) x
    rw [Fintype.piFinset_univ] at h
    refine Eq.trans ?_ ((Finset.prod_congr rfl fun i _ => eq ⟨a, i⟩ _ x).trans
      (h.trans (Finset.sum_congr rfl fun v _ => (Finset.prod_apply ..).symm)))
    simp [Finset.prod_boole, funext_iff]
omit [∀ a, Coded (Ω a)] in
/-- A splitting pulls back along maps between the spaces of points. -/
theorem USplits.comp {Ω' : α → Type} (h : USplits e ans w Y) (g : ∀ a, Ω' a → Ω a) :
    USplits e (fun a i x => ans a i (g a x)) (fun a i x => w a i (g a x)) fun a v i x => Y a v i (g a x) := by
  obtain ⟨E, ⟨Φ, hΦ, hE⟩, eq⟩ := h
  refine ⟨fun a y x => E a y (g a x), ⟨Φ, hΦ, fun p x => (hE p _).trans ?_⟩, fun a b x => eq a b _⟩
  exact congrArg _ (funext fun s => by cases s <;> rfl)
/-- For words of bounded degree on a cube, one obtains the tables of a splitting as the solution of a linear
system, checked on the low-weight points. -/
theorem USplits.of_splits {At : α → Type} [∀ a, Coded (At a)] [∀ a, Fintype (At a)] {Ans : α → Type}
    [∀ a, Coded (Ans a)] [∀ a, Fintype (Ans a)] {κ : α → Type} [∀ a, Coded (κ a)] [∀ a, Fintype (κ a)]
    {ans : ∀ a, Ans a → (At a → F2) → F2} {w : ∀ a, ι a → (At a → F2) → F2} {Y : ∀ a, K a → κ a → (At a → F2) → F2}
    {d : ℕ} (hAt : Listed e At) (hA : Listed e Ans) (hι : Listed e ι) (hκ : Listed e κ) (hK : Listed e K)
    (eans : PEval (ext e Ans) fun p => ans p.1 p.2) (ew : PEval (ext e ι) fun p => w p.1 p.2)
    (eY : PEval (ext e fun a => K a × κ a) fun p => Y p.1 p.2.1 p.2.2)
    (deg : ∀ a, (∀ i, DegLE (ans a i) d) ∧ (∀ i, DegLE (w a i) d) ∧ ∀ v i, DegLE (Y a v i) d)
    (bd : PBound e fun a => (Fintype.card (At a) + 2) ^
      ((d + 1) * (Fintype.card (Ans a) + Fintype.card (ι a) + Fintype.card (κ a))))
    (h : ∀ a, Splits (Set.range (ans a)) (Set.range (w a)) fun v => Set.range (Y a v)) : USplits e ans w Y := by
  classical
  let n (a) := Fintype.card (Ans a) + Fintype.card (ι a) + Fintype.card (κ a)
  have tests : Tests e fun a => degLE (At a → F2) F2 (d * n a) := .deg hAt (by unfold n; ptime) <| bd.of_le fun a =>
    (Nat.pow_le_pow_left (Nat.le_succ _) _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.mul_le_mul_right _ d.le_succ))
  have values : Listed e fun a => Ans a ⊕ κ a → F2 := by
    refine .pi (hA.sum hκ) (.const _) (bd.of_le fun a => le_trans ?_ (Nat.pow_le_pow_left (Nat.le_add_left 2 _) _))
    simpa using Nat.pow_le_pow_right Nat.two_pos (le_trans (by omega) (Nat.le_mul_of_pos_left _ d.succ_pos))
  -- the parts lie in the span of the indicators of the values taken by the words that the players see
  let δ (a) (y : K a × (Ans a ⊕ κ a → F2)) (x : At a → F2) : F2 :=
    if (fun s => Sum.elim (ans a) (Y a y.1) s x) = y.2 then 1 else 0
  have eδ : PEval (ext e fun a => K a × (Ans a ⊕ κ a → F2)) fun p => δ p.1 p.2 := by
    refine PEval.indicator (w := fun p : Σ a, K a × (Ans a ⊕ κ a → F2) => Sum.elim (ans p.1) (Y p.1 p.2.1))
      (PEval.sumElim (w := fun p : Σ a, K a × (Ans a ⊕ κ a → F2) => ans p.1) (w' := fun p => Y p.1 p.2.1) ?_ ?_)
      PTime.var.snd
    · exact eans.pull _ (ptree_ext.ext_map _)
    · exact eY.pull (fun p : Σ p : Σ a, K a × (Ans a ⊕ κ a → F2), κ p.1 => ⟨p.1.1, p.1.2.1, p.2⟩)
        (PTree.self.fst.fst.node (PTree.self.fst.snd.fst.node PTree.self.snd))
  obtain ⟨c, hc, eq⟩ := PEval.exists_coords (e := ext e fun a => ι a → F2) (v := fun p => δ p.1)
    (f := fun p x => if (fun i => w p.1 i x) = p.2 then 1 else 0) (tests.pull _ ptree_ext) (by ptime)
    (eδ.pull _ (ptree_ext.ext_map _)) (.indicator (ew.pull _ (ptree_ext.ext_map _)) .var)
    (fun p y => ((DegLE.of_card_le le_rfl fun z => if z = y.2 then (1 : F2) else 0).comp
      (f := fun x s => Sum.elim (ans p.1) (Y p.1 y.1) s x) fun j =>
        Sum.rec (motive := fun s => DegLE (Sum.elim (ans p.1) (Y p.1 y.1) s) d) (deg p.1).1
          ((deg p.1).2.2 y.1) j.1).mono
      ((mul_comm ..).trans_le (Nat.mul_le_mul_left d (by simp [n]))))
    fun ⟨a, b⟩ => by
      obtain ⟨p, hp, eq⟩ := (h a).exists_sum (f := fun x => if (fun i => w a i x) = b then 1 else 0)
        (det_mono Set.subset_union_right (mem_det_range.2 ⟨fun y => if y = b then 1 else 0, fun _ => rfl⟩))
      simp only [← Set.Sum.elim_range, mem_det_range] at hp
      choose Φ hΦ using hp
      refine (Submodule.mem_span_range_iff_exists_fun F2).2 ⟨fun y => Φ y.1 y.2, eq.symm ▸ funext fun x => ?_⟩
      simp [δ, Fintype.sum_prod_type, hΦ]
  refine ⟨fun a y x => c ⟨a, y.1⟩ (y.2, fun s => Sum.elim (ans a) (Y a y.2) s x),
    ⟨fun p z => c ⟨p.1, p.2.1⟩ (p.2.2, z), ?_, fun _ _ => rfl⟩, fun a b x => (congrFun (eq ⟨a, b⟩) x).trans ?_⟩
  · exact hc.unlam.pull (fun p : Σ p : Σ a, (ι a → F2) × K a, Ans p.1 ⊕ κ p.1 → F2 => ⟨⟨p.1.1, p.1.2.1⟩, p.1.2.2, p.2⟩)
      ((PTree.self.fst.fst.node PTree.self.fst.snd.fst).node (PTree.self.fst.snd.snd.node PTree.self.snd))
  · simp [δ, Fintype.sum_prod_type]

end Pke.UNormalForm
