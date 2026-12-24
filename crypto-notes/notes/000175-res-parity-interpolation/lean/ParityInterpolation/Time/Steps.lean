import ParityInterpolation.Games.Levels
import Shared.Complexity.Classes.OracleCalculus
import Shared.Complexity.PolyTime.Binary.Int

/-!
# Doubling and raising take polynomial time, apart from their calls

The shared library writes `PTime e f` if `f a` is computed from the code `e a` in polynomial time, and `OTime e f O` if this is
done with the oracle `O a`. The parameters are given in unary, so "polynomial" includes their values.

Its other words are these. `BTime` is `PTime` for a number in binary. `PBound e n` says that the number `n a` is polynomial,
`SmallIf e P` that data with the property `P` have polynomial length, and `Listed e V` that the type `V a` can be listed. The
code `ext e β` adds a variable of type `β`, `sub e P` adds the promise `P`, and `paddedBy T` adds the number `T a` in unary.
-/

noncomputable section

namespace ParityInterpolation

open Finset Complexity

variable {α α' : Type} {e : α → Tree} {e' : α' → Tree} {O : α → Tree → Tree}

/-! ## More rules for oracles -/

section

variable {ι β γ : α → Type} [∀ a, Coded (ι a)] [∀ a, Finite (ι a)] [∀ a, Coded (β a)] [∀ a, Coded (γ a)]

theorem oTime_table {f : ∀ a, ι a → β a} (hι : Listed e ι) (hf : OTime (ext e ι) (fun p => f p.1 p.2) fun p => O p.1) :
    OTime e f O :=
  OTime.map (f := fun a i => (⟨i, f a i⟩ : Σ _ : ι a, β a)) (PTime.allOf hι)
    (hf.apply fun p y => (⟨p.2, y⟩ : Σ _ : ι p.1, β p.1))

theorem oTime_iterate {f : ∀ a, β a → β a} {n : α → ℕ} {x : ∀ a, β a} {P : ∀ a, β a → Prop} (small : SmallIf e P)
    (inv : ∀ a, ∀ i ≤ n a, P a ((f a)^[i] (x a)))
    (hf : OTime (sub (ext e β) fun p => P p.1 p.2) (fun p => f p.1.1 p.1.2) fun p => O p.1.1) (hn : PTime e n)
    (hx : PTime e x) : OTime e (fun a => (f a)^[n a] (x a)) O :=
  let ⟨_, hb, le⟩ := small
  .trajectory (σ := fun a i => (f a)^[i] (x a)) hn hx hb (fun a i hi => le a _ (inv a i hi)) <|
    (hf.pull (fun p : Σ a, Fin (n a) => ⟨⟨p.1, (f p.1)^[p.2] (x p.1)⟩, inv _ _ p.2.2.le⟩)
      (by exact PTree.self.fst.fst.node PTree.self.snd)).congr fun _ => Function.iterate_succ_apply' ..

/-- What is computed from short data is short. -/
theorem smallIf_range (h : Bounded e β) (f : ∀ a, β a → γ a) (hf : PTime (ext e β) fun p => f p.1 p.2) :
    SmallIf e fun a y => ∃ x, f a x = y :=
  let ⟨b, hb, le⟩ := PBound.exists_forall_le hf.size h
  ⟨b, hb, fun a _ ⟨x, eq⟩ => eq ▸ le ⟨a, x⟩⟩

end

/-! ## Instances as data -/

instance : Coded Parameters := .comap (fun P => (P.r, P.N, P.D, P.R)) fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h => by cases h; rfl

instance {V : Type} [Coded V] [Finite V] : Coded (Arena V) :=
  .comap (fun G => (G.owner, G.child)) fun ⟨_, _⟩ ⟨_, _⟩ h => by cases h; rfl

instance {V Λ : Type} [Coded V] [Finite V] [Coded Λ] [Finite Λ] : Coded (Instance V Λ) :=
  .comap (fun I => (I.root, fun l => Binary.mk (I.weight l), I.won, I.labels)) fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h => by
    simpa [funext_iff] using h

/-- The weights are of the form `1 / k` with `k ≤ W`, so they take few bits. -/
def Instance.SimpleWeights {V Λ : Type} (I : Instance V Λ) (W : ℕ) : Prop := ∀ l, ∃ k ≤ W, I.weight l = 1 / (k : ℕ)

variable {V Λ Γ : α → Type} [∀ a, Coded (V a)] [∀ a, Fintype (V a)] [∀ a, Coded (Λ a)] [∀ a, Fintype (Λ a)]
  [∀ a, Coded (Γ a)] [∀ a, Fintype (Γ a)] {I : ∀ a, Instance (V a) (Λ a)} {W : α → ℕ}

@[ptime] theorem btime_weight {l : ∀ a, Λ a} (hI : PTime e I) (hl : PTime e l) : BTime e fun a => (I a).weight (l a) :=
  PTime.app (fun a l => Binary.mk ((I a).weight l)) l (PTree.snd hI).fst hl

@[ptime] theorem ptime_labels {p : ∀ a, V a} (hI : PTime e I) (hp : PTime e p) : PTime e fun a => (I a).labels (p a) :=
  PTime.app (fun a => (I a).labels) p (PTree.snd hI).snd.snd hp

theorem smallIf_simpleWeights (hV : Listed e V) (hΛ : Listed e Λ) (hW : PTime e W) :
    SmallIf e fun a (I : Instance (V a) (Λ a)) => I.SimpleWeights (W a) := by
  refine (smallIf_range (β := fun a => V a × (Λ a → Fin (W a + 1)) × Finset (V a) × (V a → Finset (Λ a))) (by ptime)
    (fun _ x => Instance.mk x.1 (fun l => 1 / ((x.2.1 l).val : ℕ)) x.2.2.1 x.2.2.2) (by polytime)).mono fun a I simple => ?_
  choose k le eq using simple
  exact ⟨(I.root, fun l => ⟨k l, Nat.lt_succ_of_le (le l)⟩, I.won, I.labels), by simp only [← eq]⟩

/-- Any computation with the oracle `O` may call the solver `A` on instances with simple weights. -/
def Callable (e : α → Tree) (O : α → Tree → Tree) (W : α → ℕ) (A : ∀ a, Solver (V a) (Γ a) (Λ a)) : Prop :=
  ∀ ⦃α' : Type⦄ ⦃e' : α' → Tree⦄ (φ : α' → α), (PTree e' fun a => e (φ a)) → ∀ I : ∀ a, Instance (V (φ a)) (Λ (φ a)),
    PTime e' I → (∀ a, (I a).SimpleWeights (W (φ a))) → OTime e' (fun a => A (φ a) (I a)) fun a => O (φ a)

theorem Callable.pull {A : ∀ a, Solver (V a) (Γ a) (Λ a)} (h : Callable e O W A) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    Callable e' (fun a => O (φ a)) (fun a => W (φ a)) fun a => A (φ a) :=
  fun _ _ ψ hψ => h (fun a => φ (ψ a)) (hφ.pull ψ hψ)

theorem Callable.weaken {ι : α → Type} [∀ a, Coded (ι a)] {A : ∀ a, Solver (V a) (Γ a) (Λ a)} (h : Callable e O W A) :
    Callable (ext e ι) (fun p => O p.1) (fun p => W p.1) fun p => A p.1 := h.pull Sigma.fst ptree_ext

theorem Callable.of_oracle {n : α → ℕ} {A : ∀ a, Solver (V a) (Γ a) (Fin (n a))} (hΓ : Listed e Γ) (hn : PTime e n)
    (correct : ∀ a I, I.SimpleWeights (W a) → O a (enc (n a, I)) = enc (A a I)) : Callable e O W A := by
  intro _ e' φ hφ I hI simple
  have hΓ := hΓ.pull φ hφ
  have hn := hn.pull φ hφ
  have short : Bounded e' fun a => Answer (Γ (φ a)) (Fin (n (φ a))) := by ptime
  exact (OTime.ask_of_short (O := fun a => O (φ a)) (hn.pair hI) ((short.psize fun a => A (φ a) (I a)).of_le fun a =>
    (congrArg Tree.size (correct _ _ (simple a))).le)).congr (f' := fun a => enc (A (φ a) (I a))) fun a =>
      (correct _ _ (simple a)).symm

theorem Callable.renamed {m n : α → ℕ} {A : ∀ a, Solver (V a) (Γ a) (Fin (m a * n a))} (h : Callable e O W A) (hV : Listed e V)
    (hΓ : Listed e Γ) (hm : PTime e m) (hn : PTime e n) : Callable e O W fun a => renamed finProdFinEquiv (A a) := by
  intro _ _ φ hφ I hI simple
  have hV := hV.pull φ hφ
  have hΓ := hΓ.pull φ hφ
  have hm := hm.pull φ hφ
  have hn := hn.pull φ hφ
  exact (h φ hφ (fun a => (I a).rename finProdFinEquiv) (by polytime) fun a _ => simple a _).apply
    (fun _ answer => answer.map fun L g => (L g).image finProdFinEquiv.symm) (by polytime)

variable [∀ a, DecidableEq (Λ a)]

/-! ## One move, merging, and doubling the depth -/

theorem ptime_oneMove [∀ a, DecidableEq (V a)] {d : α → ℕ} {G : ∀ a, Arena (V a)} (hd : PTime e d) (hG : PTime e G)
    (hI : PTime e I) : PTime e fun a => oneMove (d a) (G a) (I a) := by
  have owner : PTime e fun a => (G a).owner := PTree.fst hG
  have child : PTime e fun a => (G a).child := PTree.snd hG
  polytime

omit [∀ a, Fintype (Λ a)] in
theorem ptime_merge {d : α → ℕ} {L : ∀ a, Option (Fin (d a + 2)) → Finset (Λ a)} (hd : PTime e d) (hL : PTime e L) :
    PTime e fun a => merge (L a) := .lam (by ptime) (by polytime)

theorem Callable.doubleDepth {J W₀ : α → ℕ} {T : ∀ a, Fin (J a) → ℕ} {A : ∀ a, Solver (V a) (Fin (J a)) (Λ a)}
    {A' : ∀ a, Solver (V a) (Fin (J a)) (Λ a × Fin (J a))} (hA : Callable e O W A) (hA' : Callable e O W A')
    (hV : Listed e V) (hΛ : Listed e Λ) (hJ : PTime e J) (hT : PTime e T)
    (room : ∀ a, W₀ a ≤ W a ∧ ∀ g, W₀ a * (J a * T a g) ≤ W a) : Callable e O W₀ fun a => doubleDepth (T a) (A a) (A' a) := by
  intro α' e' φ hφ I hI simple
  have hV := hV.pull φ hφ
  have hΛ := hΛ.pull φ hφ
  have hJ := hJ.pull φ hφ
  have hT := hT.pull φ hφ
  have lower := hA.pull φ hφ (Sigma.fst (β := fun a => V (φ a))) ptree_ext (fun p => { I p.1 with root := p.2 }) (by polytime)
    fun p l => (simple p.1 l).imp fun _ h => ⟨h.1.trans (room _).1, h.2⟩
  have upper := hA'.pull φ hφ (Sigma.fst (β := fun a => V (φ a) → Answer (Fin (J (φ a))) (Λ (φ a)))) ptree_ext
    (fun p => upperInstance (T (φ p.1)) (I p.1) p.2) (by polytime) fun p x => by
      obtain ⟨k, le, eq⟩ := simple p.1 x.1
      exact ⟨_, (Nat.mul_le_mul_right _ le).trans ((room _).2 x.2), by simp only [upperInstance, eq, div_div, Nat.cast_mul]⟩
  exact ((oTime_table (O := fun a => O (φ a)) (f := fun a u => A (φ a) { I a with root := u }) hV lower).bind
    (fun a below => A' (φ a) (upperInstance (T (φ a)) (I a) below)) upper).apply (fun _ M => M.map combine) (by polytime)

/-! ## Raising the quotas -/

section

variable {V Λ Γ : Type} [Fintype V] [DecidableEq V] [DecidableEq Λ] [Fintype Γ]

theorem oneRound_le (B : Solver V Γ Λ) (I : Instance V Λ) (high : Γ → Finset Λ) (K : Finset Λ) (D n : ℕ) (l : Λ) :
    (oneRound B I high)^[n] (fun l => if l ∈ K then 0 else D) l ≤ D := by
  refine (Function.iterate_le_id_of_le_id (f := oneRound B I high) (fun k l => ?_) n _ l).trans (by dsimp; split_ifs <;> omega)
  unfold oneRound
  cases B _
  exacts [le_rfl, by dsimp; split_ifs <;> omega]

theorem clues_small [Fintype Λ] [Coded Λ] (P : Parameters) (T : Γ → ℕ) (B : Solver V Γ Λ) (I : Instance V Λ) (n : ℕ) :
    (clues P T B I n).length ≤ n ∧ ∀ k ∈ clues P T B I n, ∀ l, k l ≤ P.D := by
  induction n with
  | zero => exact ⟨le_rfl, nofun⟩
  | succ n ih =>
    rw [clues_succ]
    cases eq : findClue P T B I (P.score I.weight (clues P T B I n)) with
    | none => exact ⟨ih.1.step, ih.2⟩
    | some k =>
      obtain ⟨K, -, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some eq)
      exact ⟨Nat.succ_le_succ ih.1, List.forall_mem_cons.2 ⟨oneRound_le _ _ _ _ _ _, ih.2⟩⟩

end

variable [∀ a, DecidableEq (V a)] {P : α → Parameters} {T : ∀ a, Γ a → ℕ} {B : ∀ a, Solver (V a) (Γ a) (Λ a)}

omit [∀ a, DecidableEq (Λ a)] in
theorem smallIf_concession (hΛ : Listed e Λ) (hP : PTime e P) : SmallIf e fun a (k : Concession (Λ a)) => ∀ l, k l ≤ (P a).D :=
  (smallIf_range (β := fun a => Λ a → Fin ((P a).D + 1)) (by polytime) (fun _ k l => (k l).val) (by polytime)).mono
    fun _ k le => ⟨fun l => ⟨k l, Nat.lt_succ_of_le (le l)⟩, rfl⟩

/-- The guesses can be listed, since they are few. -/
theorem ptime_guesses {π : ∀ a, Λ a → ℚ} (hΛ : Listed e Λ) (hP : PTime e P) (hπ : BTime (ext e Λ) fun p => π p.1 p.2)
    (few : PBound e fun a => (Fintype.card (Λ a) + 1) ^ (P a).r) : PTime e fun a => guesses (P a) (π a) := by
  have sets := Listed.card_le hΛ (by polytime) few
  exact PTime.congr
    (f := fun a => {K ∈ (univ : Finset {K : Finset (Λ a) // #K ≤ (P a).r}).image (·.1) | ∑ l ∈ K, π a l ≤ 1 / 2})
    (by polytime) fun a => by ext K; simp [guesses]

variable (hB : Callable e O (fun a => 2 ^ (P a).D) B) (hV : Listed e V) (hΛ : Listed e Λ) (hI : PTime e I)
include hB hV hΛ hI

omit [∀ a, DecidableEq (Λ a)] in
/-- The only calls are those of the trials, whose weights are simple whatever the weights of `I`. -/
theorem oTime_concede : OTime (sub (ext e fun a => Concession (Λ a)) fun p => ∀ l, p.2 l ≤ (P p.1).D)
    (fun p => B p.1.1 ((I p.1.1).concede p.1.2)) fun p => O p.1.1 :=
  hB.weaken (Subtype.val (p := fun p : Σ a, Concession (Λ a) => ∀ l, p.2 l ≤ (P p.1).D)) ptree_sub
    (fun p => (I p.1.1).concede p.1.2) (by polytime) fun p l => ⟨_, Nat.pow_le_pow_right two_pos (p.2 l), rfl⟩

variable (hΓ : Listed e Γ) (hP : PTime e P)
include hΓ hP

/-- A trial, with the answer of `B` at its end. -/
theorem oTime_trial {high : ∀ a, Γ a → Finset (Λ a)} {K : ∀ a, Finset (Λ a)} (hhigh : PTime e high) (hK : PTime e K) :
    OTime e (fun a => (trial (P a) (B a) (I a) (high a) (K a),
      B a ((I a).concede (trial (P a) (B a) (I a) (high a) (K a))))) O := by
  have call := oTime_concede hB hV hΛ hI
  have rounds : OTime e (fun a => trial (P a) (B a) (I a) (high a) (K a)) O :=
    oTime_iterate (smallIf_concession hΛ hP) (fun _ _ _ => oneRound_le _ _ _ _ _ _)
      (call.apply (fun p answer => answer.elim p.1.2 fun L l => if ∃ g, l ∈ L g \ high p.1.1 g then p.1.2 l - 1 else p.1.2 l)
        (by polytime)) (by polytime) (by polytime)
  exact rounds.pair (rounds.andThen
    (OTree.reindex call fun a => ⟨⟨a, trial (P a) (B a) (I a) (high a) (K a)⟩, oneRound_le _ _ _ _ _ _⟩))

variable (hT : PTime e T) (few : PBound e fun a => (Fintype.card (Λ a) + 1) ^ (P a).r)
include hT few

theorem oTime_findClue {π : ∀ a, Λ a → ℚ} (hπ : BTime (ext e Λ) fun p => π p.1 p.2) :
    OTime e (fun a => findClue (P a) (T a) (B a) (I a) (π a)) O := by
  have high : PTime e fun a => longList (P a) (T a) (π a) := .lam hΓ (by polytime)
  have each := oTime_trial (P := fun p : Σ a, Finset (Λ a) => P p.1) hB.weaken (hV.pull _ ptree_ext)
    (hΛ.pull _ ptree_ext) hI.weaken (hΓ.pull _ ptree_ext) hP.weaken high.weaken .var
  have all := OTime.map (f := fun a K => (trial (P a) (B a) (I a) (longList (P a) (T a) (π a)) K,
    B a ((I a).concede (trial (P a) (B a) (I a) (longList (P a) (T a) (π a)) K)))) (ptime_guesses hΛ hP hπ few) each
  exact (all.apply (fun _ results => (results.find? (·.2.isNone)).map (·.1)) (by polytime)).congr fun a => by
    simp [findClue, Function.comp_def]

theorem oTime_raiseQuotas : OTime e (fun a => raiseQuotas (P a) (T a) (B a) (I a)) O := by
  have score : BTime (ext (ext e fun a => List (Concession (Λ a))) fun p => Λ p.1) fun p =>
    (P p.1.1).score (I p.1.1).weight p.1.2 p.2 := by polytime
  have search := oTime_findClue (P := fun p : Σ a, List (Concession (Λ a)) => P p.1)
    (π := fun p => (P p.1).score (I p.1).weight p.2)
    hB.weaken (hV.pull _ ptree_ext) (hΛ.pull _ ptree_ext) hI.weaken (hΓ.pull _ ptree_ext) hP.weaken hT.weaken
      (few.pull _ ptree_ext) score
  have found : OTime e (fun a => clues (P a) (T a) (B a) (I a) (4 * (P a).R * (P a).N)) O :=
    oTime_iterate (.list (n := fun a => 4 * (P a).R * (P a).N) (by polytime) (smallIf_concession hΛ hP))
      (fun a n hn => (clues_small (P a) (T a) (B a) (I a) n).imp_left (·.trans hn))
      ((search.apply (fun p clue => clue.toList ++ p.2) (by polytime)).pull Subtype.val ptree_sub) (by polytime) .nil
  exact found.apply (fun a found => if found.length = 4 * (P a).R * (P a).N then none else some fun g : Option (Γ a) =>
    g.elim (shortList (P a) ((P a).score (I a).weight found))
      (longList (P a) (T a) ((P a).score (I a).weight found))) (by polytime)

end ParityInterpolation
