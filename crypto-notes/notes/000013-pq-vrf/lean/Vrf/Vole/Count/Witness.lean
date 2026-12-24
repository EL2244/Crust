import Vrf.Vole.Count.Main
/-! # Witnesses, broken variants and pins for the counts of openings -/
noncomputable section
namespace Vrf.Vole.Count.Witness
open Classical Common Qrom Gadget Finset Function

/-! ## One tree -/
variable {H C : Type}
/-- The prover's leaves. -/
def grown (T : Nodes H) (a δ : Bits H) (n : ℕ) : Idx n → Bits H :=
  val (Z := Empty) (V := fun _ => Unit) nofun (growTree (fun n p s => pure (T n p s)) a δ n)
/-- Honest commitments can be opened at each leaf, so the term N of Lemma 2 is met. -/
def Honest : Prop := ∀ (H C : Type) [Fintype H] (T : Nodes H) n (com : Idx n → Bits H → C) a δ,
  2 ^ (n + 1) ≤ (openings T com fun j => com j (grown T a δ n j)).ncard
/-- Commitments with one value, on seeds of one bit. With four leaves no sum reaches 5/2, a twig is ambiguous, and 16 openings
pass the bound 9. With two leaves no twig exists, a sum reaches 1/2, and 4 openings pass the bound 3. -/
def NeedsBoth : Prop := ∀ T : Nodes Unit,
  (¬ Heavy T (5 / 2) (n := 1) (fun _ _ => ()) ∧ Ambiguous T (n := 1) (fun _ _ => ()) (fun _ => ()) ∧
    (openings T (n := 1) (fun _ _ => ()) fun _ => ()).ncard = 16) ∧
  Heavy T (1 / 2) (n := 0) (fun _ _ => ()) ∧ ¬ Ambiguous T (n := 0) (fun _ _ => ()) (fun _ => ()) ∧
    (openings T (n := 0) (fun _ _ => ()) fun _ => ()).ncard = 4
/-- The factor 2 in N + 2x is needed: with seeds of two bits no sum reaches 7/2, and 8 openings pass 2 + 7/2. -/
def NeedsTwo : Prop := ∀ T : Nodes (Fin 2), ¬ Heavy T (7 / 2) (n := 0) (fun _ _ => ()) ∧
  (openings T (n := 0) (fun _ _ => ()) fun _ => ()).ncard = 8
/-- Commitments that fix the seed are even, light and never ambiguous. One value for two seeds is not even at k = 1, nor at t < 3. -/
def Binding : Prop := (∀ (H : Type) [Fintype H] (T : Nodes H) n c, Even 1 0 (id : Bits H → _) ∧
    ¬ Heavy T (1 / 2) (n := n) (fun _ => id) ∧ ¬ Ambiguous T (n := n) (fun _ => id) c) ∧
  (∀ t, ¬ Even 1 t fun _ : Bool => ()) ∧ ∀ k t, t < 3 → ¬ Even k t fun _ : Bool => ()

theorem grown_succ (T : Nodes H) (a δ n p b) : grown T a δ (n + 1) (Fin.snoc p b) = kid T p (grown T a δ n p) b := by
  simp [grown, growTree, split, kid]
theorem valid_grown (T : Nodes H) (a δ) {n} {ok : Idx n → Bits H → Prop} (h : ∀ j, ok j (grown T a δ n j)) (j) :
    ∃ sib, Valid T ok j sib := by
  induction n with
  | zero =>
    refine ⟨fun _ => grown T a δ 0 fun _ => j 0 + 1, fun j' e => ?_⟩
    obtain rfl : j' = fun _ => j 0 + 1 := funext fun k => by
      obtain rfl : k = 0 := Subsingleton.elim (α := Fin 1) ..
      exact (F2_ne _ _).1 fun u => e (funext fun k => by rwa [Subsingleton.elim (α := Fin 1) k 0])
    rw [regrown_zero, if_neg e]; exact h _
  | succ n ih =>
    obtain ⟨sib, k⟩ := ih (ok := both T ok) (fun p b => grown_succ T a δ n p b ▸ h _) (Fin.init j)
    exact ⟨_, Fin.snoc_init_self j ▸ (valid_succ ..).2 ⟨k, h _⟩⟩
theorem honest : Honest := by
  intro H C _ T n com a δ
  have : Prod.fst '' (openings T com fun j => com j (grown T a δ n j)) = Set.univ := Set.eq_univ_of_forall fun j =>
    (valid_grown T a δ (ok := fun j s => com j s = com j (grown T a δ n j)) (fun _ => rfl) j).elim fun sib k => ⟨(j, sib), k, rfl⟩
  refine le_trans (le_of_eq ?_) (Set.ncard_image_le (f := Prod.fst) (Set.toFinite _))
  rw [this, Set.ncard_univ]; simp
theorem mult_unit {S : Type} [Fintype S] (s : S) : mult (fun _ : S => ()) s = Fintype.card S := by simp [mult]
theorem mult_id {S : Type} (s : S) : mult id s = 1 := by simp [mult]
theorem needsBoth : NeedsBoth := fun T => by
  have all n : openings T (n := n) (fun _ _ => ()) (fun _ => ()) = Set.univ := Set.eq_univ_of_forall fun _ _ _ => rfl
  refine ⟨⟨?_, ⟨0, rfl, 0, 0, 1, by decide, fun _ => rfl, fun _ => rfl⟩, ?_⟩, ?_, fun ⟨_, h, _⟩ => by omega, ?_⟩
  · simp [Heavy, Light, mult_unit]; norm_num
  · rw [all, Set.ncard_univ]; simp
  · simp [Heavy, Light, mult_unit]; norm_num
  · rw [all, Set.ncard_univ]; simp
theorem needsTwo : NeedsTwo := fun T => by
  have all : openings T (n := 0) (fun _ _ => ()) (fun _ => ()) = Set.univ := Set.eq_univ_of_forall fun _ _ _ => rfl
  exact ⟨by simp [Heavy, Light, mult_unit]; norm_num, by rw [all, Set.ncard_univ]; simp⟩
theorem light_zero (T : Nodes H) (n) : Light T (1 / 2) n fun _ _ => 0 := by
  induction n with
  | zero => intro _ _; norm_num
  | succ n ih => exact ⟨fun _ _ => by norm_num, by simpa using ih⟩
theorem binding : Binding := by
  refine ⟨fun H _ T n c => ⟨by simp [Even, mult_id], by simpa [Heavy, mult_id] using light_zero T n, ?_⟩,
    fun t h => by simpa [mult_unit] using h.1 true, fun k t ht h => ?_⟩
  · rintro ⟨t, h, p, s, s', ne, k, k'⟩
    exact ne (by rw [← kid_add T p s, ← kid_add T p s', show kid T p s 0 = kid T p s' 0 from (k 0).trans (k' 0).symm,
      show kid T p s 1 = kid T p s' 1 from (k 1).trans (k' 1).symm])
  · have := h.2; simp [mult_unit] at this; linarith

/-! ## The proof system -/
/-- Trees of the given depths, with K = F2 and no products. -/
@[reducible] def bare (τ : ℕ) (n : Fin τ → ℕ) : Gadget :=
  { K := F2, E := Empty, Spare := Empty, τ, n, lead := fun _ => True, lift := ∑ p, .proj p, free := 0, f := nofun, g := nofun,
    weight := nofun, res := 0, treeWeight := fun _ => 0 }
/-- At each listed set the premises of Lemma1 and InRom hold together, fresh tables exist, and the bound of FewPoints is 2^B. -/
def Premises : Prop := ∀ y ∈ sets, let G := bare y.1 fun i => depth y.1 y.2.1 i - 1; let Com := Bits (Fin (8 * y.2.2))
  let x (i) : ℝ := least (depth y.1 y.2.1 i) y.2.2
  2 ^ 136 ≤ Fintype.card Com ∧ G.τ ≤ 32 ∧ (∀ i, G.n i < 64 ∧ Cap (2 ^ (G.n i + 1)) (Fintype.card Com) (x i)) ∧
  ∏ i, (2 ^ (G.n i + 1) + 2 * x i) = points y.1 y.2.1 y.2.2 ∧
  ∀ z R, ∃ τ : PMF (Tab R (leanSpace G (Fin 128) Empty Empty Com 0 4 z)), Fresh τ id update Pt.law fun u => isLeaf u || isNode u
/-- Reads the listed points. -/
def peek {Z : Type} {V : Z → Type} (g : Table V) : List Z → Prog Z V (Table V)
  | [] => pure g
  | z :: l => do let g ← peek g l; pure (update g z (← call z))
/-- Tests exist that pass exactly on spoilt outputs and on shared seeds, so InRom and LeavesInRom bound these events. -/
def Checks : Prop := (∀ (G : Gadget) (Head Tail Pad Com : Type) [Fintype Head] [Fintype Tail] [Fintype Pad] [Fintype Com]
    [Inhabited Com] dm ln z R x k t, ∃ check : _ → Run (leanSpace G Head Tail Pad Com dm ln z) R Prop,
    ∀ g y, fixed g (check y) = .pure (Spoilt x k t g y)) ∧
  ∀ (S : Shape) R (X : Space (S := S)), ∃ check : _ → Run X R Prop, ∀ g y, fixed g (check y) = .pure (Shared g y)
/-- Commitments with one value lose both games on every table. At x = 0, which fails Cap, every salt is bad. -/
def Broken : Prop := ∀ (G : Gadget) dm ln z R (g : Tab R (leanSpace G Unit Empty Empty Unit dm ln z)) i,
  (∀ y x k t, 0 < G.n i → Twinned g y ∧ Spoilt x k t g y) ∧ (∀ y k t, Spoilt 0 k t g y) ∧ ∀ σ j s, Shared g {(σ, ⟨i, j⟩, s)}
/-- With such commitments one first message has two points at one challenge, so OnePoint needs its exception. -/
def TwoPoints : Prop := ∀ (z : Sizes) (R : Rel F2 (Unit ⊕ Empty) Empty) (C sa co) (_ : Chain.Later C) g σ, ∃ F c q q', q ≠ q' ∧
  let O := leanOps (Com := Unit) (dm := 0) (ln := 0) (bare 1 0) z (R := R) C sa co
  (c, q) ∈ pointSet O g σ F ∧ (c, q') ∈ pointSet O g σ F

/-- Honest commitments have a point at each challenge, beside any corrections. -/
def EachChallenge : Prop := ∀ (G : Gadget) (Head Tail Pad Com : Type) [Fintype Head] [Fintype Tail] [Fintype Pad] [Fintype Com]
  [Inhabited Com] dm ln z R C sa co (_ : Chain.Later C) (g : Tab R (leanSpace G Head Tail Pad Com dm ln z)) σ
  (a : Fin G.τ → Bits Head) δ fix garbled c,
  ∃ q, (c, q) ∈ pointSet (leanOps G z C sa co) g σ
    (fun i j => leafCom g σ i j (grown (nodes g σ i) (a i) δ _ j), fix, garbled)

/-- The types under these claims have members. -/
def Members : Prop := ∃ (z : Sizes) (R : Rel F2 (Unit ⊕ Empty) Empty),
  Nonempty (digests (S := (bare 1 0).lean Unit Empty Empty Unit 0 0) R (leanSpace (bare 1 0) Unit Empty Empty Unit 0 0 z)).Later ∧
  Nonempty (Salting R.St z.Sent z.Salt) ∧ Nonempty (Coins z.Key z.Sent)

theorem members : Members :=
  ⟨{ Salt := Unit, Sent := Unit, D := Unit, Key := Unit, counters := 1, num := 1, den := 1, covers := false, binds := false },
    plain (St := Unit) (NQ := Empty) (NH := Empty) nofun nofun, ⟨⟨(), 0, (), nofun, 0, 0, (0 : Fin 1)⟩⟩, ⟨.hashed⟩, ⟨.fresh⟩⟩
theorem eachChallenge : EachChallenge := by
  intro G Head Tail Pad Com _ _ _ _ _ dm ln z R C sa co π g σ a δ fix garbled c
  choose sib k using fun i => valid_grown (nodes g σ i) (a i) δ (n := G.n i) (ok := fun j s =>
    leafCom g σ i j s = leafCom g σ i j (grown (nodes g σ i) (a i) δ _ j)) (fun _ => rfl) (part c i)
  refine ⟨_, ⟨Classical.arbitrary z.Sent, fix, garbled, fun p => sib p.1 p.2,
    fun i => leafCom g σ i (part c i) (grown (nodes g σ i) (a i) δ _ (part c i)), { π with c }⟩, rfl,
    recover_eq _ g σ (s := fun i => regrown (nodes g σ i) (part c i) (sib i)) ?_ (fun _ => rfl) k⟩
  simp only [leanOps, hashed, leanTrees, val_map, val_allD, val_regrowTree]
  refine congrArg some (funext fun i => congrArg (regrown · _ _) ?_)
  funext n p s; unfold nodes; split_ifs <;> rfl
theorem premises : Premises := fun y hy => by
  obtain ⟨a, b, c⟩ := sets_small.2 y hy
  have d (i) : depth y.1 y.2.1 i - 1 + 1 = depth y.1 y.2.1 i ∧ depth y.1 y.2.1 i - 1 < 64 := by unfold depth; split_ifs <;> omega
  have e : Fintype.card (Bits (Fin (8 * y.2.2))) = 2 ^ (8 * y.2.2) := by simp
  refine ⟨e ▸ Nat.pow_le_pow_right two_pos (by omega), (numbers.1 y hy).1, fun i => ⟨(d i).2, ?_⟩, ?_,
    fun z R => ⟨_, fresh_drawOn _ fun u hu => mem_toList.2 (finite_tree.mem_toFinset.2 hu)⟩⟩
  · rw [e, (d i).1, Nat.cast_pow]; exact (numbers.1 y hy).2.1 i
  · simp only [points, (d _).1]; push_cast; rfl
theorem peek_eq {Z : Type} {V : Z → Type} (g g₀ : Table V) (l : List Z) :
    NoDraw (peek g₀ l) ∧ ∀ z ∈ l, val g (peek g₀ l) z = g z := by
  induction l with
  | nil => exact ⟨trivial, nofun⟩
  | cons y l ih =>
    refine ⟨noDraw_bind ih.1 fun _ => noDraw_bind (noDraw_call _) fun _ => trivial, fun z hz => ?_⟩
    simp only [peek, val_bind, val_call, val_pure]
    by_cases e : z = y
    · subst e; simp
    · rw [update_of_ne e]; exact ih.2 z ((List.mem_cons.1 hz).resolve_left e)
theorem checks : Checks := by
  refine ⟨fun G Head Tail Pad Com _ _ _ _ _ dm ln z R x k t => ?_, fun S R X => ?_⟩
  · let l := (finite_tree (R := R) (X := leanSpace G Head Tail Pad Com dm ln z)).toFinset.toList
    refine ⟨fun y => (Spoilt x k t · y) <$> peek (Classical.arbitrary _) l, fun g y => ?_⟩
    obtain ⟨a, b⟩ := peek_eq g (Classical.arbitrary _) l
    have b u (hu : isLeaf u || isNode u) := b u (mem_toList.2 (finite_tree.mem_toFinset.2 hu))
    rw [fixed_eq_val g (noDraw_map _ a), val_map]
    generalize val g (peek _ l) = g' at b
    have n : nodes g' = nodes g := by funext σ i n p s; unfold nodes; split_ifs; exacts [b _ rfl, rfl]
    have c : leafCom g' = leafCom g := by funext σ i j s; exact congrArg Prod.fst (b _ rfl)
    simp only [Spoilt, BadSalt, Twinned, n, c]
  · let l := (finite_leaf (R := R) (X := X)).toFinset.toList
    refine ⟨fun y => (Shared · y) <$> peek (Classical.arbitrary _) l, fun g y => ?_⟩
    obtain ⟨a, b⟩ := peek_eq g (Classical.arbitrary _) l
    rw [fixed_eq_val g (noDraw_map _ a), val_map]
    have c : leafCom (val g (peek (Classical.arbitrary _) l)) = leafCom g := by
      funext σ i j s; exact congrArg Prod.fst (b _ (mem_toList.2 (finite_leaf.mem_toFinset.2 rfl)))
    simp only [Shared, c]
theorem broken : Broken := fun G _ _ _ _ g i =>
  ⟨fun y _ _ _ h => have t : Twinned g y := ⟨i, G.n i - 1, Nat.sub_add_cancel h, 0, 0, 1, zero_ne_one, fun _ => rfl, fun _ => rfl⟩
    ⟨t, .inr t⟩, fun _ _ _ => .inl ⟨i, .inl fun l => (l.top _ 0 0).not_ge (Nat.cast_nonneg _)⟩,
    fun σ j s => ⟨_, mem_singleton_self _, s + 1, by simp, rfl⟩⟩
theorem twoPoints : TwoPoints := by
  intro z R C sa co π g σ
  let O := leanOps (Com := Unit) (dm := 0) (ln := 0) (bare 1 0) z (R := R) C sa co
  let P (s : F2) : Proof O := ⟨Classical.arbitrary z.Sent, 0, 0, fun _ _ => s, fun _ => (), { π with c := 0 }⟩
  have k (s) : ∃ q, val g (O.recover σ (P s)) = some ((fun _ _ => (), 0, 0), q) ∧ q.1 (.inl (.inl ())) = s := by
    refine ⟨_, recover_eq O g σ (π := P s) (s := fun i j => if j = part 0 i then 0 else fun _ => s) ?_ (fun _ => rfl)
      fun _ _ _ => rfl, ?_⟩
    · simp only [O, leanOps, hashed, leanTrees, val_map, val_allD]; rfl
    · have sp (p) : spot (S := bare 1 0) 0 p = 0 := dif_pos trivial
      have : Unique {p : Σ i : Fin 1, Fin (0 + 1) // True} := ⟨⟨⟨0, 0⟩, trivial⟩, by decide⟩
      simp [tagsOf, Shape.tags, Shape.corrected, Shape.rows, Shape.share, P, sp, part]
      rw [sum_eq_single_of_mem 1 (mem_filter.2 ⟨mem_univ _, one_ne_zero (α := F2)⟩) fun j hj e => absurd (funext fun k => ?_) e]
      · exact congrFun (if_neg fun e => one_ne_zero (α := F2) ((congrFun e 0).trans (sp ⟨_, 0⟩))) ()
      · exact Subsingleton.elim (α := Fin 1) _ k ▸ (F2_ne _ _).1 (mem_filter.1 hj).2
  obtain ⟨q, a, b⟩ := k 0
  obtain ⟨q', a', b'⟩ := k 1
  exact ⟨_, 0, q, q', fun e => by simp [e, b'] at b, ⟨P 0, rfl, a⟩, P 1, rfl, a'⟩
theorem claim : Honest ∧ NeedsBoth ∧ NeedsTwo ∧ Binding ∧ Premises ∧ Checks ∧ Broken ∧ TwoPoints ∧ EachChallenge ∧ Members :=
  ⟨honest, needsBoth, needsTwo, binding, premises, checks, broken, twoPoints, eachChallenge, members⟩
end Vrf.Vole.Count.Witness
