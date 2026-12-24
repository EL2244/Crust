import Vrf.Vole.Count.Witness
import Vrf.Vole.Witness.Complete
/-! # The premises hold together at nine trees, 112 bits and commitments of 17 bytes -/
noncomputable section
namespace Vrf.Vole.Count.Witness
open Classical Common Qrom Gadget Function
open Vole.Witness (G rel sizes ops)

theorem mult_inj {S C : Type} {h : S → C} (i : Injective h) (s : S) : mult h s = 1 := by simp [mult, i.eq_iff]
theorem light {H : Type} (T : Nodes H) {x : ℝ} (hx : 0 < x) (n) : Light T x n fun _ _ => 0 := by
  induction n with
  | zero => intro _ _; simpa
  | succ n ih => exact ⟨fun _ _ => by simpa, by simpa using ih⟩
theorem fixing {H C : Type} [Fintype H] (T : Nodes H) {n} {com : Idx n → Bits H → C} (i : ∀ j, Injective (com j)) {x : ℝ} (hx : 0 < x) :
    ¬ Heavy T x com ∧ (∀ c, ¬ Ambiguous T com c) ∧ ∀ j, Even 64 (2 ^ (-6 : ℤ)) (com j) := by
  refine ⟨by simpa [Heavy, mult_inj (i _)] using light T hx n, ?_, fun j => ⟨by simp [mult_inj (i j)], ?_⟩⟩
  · rintro c ⟨t, h, p, s, s', ne, k, k'⟩
    exact ne (by rw [← kid_add T p s, ← kid_add T p s', i _ ((k 0).trans (k' 0).symm), i _ ((k 1).trans (k' 1).symm)])
  · simp only [mult_inj (i j), Nat.cast_one, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) (le_add_of_nonneg_right (by positivity))

abbrev z := sizes (2 ^ 48 / 9)
abbrev Com := Bits (Fin 136)
abbrev X := leanSpace G (Fin 128) (Fin 8) Empty Com 8 4 z
abbrev O := ops (2 ^ 48 / 9)
abbrev x (i : Fin G.τ) : ℝ := least (G.n i + 1) 17
abbrev o (u : Pt rel X) : Bool := isLeaf u || isNode u
/-- A table whose commitments hold the seed, and one whose commitments are zero. -/
def holding : Tab rel X
  | .leaf _ _ _ s => (fun k => s ⟨k % 128, Nat.mod_lt _ (by omega)⟩, 0, 0)
  | _ => Classical.arbitrary _
def zero : Tab rel X
  | .leaf .. => 0
  | _ => Classical.arbitrary _
def proof : Proof O := ⟨(), 0, 0, fun _ => 0, 0, (), 0, (), nofun, 0, 1, (0 : Fin (2 ^ 32))⟩
/-- It hashes one leaf, and names a salt with commitments. -/
def player : Run X rel (z.Salt × G.Leaves Com) := (fun t => (0, fun _ _ => t.1)) <$> at' (X := X) (.leaf 0 (0 : Fin 9) 0 0)

/-- Points, answers, tables, chains, hashes and proofs exist. -/
theorem types_met : Nonempty (Pt rel X) ∧ (∀ u : Pt rel X, Nonempty u.Ans) ∧ Nonempty (Tab rel X) ∧ Nonempty (X.Chain rel) ∧
    Nonempty (Ops (S := G.lean (Fin 128) (Fin 8) Empty Com 8 4) rel (Pt rel X) Pt.Ans) ∧ Nonempty (Proof O) ∧
    Nonempty (Rel.Mat (S := G.lean (Fin 128) (Fin 8) Empty Com 8 4) rel) :=
  ⟨⟨.leaf 0 (0 : Fin 9) 0 0⟩, fun _ => inferInstance, ⟨zero⟩, ⟨O.C⟩, ⟨O⟩, ⟨proof⟩, ⟨0⟩⟩
theorem card_com : Fintype.card Com = 2 ^ (8 * 17) := by simp
theorem caps (i) : Cap (2 ^ (G.n i + 1)) (Fintype.card Com) (x i) := by
  rw [card_com, Nat.cast_pow, x, show G.n i + 1 = depth 9 112 i by revert i; decide]
  exact (numbers.1 (9, 112, 17) (by decide +kernel)).2.1 i
/-- The sizes meet the conditions of both lemmas, and fresh tables exist. -/
theorem sizes_met : ((9, 112, 17) ∈ sets ∧ G.τ = 9 ∧ Fintype.card Com = 2 ^ (8 * 17) ∧
      ∀ i, G.n i + 1 = 112 / 9 + if i.val < 112 % 9 then 1 else 0) ∧
    (Fintype.card (Fin 128) = 128 ∧ 2 ^ 136 ≤ Fintype.card Com ∧ G.τ ≤ 32 ∧
      ∀ i, G.n i < 64 ∧ Cap (2 ^ (G.n i + 1)) (Fintype.card Com) (x i)) ∧
    ((2 : ℝ) ^ Fintype.card (Fin 128) / Fintype.card Com ≤ 1 / 256 ∧ (1 / 256 : ℝ) < (64 : ℕ) ∧ Real.exp (3 * (1 / 256)) ≤ 1 + 1 / 64 ∧
      ∀ i, (2 : ℝ) ^ G.n i * 2 ^ Fintype.card (Fin 128) / Fintype.card Com ≤ 16 ∧ 16 < x i) ∧
    Cap (2 ^ (12 + 1)) (2 ^ 136) 148 ∧ ∃ τ : PMF (Tab rel X), Fresh τ id update Pt.law o := by
  have n : ∀ i, G.n i < 64 ∧ G.n i ≤ 12 ∧ 16 < least (G.n i + 1) 17 := by decide
  refine ⟨⟨by decide +kernel, rfl, card_com, by decide⟩, ⟨by simp, card_com.ge, by decide, fun i => ⟨(n i).1, caps i⟩⟩,
    ⟨by norm_num [card_com], by norm_num, by linarith [exp_small], fun i => ⟨?_, by exact_mod_cast (n i).2.2⟩⟩,
    (numbers.1 (9, 112, 17) (by decide +kernel)).2.1 (0 : Fin 9), _, fresh_drawOn _ fun u hu => Finset.mem_toList.2 (finite_tree.mem_toFinset.2 hu)⟩
  have : (2 : ℝ) ^ G.n i ≤ 2 ^ 12 := pow_le_pow_right₀ one_le_two (n i).2.1
  rw [card_com, Fintype.card_fin, div_le_iff₀ (by positivity)]; push_cast; linarith
/-- On the first table nothing is heavy, ambiguous or spoilt, and the proof opens. On the second, each event occurs. -/
theorem tables_met : (∀ y, ¬ Spoilt x 64 (2 ^ (-6 : ℤ)) holding y) ∧
    (∀ σ i (T : Nodes (Fin 128)), ¬ Heavy T (x i) (com O holding σ i) ∧ ∀ c, ¬ Ambiguous T (com O holding σ i) c) ∧
    (∀ g σ, (∃ F q, val g (O.recover σ proof) = some (F, q)) ∧ ∃ s, val g (O.T.regrow σ proof.later.c proof.opening) = some s) ∧
    ∀ σ, Twinned zero (σ, 0) ∧ Spoilt x 64 (2 ^ (-6 : ℤ)) zero (σ, 0) ∧ Shared zero {(σ, ⟨(0 : Fin 9), 0⟩, 0)} ∧
      OpensAmbiguous O zero σ proof := by
  have inj (σ i j) : Injective (leafCom holding σ i j) := fun s s' e => funext fun k => by
    simpa [leafCom, holding, Nat.mod_eq_of_lt k.2] using congrFun e (k.castLE (by omega))
  have pos (i) : 0 < x i := by exact_mod_cast (by revert i; decide : 0 < least (G.n i + 1) 17)
  have opens (g σ) : ∃ s, val g (O.T.regrow σ proof.later.c proof.opening) = some s := ⟨_, val_map ..⟩
  refine ⟨fun y h => ?_, fun σ i T => ⟨(fixing T (inj σ i) (pos i)).1, (fixing T (inj σ i) (pos i)).2.1⟩, fun g σ => ⟨?_, opens g σ⟩,
    fun σ => ?_⟩
  · have f (i) := fixing (nodes holding y.1 i) (inj y.1 i) (pos i)
    rcases h with ⟨i, h | ⟨j, h⟩⟩ | ⟨i, h⟩
    exacts [(f i).1 h, h ((f i).2.2 j), (f i).2.1 _ h]
  · obtain ⟨s, e⟩ := opens g σ
    simp only [Ops.recover, val_bind, e, val_pure]; exact ⟨_, _, rfl⟩
  · have t : Twinned zero (σ, 0) := ⟨(0 : Fin 9), 11, rfl, 0, 0, 1, zero_ne_one, fun _ => rfl, fun _ => rfl⟩
    obtain ⟨s, e⟩ := opens zero σ
    exact ⟨t, .inr t, ⟨_, Finset.mem_singleton_self _, 1, one_ne_zero, rfl⟩,
      s, e, (0 : Fin 9), part proof.later.c _ + 1, by simp, s (0 : Fin 9) (part proof.later.c _ + 1) + 1, by simp, rfl⟩
/-- Tests exist that pass on the events alone and do pass on the second table, and a player with one call at a leaf keeps its counts. -/
theorem games_met : (∃ check : _ → Run X rel Prop, (∀ g y, True ∈ (fixed g (check y)).support → Spoilt x 64 (2 ^ (-6 : ℤ)) g y) ∧
      (∀ g y, True ∈ (fixed g (check y)).support → ∃ v ∈ [y], Spoilt x 64 (2 ^ (-6 : ℤ)) g v) ∧
      True ∈ (fixed zero (check (0, 0))).support) ∧
    (∃ check : Spot X → Run X rel Prop, (∀ g y, True ∈ (fixed g (check y)).support → Shared g {y}) ∧
      True ∈ (fixed zero (check (0, ⟨(0 : Fin 9), 0⟩, 0))).support) ∧
    Law.Calls o player 1 ∧ Counted Qrom.all o 1 1 1 1 player ∧ Counted Qrom.all isLeaf 1 1 1 1 player ∧
    Law.Calls (Sum.elim (fun _ : Unit => false) o) (Nizk.own (RG := fun _ => Bool) player) 1 := by
  obtain ⟨c, hc⟩ := checks.1 G (Fin 128) (Fin 8) Empty Com 8 4 z rel x 64 (2 ^ (-6 : ℤ))
  obtain ⟨d, hd⟩ := checks.2 _ rel X
  have count {m} (h : Law.Calls m player 1) : Counted Qrom.all m 1 1 1 1 player :=
    ((closed _ _ _ player Qrom.all m).2 _ _ _ _ ((closed _ _ _ player Qrom.all m).1 1 h)).1 _ _ _ _ zero_le_one zero_le_one zero_le_one le_rfl
  refine ⟨⟨c, by simp [hc], by simp [hc], ?_⟩, ⟨fun y => d {y}, by simp [hd], ?_⟩, ⟨le_rfl, fun _ => trivial⟩,
    count ⟨le_rfl, fun _ => trivial⟩, count ⟨le_rfl, fun _ => trivial⟩, le_rfl, fun _ => trivial⟩
  · simpa [hc] using (tables_met.2.2.2 0).2.1
  · simpa [hd] using (tables_met.2.2.2 0).2.2.1
def see (y : z.Salt × G.Leaves Com) : List (z.Salt × G.Leaves Com) := [y, (y.1 + 1, y.2)]
/-- For outputs that name two salts, a test that passes on an ambiguous twig alone, and does pass on the second table, meets both clauses. -/
theorem many_met : (∀ y, (see y).length ≤ 2) ∧ ∃ check : _ → Run X rel Prop, True ∈ (fixed zero (check (0, 0))).support ∧
    (∃ x : Fin G.τ → ℝ, (∀ i, Cap (2 ^ (G.n i + 1)) (Fintype.card Com) (x i)) ∧
      ∀ g y, True ∈ (fixed g (check y)).support → ∃ v ∈ see y, Spoilt x 64 (2 ^ (-6 : ℤ)) g v) ∧
    ∀ g y, True ∈ (fixed g (check y)).support → ∃ v ∈ see y, Twinned g v := by
  let l := (finite_tree (R := rel) (X := X)).toFinset.toList
  have e (g y) : fixed g ((fun t => ∃ v ∈ see y, Twinned t v) <$> peek zero l) = .pure (∃ v ∈ see y, Twinned g v) := by
    obtain ⟨a, b⟩ := peek_eq g zero l
    have b u (hu : isLeaf u || isNode u) := b u (Finset.mem_toList.2 (finite_tree.mem_toFinset.2 hu))
    rw [fixed_eq_val g (noDraw_map _ a), val_map]
    generalize val g (peek _ l) = g' at b
    have n : nodes g' = nodes g := by funext σ i n p s; unfold nodes; split_ifs; exacts [b _ rfl, rfl]
    have c : leafCom g' = leafCom g := by funext σ i j s; exact congrArg Prod.fst (b _ rfl)
    simp only [Twinned, n, c]
  have t (g y) (h : True ∈ (fixed g ((fun t => ∃ v ∈ see y, Twinned t v) <$> peek zero l)).support) : ∃ v ∈ see y, Twinned g v := by
    rw [e, PMF.mem_support_pure_iff] at h; exact h ▸ trivial
  refine ⟨fun _ => le_rfl, fun y => (fun t => ∃ v ∈ see y, Twinned t v) <$> peek zero l, ?_,
    ⟨x, caps, fun g y h => (t g y h).imp fun _ k => ⟨k.1, .inr k.2⟩⟩, t⟩
  rw [e, PMF.mem_support_pure_iff]
  exact (eq_true ⟨_, List.mem_cons_self, (tables_met.2.2.2 0).1⟩).symm
abbrev X' := leanSpace G (Fin 128) (Fin 8) Empty (Bits (Fin 256)) 8 4 z
/-- It hashes one leaf, and names that seed. -/
def opener : Run X' rel (Spot X') := (fun _ => (0, ⟨(0 : Fin 9), 0⟩, 0)) <$> at' (X := X') (.leaf 0 (0 : Fin 9) 0 0)
/-- With seeds of 128 bits and commitments of 256 bits: fresh tables, an exact test, and a player that names one seed. -/
theorem leaves_met : Fintype.card (Bits (Fin 128)) = 2 ^ 128 ∧ Fintype.card (Bits (Fin 256)) = 2 ^ 256 ∧
    (∃ τ : PMF (Tab rel X'), Fresh τ id update Pt.law isLeaf) ∧
    (∃ check : Spot X' → Run X' rel Prop, ∀ g y, True ∈ (fixed g (check y)).support ↔ Shared g {y}) ∧
    Counted Qrom.all isLeaf 1 1 1 1 opener ∧
    Law.Calls (Sum.elim (fun _ : Unit => false) isLeaf) (Nizk.own (RG := fun _ => Bool) opener) 1 := by
  obtain ⟨d, hd⟩ := checks.2 _ rel X'
  have one : Law.Calls isLeaf opener 1 := ⟨le_rfl, fun _ => trivial⟩
  exact ⟨by simp, by simp, ⟨_, fresh_drawOn _ fun u hu => Finset.mem_toList.2 (finite_leaf.mem_toFinset.2 hu)⟩,
    ⟨fun y => d {y}, by simp [hd]⟩,
    ((closed _ _ _ opener Qrom.all _).2 _ _ _ _ ((closed _ _ _ opener Qrom.all _).1 1 one)).1 _ _ _ _ zero_le_one zero_le_one zero_le_one le_rfl,
    le_rfl, fun _ => trivial⟩
end Vrf.Vole.Count.Witness
