import MerkleKeySize.Short.Construction

/-!
# The short-key scheme works

Along a path every mask but the last cancels, and the terms add up to Bob's test, which is zero on Alice's row. So
decapsulation fails only if a wrong solution to one of her puzzles has the right tag.
-/

noncomputable section
namespace MerkleKeySize.Short
open Cryptography Finset

variable {P : Short} {Key : Type} {j : P.Row} {z : P.Column → Bool} {g : P.Graph}

/-! ## The sum along a path -/

@[simp] theorem walk_zero : walk j z 0 = .query (.start j) := rfl

theorem run_walk_succ (i : P.Column) : (walk j z i.succ).run g =
    ((g (.step i ((walk j z i.castSucc).run g).1 (z i))).1,
      ((walk j z i.castSucc).run g).2 + (g (.step i ((walk j z i.castSucc).run g).1 (z i))).2) := by
  simp [walk]

theorem asked_walk_succ (i : P.Column) :
    (walk j z i.succ).asked g = (walk j z i.castSucc).asked g ++ [.step i ((walk j z i.castSucc).run g).1 (z i)] := by
  simp [walk]

theorem length_asked_walk (i : Fin (P.a + 1)) : ((walk j z i).asked g).length = i + 1 := by
  induction i using Fin.induction <;> simp [asked_walk_succ, *]

theorem start_mem_asked_walk (i : Fin (P.a + 1)) : .start j ∈ (walk j z i).asked g := by
  induction i using Fin.induction <;> simp [asked_walk_succ, *]

/-- **Bob's test, (6.1).** It is zero if `z` has the counts `y` and agrees with `row` on `C`. -/
def test (y : P.Counts) (C : Finset P.Column) (row z : P.Column → Bool) (αβ : P.Coefficients) : P.F :=
  ∑ k, αβ.1 k * ((counts z k : ℕ) - (y k : ℕ)) + ∑ i ∈ C, αβ.2 i * ((z i).toNat - (row i).toNat)

theorem sum_column {M : Type} [AddCommMonoid M] (f : P.Column → M) : ∑ i, f i = ∑ k, ∑ t, f (P.column (k, t)) := by
  rw [← P.column.sum_comp, Fintype.sum_prod_type]

@[simp] theorem segment_column (p : Fin P.c × Fin P.n) : segment (P.column p) = p.1 := by simp [segment]

theorem counts_eq_sum (z : P.Column → Bool) (k : Fin P.c) : (counts z k : ℕ) = ∑ t, (z (P.column (k, t))).toNat := by
  simp only [counts, card_filter]
  exact sum_congr rfl fun t _ => by cases z (P.column (k, t)) <;> rfl

/-- The labels of a full path add up to the mask at its end, plus the test. -/
theorem walk_sum (y : P.Counts) (C : Finset P.Column) (M : P.Table) (αβ : P.Coefficients) (φ : P.Masks)
    (heads : P.Edge → P.Position) (hg : g = masked (term y C (M · ·) αβ) φ heads) :
    ((walk j z (Fin.last _)).run g).2 = φ (Fin.last _, ((walk j z (Fin.last _)).run g).1) + test y C (M j) z αβ := by
  let unmasked i := ((walk j z i).run g).2 - φ (i, ((walk j z i).run g).1)
  have first : unmasked 0 = -∑ k, αβ.1 k * (y k : ℕ) - ∑ i ∈ C, αβ.2 i * (M j i).toNat := by
    rw [← sum_coe_sort C]
    simp [unmasked, hg, masked, Edge.layer, Edge.tailMask, term]
  have step (i : P.Column) :
      unmasked i.succ = unmasked i.castSucc + (z i).toNat * (αβ.1 (segment i) + if i ∈ C then αβ.2 i else 0) := by
    simp only [unmasked, run_walk_succ]
    generalize (walk j z i.castSucc).run g = here
    simp only [hg, masked, Edge.layer, Edge.tailMask, term]
    ring
  have telescope := (Fin.sum_univ_castSucc unmasked).symm.trans (Fin.sum_univ_succ unmasked)
  have segments : ∑ i, (z i).toNat * αβ.1 (segment i) = ∑ k, αβ.1 k * (counts z k : ℕ) := by
    simp only [sum_column, segment_column, counts_eq_sum, Nat.cast_sum, mul_sum, mul_comm]
  have columns : ∑ i, (z i).toNat * (if i ∈ C then αβ.2 i else 0) = ∑ i ∈ C, αβ.2 i * (z i).toNat := by simp [mul_comm]
  simp only [step, first, mul_add, sum_add_distrib, segments, columns] at telescope
  simp only [test, mul_sub, sum_sub_distrib]
  refine sub_eq_iff_eq_add'.1 (show unmasked (Fin.last _) = _ from ?_)
  linear_combination telescope

/-! ## What the parties compute -/

def table (O : P.Point → P.Value Key) : P.Table := fun j i => (O (.row j i)).bit

/-- The graph that Bob builds for the public key `y` and the table `M`. -/
def Coins.graph (ω : P.Coins) (y : P.Counts) (M : P.Table) : P.Graph :=
  masked (term y (univ.image ω.columns) (M · ·) ω.coefficients) ω.masks ω.heads

variable [AddCommGroup Key]

/-- The ciphertext that seals the graph `g` and the key `K`. -/
def sealed (ω : P.Coins) (g : P.Graph) (K : Key) (O : P.Point → P.Value Key) : P.Ciphertext Key :=
  (fun e => ((O (.edge e (ω.solutions e))).tag, (O (.edge e (ω.solutions e))).pad + g e),
    fun x => K + (O (.end x (ω.masks (Fin.last _, x)))).string)

variable [Fintype Key] {O : P.Point → P.Value Key}

theorem run_gen : ((P.scheme Key).gen j).run O = (counts (table O j), j, table O j) := by
  simp only [QueryAlg.bind_eq, QueryAlg.run_bind, run_queryAll]
  rfl

theorem run_enc (y : P.Counts) (ω : P.Coins × Key) :
    ((P.scheme Key).enc y ω).run O = (sealed ω.1 (ω.1.graph y (table O)) ω.2 O, some ω.2) := by
  simp only [QueryAlg.bind_eq, QueryAlg.run_bind, run_queryAll]
  rfl

/-! ## Cost -/

theorem card_edge : Fintype.card P.Edge = P.N + P.a * (P.width * 2) := by
  simp [← Fintype.card_congr (proxy_equiv% P.Edge)]

/-- Bob reads his columns in every row, makes a puzzle for every edge, and locks the key at every last node. -/
theorem bob_cost (cheap : P.width ≤ P.D) : P.N * P.samples + (Fintype.card P.Edge + P.width) ≤ P.W := by
  have root : P.root ≤ P.a := (Nat.le_self_pow two_ne_zero _).trans (Nat.le_mul_of_pos_left P.n (NeZero.pos P.c))
  have reads : P.N * P.samples + 4 * (P.a * P.D) = P.W := by simp only [N, samples, W, a, n]; ring
  have rows : P.N ≤ P.D * P.a := Nat.mul_le_mul_left _ root
  rw [card_edge]
  linarith [Nat.mul_le_mul_left P.a cheap, Nat.le_mul_of_pos_left P.D (NeZero.pos P.a)]

theorem scheme_queries (cheap : P.width ≤ P.D) : (P.scheme Key).QueriesAtMost P.W := by
  refine ⟨fun O j ct => ?_, fun O y ω => le_trans ?_ (bob_cost cheap)⟩
  · have : P.a + ((P.a + 1) * P.D + 1) ≤ P.W := by
      have : P.W = 68 * (P.a * P.D) := by simp only [W, a]; ring
      linarith [Nat.le_mul_of_pos_left P.D (NeZero.pos P.a), Nat.le_mul_of_pos_right P.a (NeZero.pos P.D), NeZero.pos P.a]
    simpa [KEM.aliceQueries, openEdge, List.length_flatMap, length_asked_walk] using this
  · simp only [QueryAlg.bind_eq, QueryAlg.pure_eq, QueryAlg.asked_bind, QueryAlg.asked_ret, List.append_nil,
      List.length_append, length_asked_queryAll, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, ZMod.card]
    gcongr
    exact card_image_le.trans (by simp)

/-! ## Failure -/

/-- If no puzzle on her path has a second solution, then Alice obtains the key. -/
theorem run_dec (ω : P.Coins) (K : Key) (hg : g = ω.graph (counts (table O j)) (table O))
    (unique : ∀ e ∈ (walk j (table O j) (Fin.last _)).asked g, ∀ d,
      (O (.edge e d)).tag = (O (.edge e (ω.solutions e))).tag → d = ω.solutions e) :
    ((P.scheme Key).dec (j, table O j) (sealed ω g K O)).run O = some K := by
  have opens : (walk j (table O j) (Fin.last _)).run (fun e => (openEdge (sealed ω g K O) e).run O) =
      (walk j (table O j) (Fin.last _)).run g := QueryAlg.run_congr fun e he => by
    have := unique e he _
      (Classical.epsilon_spec (p := fun d => (O (.edge e d)).tag = (O (.edge e (ω.solutions e))).tag) ⟨_, rfl⟩)
    simp [openEdge, sealed, this]
  simp only [QueryAlg.bind_eq, QueryAlg.run_bind, QueryAlg.run_subst, opens]
  simp [walk_sum _ _ _ _ _ _ hg, test, sealed]

theorem scheme_failure : (P.scheme Key).failure ≤ (P.a + 1) * P.D / P.p := by
  classical
  rw [KEM.failure, KEM.agreement, ← Law.pr_not, KEM.pr_session]
  refine Law.ex_le_const _ fun j => Law.ex_le_const _ fun ω => ?_
  let path (M : P.Table) := (walk j (M j) (Fin.last _)).asked (ω.1.graph (counts (M j)) M)
  let ambiguous e (O : P.Point → P.Value Key) :=
    ∃ d, Point.edge e d ≠ .edge e (ω.1.solutions e) ∧ (O (.edge e d)).tag = (O (.edge e (ω.1.solutions e))).tag
  refine (Law.pr_mono _ (E' := fun O => ∃ e ∈ (path (table O)).toFinset, ambiguous e O) fun O disagree => ?_).trans ?_
  · by_contra clear
    have := run_dec (O := O) (j := j) ω.1 ω.2 rfl fun e he d same => not_not.1 fun ne =>
      clear ⟨e, List.mem_toFinset.2 he, d, by simpa using ne, same⟩
    rw [run_gen, run_enc, this] at disagree
    exact disagree ⟨nofun, rfl⟩
  -- The path depends on the table, which is independent of the tags.
  let setTable (O : P.Point → P.Value Key) (M : P.Table) : P.Point → P.Value Key
    | .row j i => { O (.row j i) with bit := M j i }
    | x => O x
  have part : IsPart table setTable := ⟨fun _ _ => rfl, fun _ => funext (by rintro (_ | _ | _) <;> rfl),
    fun _ _ _ => funext (by rintro (_ | _ | _) <;> rfl)⟩
  have tag : IsPart (Value.tag (P := P) (Key := Key)) fun v t => { v with tag := t } := {}
  rw [pr_resample part, ex_pr_comm]
  refine Law.ex_le_const _ fun M => ((randomOracle _ _).pr_exists_mem_le_card_mul (path M).toFinset (E := ambiguous) fun e _ =>
    pr_same_tag_le (fun t => (pr_eq_of_unif tag.law_get t).le) (Point.edge e) _).trans ?_
  rw [Fintype.card_fin, ZMod.card, mul_one_div, mul_div_assoc]
  gcongr
  exact_mod_cast (List.toFinset_card_le _).trans (length_asked_walk _).le

end MerkleKeySize.Short
