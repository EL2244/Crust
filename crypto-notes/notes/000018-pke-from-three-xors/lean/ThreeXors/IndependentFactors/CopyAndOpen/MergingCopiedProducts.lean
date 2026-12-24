import ThreeXors.Background.Probability.HybridOverSubspaces
import ThreeXors.IndependentFactors.CopyAndOpen.AffineMapsAndPosts
import ThreeXors.Pads.Tree.DefinitionOfPads
import ThreeXors.ThinTables.Tables.ScalingAndMixing

/-! # Merging copies, and copying unknown terms

Lemma 21.3, Definition 21.5 and Lemma 21.6. The posts of a copy hide the old factors (`post_hides`). If the origins are
sorted into groups by a map `tgt`, then the new products of each group merge into one (`identity_merged`).

The coefficient of an unknown term is a known table times the value of a box (`Debts`). Opening the box makes it a
product, so the sum of the coefficients in a group can be copied to a single product (`Debts.identity`). -/

noncomputable section

namespace Pke.IndependentFactors

open Pke.Keys Classical

variable {X : Type} [DecidableEq X]

namespace Copy
variable {P : Pairs X} {σ : Copy P} {T : Type}

/-- The space of the cross terms that arise when the new products of the group `t` are merged (Definition 21.2). -/
def cross (σ : Copy P) (tgt : P.O → T) (t : T) : Keys.Sub X :=
  ⨆ (o) (_ : tgt o = t) (o') (_ : tgt o' = t) (_ : o ≠ o') (c) (c'), Bl (σ.out o c 0 ∩ σ.out o' c' 1)

variable [Fintype X] {s : ℕ} {ε : ℝ} (μ : σ.Maps s ε)

namespace Maps
omit [DecidableEq X]

/-- For valid data, the posted tables are blind to their windows. -/
theorem post_mem (o k) {d : P.Data} (hd : P.Valid d) (i) : μ.post o k d i ∈ Bl (σ.win o i) := by
  refine add_mem (μ.pad_mem o k i) ?_
  unfold Copy.datum
  rcases e : σ.src o i with _ | i | j
  exacts [zero_mem _, Bl.mono (hd.1 i) (σ.src_win o _ _ e), Bl.mono (hd.2 j) (σ.src_win o _ _ e)]

/-- The posts of an origin read only the components of that origin. -/
theorem post_congr (o k) {d d' : P.Data} (h₁ : ∀ i, P.orgA i = o → d.1 i = d'.1 i)
    (h₂ : ∀ j, P.orgB j = o → d.2 j = d'.2 j) : μ.post o k d = μ.post o k d' := by
  funext i
  unfold post Copy.datum
  rcases e : σ.src o i with _ | i | j
  exacts [rfl, congrArg _ (h₁ i (σ.src_org o _ _ e)), congrArg _ (h₂ j (σ.src_org o _ _ e))]

/-- For a fixed key, the posts are affine in the data. -/
theorem post_affine (o k) : TableAffine X (μ.post o k) := by
  refine .pi fun i => (TableAffine.const _).add ?_
  unfold Copy.datum
  rcases σ.src o i with _ | i | j
  exacts [.const _, .linear (.proj i ∘ₗ .fst (Table X) (P.A → Table X) (P.B → Table X)),
    .linear (.proj j ∘ₗ .snd (Table X) (P.A → Table X) (P.B → Table X))]

/-- **Lemma 21.3(a).** For any valid data, the posts of an origin look uniform. -/
theorem post_hides (o) {d : P.Data} (hd : P.Valid d) : (law fun k => μ.post o k d) ≈[s, ε] σ.unif o := by
  refine indist_unifIn_add (μ.hides o) fun i => ?_
  obtain ⟨k⟩ := μ.nonempty o
  simpa [post, ← add_assoc, Table.add_self] using add_mem (μ.pad_mem o k i) (μ.post_mem o k hd i)

/-- The components of the merged factors of the group `t`, which are the sums of its new factors. -/
noncomputable def merged (tgt : P.O → T) (k : ∀ o, μ.Key o) (t : T) (c : σ.Comp) (a : Fin 2) : Table X :=
  ∑ o with tgt o = t, μ.out o (k o) c a

/-- The cross terms of the merged product, between new factors of different origins in the group. -/
noncomputable def cross (tgt : P.O → T) (k : ∀ o, μ.Key o) (t : T) : Table X :=
  ∑ o with tgt o = t, ∑ o' with tgt o' = t ∧ o ≠ o', (∑ c, μ.out o (k o) c 0) * ∑ c, μ.out o' (k o') c 1

variable (tgt : P.O → T) {k k' : ∀ o, μ.Key o} {t : T}

/-- The merged factors depend only on the keys of their own group. -/
theorem merged_congr (h : ∀ o, tgt o = t → k o = k' o) : μ.merged tgt k t = μ.merged tgt k' t := by
  funext c a
  exact Finset.sum_congr rfl fun o ho => by rw [h o (Finset.mem_filter.1 ho).2]

/-- A component of a merged factor is blind to any set that lies in its window for every origin of the group. -/
theorem merged_mem {c a} {W : Finset X} (h : ∀ o, tgt o = t → W ⊆ σ.out o c a) : μ.merged tgt k t c a ∈ Bl W := by
  exact sum_mem fun o ho => Bl.mono (μ.out_mem _ _ _ _) (h o (Finset.mem_filter.1 ho).2)

/-- The sum of the new products of a group is the merged product plus the cross terms. -/
theorem sum_out (k : ∀ o, μ.Key o) (t : T) : ∑ o with tgt o = t, (∑ c, μ.out o (k o) c 0) * ∑ c, μ.out o (k o) c 1 =
    (∑ c, μ.merged tgt k t c 0) * (∑ c, μ.merged tgt k t c 1) + μ.cross tgt k t := by
  have split (o) (ho : o ∈ ({o | tgt o = t} : Finset P.O)) (f : P.O → Table X) :
      ∑ o' with tgt o' = t, f o' = f o + ∑ o' with tgt o' = t ∧ o ≠ o', f o' := by
    rw [← Finset.add_sum_erase _ _ ho, ← Finset.filter_ne, Finset.filter_filter]
  simp only [merged, cross]
  rw [Finset.sum_comm (s := Finset.univ), Finset.sum_comm (s := Finset.univ), Finset.sum_mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun o ho => ?_
  rw [split o ho, add_assoc, Table.add_self, add_zero]

/-- **Lemma 21.3(b).** The sum of the old products of a group is the merged product, plus a remainder and multiples of
the aggregates. -/
theorem identity_merged (k : ∀ o, μ.Key o) (t : T) (d : P.Data) (po : σ.Posts)
    (h : ∀ o, tgt o = t → po o = μ.post o (k o) d) :
    ∑ o with tgt o = t, P.left d o * P.right d o =
      (∑ c, μ.merged tgt k t c 0) * (∑ c, μ.merged tgt k t c 1) +
        (μ.cross tgt k t + ∑ o with tgt o = t, μ.rest o (k o) (P.right d o) po) +
        ∑ l, σ.total po l * ∑ o with tgt o = t, μ.cof o (k o) (P.right d o) l := by
  rw [← add_assoc, ← μ.sum_out]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ), ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  simp only [← Finset.mul_sum]
  exact Finset.sum_congr rfl fun o ho => μ.identity o _ d po (congrFun (h o (Finset.mem_filter.1 ho).2))

end Maps

/-- The cross terms of the merged product lie in their space. -/
theorem Maps.cross_mem (tgt : P.O → T) (k : ∀ o, μ.Key o) (t : T) : μ.cross tgt k t ∈ σ.cross tgt t := by
  refine sum_mem fun o ho => sum_mem fun o' ho' => ?_
  obtain ⟨h₁, h₂⟩ := (Finset.mem_filter.1 ho').2
  rw [Finset.sum_mul_sum]
  exact sum_mem fun c _ => sum_mem fun c' _ => (le_iSup₂_of_le o (Finset.mem_filter.1 ho).2 (le_iSup₂_of_le o' h₁
    (le_iSup₂_of_le h₂ c (le_iSup_of_le c' le_rfl))) : _ ≤ σ.cross tgt t)
    (Bl.mul_inter (μ.out_mem _ _ _ _) (μ.out_mem _ _ _ _))

end Copy

omit [DecidableEq X] in
theorem Copy.Holds.mono [Fintype X] {P : Pairs X} {σ : Copy P} {s s' : ℕ} {ε ε' : ℝ} (h : σ.Holds s ε) (hs : s' ≤ s)
    (hε : ε ≤ ε') : σ.Holds s' ε' :=
  h.elim fun μ => ⟨{ μ with hides := fun o => (μ.hides o).mono hs hε }⟩

omit [DecidableEq X] in
theorem Open.Holds.mono [Fintype X] {Cell Name : Type} [Fintype Cell] {ο : Open X Cell Name} {s s' : ℕ} {ε ε' : ℝ}
    (h : ο.Holds s ε) (hs : s' ≤ s) (hε : ε ≤ ε') : ο.Holds s' ε' :=
  h.elim fun ν => ⟨{ ν with hides := fun κ => (ν.hides κ).mono hs hε }⟩

/-- **Definition 21.5,** a family of unknown terms. The coefficient of each is a known table times the value of the box
`cell`, which will be opened at `name`. -/
structure Debts (X Cell Name : Type) : Type 1 where
  /-- `Debt` indexes the unknown terms, and `Be` the components of a known table. -/
  (Debt Be : Type)
  [finDebt : Fintype Debt] [decDebt : DecidableEq Debt] [finBe : Fintype Be]
  cell : Debt → Cell
  name : Debt → Name
  /-- The window of each component of the known table. -/
  win : Debt → Be → Finset X

attribute [instance] Debts.finDebt Debts.decDebt Debts.finBe

namespace Debts
variable {Cell Name : Type} (δ : Debts X Cell Name) (ο : Open X Cell Name)

/-- The coefficients as products, once the boxes are opened. The known table goes into the left factor. -/
@[reducible] def pairs : Pairs X where
  O := δ.Debt
  A := δ.Debt × δ.Be × ο.Comp
  B := δ.Debt × ο.Comp
  orgA := Prod.fst
  orgB := Prod.fst
  α i := δ.win i.1 i.2.1 ∩ ο.pair (δ.cell i.1) (δ.name i.1) i.2.2 0
  β j := ο.pair (δ.cell j.1) (δ.name j.1) j.2 1

/-- The space of the known table of an unknown term. -/
def space (d : δ.Debt) : Keys.Sub X := ⨆ be, Bl (δ.win d be)

variable {ο} [Fintype X] [Fintype Cell] {s s' : ℕ} {ε ε' : ℝ} (ν : ο.Maps s ε)

/-- The components of these products, for the known tables `A` and the keys `k` of the boxes. They are zero at the terms
that are `idle`, so that such a term does not read the key of its box. -/
noncomputable def data (idle : δ.Debt → Prop) (A : δ.Debt → δ.Be → Table X) (k : ∀ κ, ν.Key κ) : (δ.pairs ο).Data :=
  (fun i => if idle i.1 then 0 else A i.1 i.2.1 * ν.pair _ (k (δ.cell i.1)) (δ.name i.1) i.2.2 0,
    fun j => if idle j.1 then 0 else ν.pair _ (k (δ.cell j.1)) (δ.name j.1) j.2 1)

variable {idle : δ.Debt → Prop} {A : δ.Debt → δ.Be → Table X}

/-- If the known tables are blind to their windows, then so are the components of the products. -/
theorem valid_data (hA : ∀ d be, A d be ∈ Bl (δ.win d be)) (k : ∀ κ, ν.Key κ) :
    (δ.pairs ο).Valid (δ.data ν idle A k) := by
  constructor <;> intro i <;> simp only [data] <;> split_ifs
  exacts [zero_mem _, Bl.mul_inter (hA _ _) (ν.pair_mem _ _ _ _ _), zero_mem _, ν.pair_mem _ _ _ _ _]

/-- **Lemma 21.6.** The coefficients of the unknown terms in a group add up to one merged product, plus a remainder and
multiples of the aggregates of the copy and of the opening. -/
theorem identity {σ : Copy (δ.pairs ο)} (μ : σ.Maps s' ε') {T : Type} (tgt : δ.Debt → T) (t : T)
    (hidle : ∀ d, idle d → ∀ be, A d be = 0) (k : ∀ κ, ν.Key κ) (k' : ∀ d, μ.Key d) (po : ο.Posts) (po' : σ.Posts)
    (h : ∀ d, tgt d = t → ¬idle d → po (δ.cell d) = ν.post _ (k (δ.cell d)))
    (h' : ∀ d, tgt d = t → po' d = μ.post d (k' d) (δ.data ν idle A k)) :
    ∑ d with tgt d = t, (∑ be, A d be) * ν.value _ (k (δ.cell d)) =
      (∑ c, μ.merged tgt k' t c 0) * (∑ c, μ.merged tgt k' t c 1) +
        (μ.cross tgt k' t + ∑ d with tgt d = t, (μ.rest d (k' d) ((δ.pairs ο).right (δ.data ν idle A k) d) po' +
          (∑ be, A d be) * ν.rest _ (k (δ.cell d)) (δ.name d) po)) +
        ∑ l, σ.total po' l * (∑ d with tgt d = t, μ.cof d (k' d) ((δ.pairs ο).right (δ.data ν idle A k) d) l) +
        ∑ l, ο.total po l * ∑ d with tgt d = t, (∑ be, A d be) * ν.cof _ (k (δ.cell d)) (δ.name d) l := by
  -- Multiply the identity of the opening by the known table of one term.
  have one (d) (hd : tgt d = t) : (∑ be, A d be) * ν.value _ (k (δ.cell d)) =
      (δ.pairs ο).left (δ.data ν idle A k) d * (δ.pairs ο).right (δ.data ν idle A k) d +
        (∑ be, A d be) * ν.rest _ (k (δ.cell d)) (δ.name d) po +
        ∑ l, ο.total po l * ((∑ be, A d be) * ν.cof _ (k (δ.cell d)) (δ.name d) l) := by
    simp only [Pairs.left, Pairs.right, sum_filter_fst, data]
    by_cases e : idle d
    · simp [e, hidle d e]
    · simp only [e, ite_false, Fintype.sum_prod_type, ← Finset.sum_mul_sum]
      rw [ν.identity _ _ (δ.name d) po (h d hd e), mul_add, mul_add, mul_assoc, Finset.mul_sum _ _ (∑ be, A d be)]
      simp only [mul_left_comm (∑ be, A d be)]
  -- Add up over the group, and merge the copies.
  rw [Finset.sum_congr rfl fun d hd => one d (Finset.mem_filter.1 hd).2]
  simp only [Finset.sum_add_distrib]
  rw [μ.identity_merged tgt k' t _ po' h', Finset.sum_comm (t := Finset.univ)]
  simp only [← Finset.mul_sum]
  abel

end Debts

end Pke.IndependentFactors
