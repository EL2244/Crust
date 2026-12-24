import ThreeXors.Background.Probability.MasksInRankOrder
import ThreeXors.Background.Probability.TriangularHybridForPairs
import ThreeXors.IndependentFactors.QuadraticGenerator.OutputOfReduction

/-! # The view looks uniform

Lemma 21.25 (`indist_view`), by the hybrids of Figure 6. The dependencies seem circular, but the circuit decrypts only
one side of each sharing, and one side reveals nothing.

0. The inactive selection tables hide the new factors of the side that is not selected.
1. So the posts of that side hide its shares, which can be replaced by zero.
2. With one side left, the sharing hides the products at the input wires.
3. The masked tables and the posts of the boxes and unknown terms are replaced in an order given by the gates.
4. The posts of the shares hide what is left of the shares. -/

noncomputable section

set_option synthInstance.maxSize 1024

namespace Pke.IndependentFactors

open Pke.Keys Classical

variable {X : Type} [Fintype X] {s : ℕ} {ε : ℝ}

/-- Independent uniform posts are a uniform element of the post space. -/
theorem Board.unif_eq {I : Type} (b : Board X I) (o : I) : b.unif o = unifOn (b.room o) := unifOn_pi _

namespace Copy.Maps
variable {P : Pairs X} {σ : Copy P} (μ : σ.Maps s ε) {d d' : P.Data}

/-- For fixed valid data, all posts of a copy look jointly uniform (Step 4). -/
theorem posts_hide (hd : P.Valid d) : (law fun (k : ∀ o, μ.Key o) o => μ.post o (k o) d)
    ≈[s, Fintype.card P.O * ε] unifOn (.pi Set.univ σ.room) :=
  indist_unifOn_pi (G := fun o k => μ.post o k d) fun o => σ.unif_eq o ▸ μ.post_hides o hd

/-- The data of a copy can be changed unnoticed at the origins that are not `live`, if the rest `Φ` of the view uses
only the keys of live origins (Step 1). -/
theorem indist_data {β : Type} [Bits β] (hd : P.Valid d) (hd' : P.Valid d') {live : P.O → Prop}
    (h₁ : ∀ i, live (P.orgA i) → d.1 i = d'.1 i) (h₂ : ∀ j, live (P.orgB j) → d.2 j = d'.2 j)
    {Φ : (∀ o, μ.Key o) → σ.Posts → β} (shift : ∀ k, IsShift (Φ k))
    (free : ∀ k k', (∀ o, live o → k o = k' o) → Φ k = Φ k') :
    (law fun k => Φ k fun o => μ.post o (k o) d) ≈[s, 2 * Fintype.card P.O * ε]
      law fun k => Φ k fun o => μ.post o (k o) d' := by
  -- Redraw the keys of the origins that are not live, and fix the others.
  have again (d : P.Data) : (law fun k => Φ k fun o => μ.post o (k o) d) =
      law fun p : (∀ o, μ.Key o) × ∀ o, μ.Key o => Φ p.1 fun o => μ.post o (if ¬live o then p.2 o else p.1 o) d := by
    rw [← law_comp (law_piecewise fun o => ¬live o)]
    exact law_congr fun p => congrFun (free _ _ fun o h => ite_eq_right (not_not.2 h)) _
  rw [again d, again d']
  refine Indist.law_prod fun k => ?_
  -- The posts of a live origin do not change. Those of any other look uniform for both data.
  have each (o) : (law fun c => μ.post o (if ¬live o then c else k o) d) ≈[s, 2 * ε]
      law fun c => μ.post o (if ¬live o then c else k o) d' := by
    have both := two_mul ε ▸ (μ.post_hides o hd).trans (μ.post_hides o hd').symm
    by_cases h : live o
    · exact (Indist.of_eq (law_congr fun c => μ.post_congr o _ (fun i e => h₁ i (e ▸ h)) fun j e => h₂ j (e ▸ h))).mono
        le_rfl both.nonneg
    · simpa only [h, not_false_eq_true, ite_true] using both
  have all := (Indist.pi each).map_shift (shift k)
  rwa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_left_comm, ← mul_assoc] at all

end Copy.Maps

namespace Quad.Print

variable {V Cm Jx : Type} [DecidableEq X] [Fintype V] [Fintype Cm] [Fintype Jx] {T : Setting X V Cm Jx}
  (m : Print T s ε) {κ : Coef X V Cm Jx} {c : V → F2} {val : Wire V Cm Jx → Table X} {out : Item V Cm → Table X}

/-- The rank of the key of a box in Step 3. The items and K_* come first, and then the boxes of the gates, from the last
gate to the first. -/
private noncomputable def cellRank : Cell V Cm Jx → ℕ
  | some (.inr (g, _)) => 2 * (Finset.univ.sup m.rank - m.rank g) + 3
  | _ => 1

/-- The rank of the key of an unknown term in Step 3. The terms on a gate come just before the boxes of that gate, and
the terms on input wires come last. -/
private noncomputable def debtRank (d : Cell V Cm Jx × Wire V Cm Jx) : ℕ :=
  d.2.elim (fun _ => 2 * Finset.univ.sup m.rank + 4) fun g => 2 * (Finset.univ.sup m.rank - m.rank g) + 2

/-- An unknown term that is not idle comes after its box. -/
private theorem cellRank_lt {d} (h : ¬Idle m.rank d) : m.cellRank d.1 < m.debtRank d := by
  obtain ⟨_ | i | ⟨g, a, j⟩, u | g'⟩ := d <;> simp only [cellRank, debtRank, Sum.elim_inl, Sum.elim_inr]
  iterate 5 omega
  have lt : m.rank g' < m.rank g := not_le.1 fun le => h ⟨g, a, j, g', rfl, le⟩
  have : m.rank g ≤ Finset.univ.sup m.rank := Finset.le_sup (Finset.mem_univ g)
  omega

/-- The form of a box depends only on the keys of unknown terms that come before the box. -/
private theorem form_congr (ct) {k k' : ∀ d, m.μ.Key d} (o)
    (h : ∀ d, m.debtRank d < m.cellRank o → k d = k' d) :
    form (m.wireTable k) κ ct o = form (m.wireTable k') κ ct o := by
  obtain _ | i | ⟨g, a, j⟩ := o
  iterate 2 rfl
  refine congrArg (· • κ.1 g a) (congrFun₂ (m.μ.merged_congr _ fun d e => h d ?_) _ _)
  simp only [cellRank, debtRank, (Windows.owedWire_eq_some.1 e).2, Sum.elim_inr, Nat.lt_add_one]

/-- A box and its partners have the same rank. -/
private theorem cellRank_partner (o j) : m.cellRank (Windows.partner o j) = m.cellRank (some o) := by
  obtain ⟨u, a, _⟩ | ⟨g, a, _⟩ := o <;> rfl

/-- Step 3: for fixed ciphertexts, the masked tables and the posts of the boxes and unknown terms look uniform. Each key
hides a table that depends only on keys of smaller rank. -/
private theorem indist_masked (good : T.Good) (runs : Runs T.w.item m.rank κ c val out)
    {ct : Item V Cm → F2 × F2 → Table X} (hct : ∀ i b, ct i b ∈ Bl (T.w.item i)) :
    (law fun k : m.Keys => m.masked val (form (m.wireTable k.2) κ ct) k)
      ≈[s, (Fintype.card (Cell V Cm Jx) + Fintype.card (T.w.debts.pairs T.opening).O) * ε]
      unifOn ((Submodule.pi Set.univ fun o => (Bl (T.w.cell o)).prod (T.opening.room o)).prod
        (.pi Set.univ T.norm.room)) := by
  refine indist_unifOn_triangular_pair (J := (T.w.debts.pairs T.opening).O) m.cellRank m.debtRank
    (f := fun k o a => (m.ν.value o a + Form.eval val (form (m.wireTable k.2) κ ct o), m.ν.post o a))
    (g := fun k d a => m.μ.post d a (m.debtData (form (m.wireTable k.2) κ ct) k.1)) (fun k o => ?_) (fun k d => ?_)
    (fun o k k' _ h => ?_) fun d k k' h h' => ?_
  -- The value of a box masks the value of its form.
  · have shifted := (m.ν.hides o).map_shift (f := (· + (Form.eval val (form (m.wireTable k.2) κ ct o), 0)))
      (by fun_prop)
    rw [good.cell, Board.unif_eq, ← unifOn_prod,
      unifOn_map_add (Submodule.mem_prod.2 ⟨runs.eval_form_mem (m.wireTable_mem good _) hct o, zero_mem _⟩)] at shifted
    simpa only [law_map, Prod.mk_add_mk, add_zero] using shifted
  -- The posts of an unknown term hide its product.
  · exact T.norm.unif_eq d ▸ m.μ.post_hides d
      (T.w.debts.valid_data m.ν (runs.known_mem (m.wireTable_mem good _) hct _ _) _)
  -- The form of a box depends only on earlier keys.
  · rw [m.form_congr ct o h]
  -- So does the product of an unknown term, which uses the key of its box and the forms of the partners.
  · have same (live : ¬Idle m.rank d) : k.1 d.1 = k'.1 d.1 ∧ known m.v₀ m.j₀ (form (m.wireTable k.2) κ ct) d =
        known m.v₀ m.j₀ (form (m.wireTable k'.2) κ ct) d := by
      refine ⟨h _ (m.cellRank_lt live), funext fun j => ?_⟩
      obtain ⟨_ | o, x⟩ := d
      · rfl
      · exact congrFun (m.form_congr ct _ fun d' lt =>
          h' d' ((lt.trans_eq (m.cellRank_partner o j)).trans (m.cellRank_lt live))) _
    refine funext fun a => m.μ.post_congr d a ?_ ?_ <;> rintro i rfl <;>
      refine if_ctx_congr .rfl (fun _ => rfl) fun live => ?_
    · exact congrArg₂ (fun f a => f i.2.1 * m.ν.pair _ a _ i.2.2 0) (same live).2 (same live).1
    · exact congrArg (m.ν.pair _ · _ i.2 1) (same live).1

/-- For fixed keys the posts are a 1-local function of the shares. -/
private theorem isShift_sidePosts (k) : IsShift (m.sidePosts k) := by
  refine .pi fun o => .pi fun i => .const_add _ ?_
  unfold Copy.datum
  obtain _ | x | x := T.copy.src o i <;> dsimp only [Option.elim, Sum.elim_inl, Sum.elim_inr] <;> fun_prop

/-- Steps 1 to 4: the view looks uniform if the ciphertexts `ct` depend only on the keys of one side `γ` at each input
wire. -/
private theorem indist_view_of_live (good : T.Good) (runs : Runs T.w.item m.rank κ c val out) (γ : V × V → F2)
    {ct : (∀ o, m.χ.Key o) → Item V Cm → F2 × F2 → Table X} (hct : ∀ k i b, ct k i b ∈ Bl (T.w.item i))
    (free : ∀ k k', (∀ o, T.share.side o = γ (T.share.org o) → k o = k' o) → ct k = ct k') :
    (law fun q : m.Coins => ((m.σ.pub q.1.1 (m.inputData q.2.2), m.sidePosts q.1.2 (m.prods q)),
      m.masked val (form (m.wireTable q.2.2) κ (ct q.1.2)) q.2)) ≈[s, (3 * Fintype.card T.share.J + 1 +
        Fintype.card (Cell V Cm Jx) + Fintype.card (Cell V Cm Jx × Wire V Cm Jx)) * ε] unifOn T.views := by
  obtain ⟨Ξ, _, _, U, mem, hides⟩ := m.σ.hides γ
  have valid {U : T.share.J → Fin 2 → Table X} (h : ∀ j a, U j a ∈ Bl (T.share.win j a)) :
      T.share.sides.Valid (fun j => U j 0, fun j => U j 1) := ⟨(h · 0), (h · 1)⟩
  have live_mem {U : T.share.J → Fin 2 → Table X} (h : ∀ j a, U j a ∈ Bl (T.share.win j a)) (j a) :
      T.share.live γ U j a ∈ Bl (T.share.win j a) := by
    unfold Share.live
    split_ifs
    exacts [h j a, zero_mem _]
  let rest (k : ∀ o, m.χ.Key o) (k' : m.Keys) := m.masked val (form (m.wireTable k'.2) κ (ct k)) k'
  -- Step 1: replace the shares of the sides that are not selected by zero.
  have dropped : (law fun q : m.Coins =>
        ((m.σ.pub q.1.1 (m.inputData q.2.2), m.sidePosts q.1.2 (m.prods q)), rest q.1.2 q.2))
      ≈[s, 2 * Fintype.card T.share.J * ε] law fun q : m.Coins =>
        ((m.σ.pub q.1.1 (m.inputData q.2.2), m.sidePosts q.1.2 (T.share.live γ (m.prods q))), rest q.1.2 q.2) :=
    Indist.law_prod' fun k' => Indist.law_prod fun ω => by
      have mem := m.σ.prod_mem ω _ (m.valid_inputData good k'.2)
      exact m.χ.indist_data (valid mem) (valid (live_mem mem)) (live := fun o => T.share.side o = γ (T.share.org o))
        (fun j h => congrFun (ite_eq_left h).symm 0) (fun j h => congrFun (ite_eq_left h).symm 1)
        (Φ := fun k po => ((m.σ.pub ω (m.inputData k'.2), po), rest k k')) (by fun_prop)
        fun k₁ k₂ h => by simp only [rest, free k₁ k₂ h]
  -- Step 2: replace the real view of the sharing by its ideal view, which does not depend on the data.
  have shared : (law fun q : m.Coins =>
        ((m.σ.pub q.1.1 (m.inputData q.2.2), m.sidePosts q.1.2 (T.share.live γ (m.prods q))), rest q.1.2 q.2))
      ≈[s, ε] law fun q : (((∀ l, T.share.space l) × Ξ) × ∀ o, m.χ.Key o) × m.Keys =>
        ((fun l => (q.1.1.1 l : Table X), m.sidePosts q.1.2 (T.share.live γ (U q.1.1.2))), rest q.1.2 q.2) :=
    Indist.law_prod' fun k' => Indist.law_prod' fun k =>
      (hides _ (m.valid_inputData good k'.2)).map_shift (f := fun y => ((y.1, m.sidePosts k y.2), rest k k'))
        (.prodMk (.prodMk IsShift.id.fst ((m.isShift_sidePosts k).comp IsShift.id.snd)) (.const _))
  -- Steps 3 and 4.
  have ideal := indist_unifOn_prod (indist_unifOn_prod
      (.of_eq ((law_fst (Ξ := Ξ) _).trans (unifOn_pi T.share.space)))
      fun p => m.χ.posts_hide (valid (live_mem (mem p.2)))) fun p => m.indist_masked good runs (hct p.2)
  rw [show Fintype.card T.share.sides.O = Fintype.card T.share.J from rfl,
    show Fintype.card (T.w.debts.pairs T.opening).O = Fintype.card (Cell V Cm Jx × Wire V Cm Jx) from rfl] at ideal
  exact ((dropped.trans shared).trans ideal).mono le_rfl (le_of_eq (by ring))

/-- **Lemma 21.25.** If the inactive selection tables are uniform, then the view looks uniform. These tables make the
inactive ciphertexts uniform, so only the selected sides are left. -/
theorem indist_view (good : T.Good) (runs : Runs T.w.item m.rank κ c val out) :
    (law fun p : m.Coins × (∀ i, F2 × F2 → Bl (T.w.item i)) =>
      m.view val p.1 (κ, plantPair (·.1) c out fun i b => p.2 i b)) ≈[s, (3 * Fintype.card T.share.J + 1 +
        Fintype.card (Cell V Cm Jx) + Fintype.card (Cell V Cm Jx × Wire V Cm Jx)) * ε] unifOn T.views := by
  -- Step 0: the inactive selection tables absorb what they encrypt. Fix the inactive ciphertexts.
  let shift (q : m.Coins) (i) (b : F2 × F2) : Bl (T.w.item i) := ⟨_, m.itemTable_mem good q.1.2 i (b.1 * b.2)⟩
  rw [← law_comp_snd fun q => law_add_left (shift q), law_prod',
    ← Law.bind_const (unif (∀ i, F2 × F2 → Bl (T.w.item i))) (unifOn _)]
  refine Indist.bind _ fun idle => ?_
  let ct (k : ∀ o, m.χ.Key o) :=
    plantPair (·.1) c (fun i => m.itemTable k i (c i.1.1 * c i.1.2) + out i) fun i b => (idle i b : Table X)
  have forms (q : m.Coins) :
      m.forms q (κ, plantPair (·.1) c out fun i b => (shift q + idle) i b) = form (m.wireTable q.2.2) κ (ct q.1.2) := by
    refine congrArg _ (funext₂ fun i b => ?_)
    simp only [ct, plantPair]
    split_ifs with h
    exacts [by rw [h], add_add_cancel_left _ _]
  simp only [view, forms]
  -- The active ciphertexts depend only on the keys of the selected sides.
  refine m.indist_view_of_live good runs (fun u => c u.1 * c u.2) (fun k i b => ?_) fun k k' h => ?_
  · simp only [ct, plantPair]
    split_ifs
    exacts [add_mem (m.itemTable_mem good _ _ _) (runs.out_mem i), (idle i b).2]
  · refine congrArg (plantPair _ c · _) (funext fun i => congrArg (· + out i) ?_)
    refine congrFun₂ (m.χ.merged_congr _ fun o e => h o ?_) _ _
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    rw [e₁, e₂]

end Quad.Print

end Pke.IndependentFactors
