import ThreeXors.IndependentFactors.CopyAndOpen.ComposingCopies
import ThreeXors.IndependentFactors.CopyAndOpen.OpeningGivenTables
import ThreeXors.ThinTables.Windows.NamesOfFixedLength

/-! # Openings from pads

Lemma 21.13. A pseudorandom table that is a single product up to a remainder (`Factored`) can be opened at every bit
string, by copying the product along the path to that string (`Copy.Holds.rename`). A pad is such a table, so pads
realize the opening along strings (`Renaming.holds`). -/

noncomputable section

namespace Pke.IndependentFactors

open Pke.Keys Classical

variable {X Cell Name Comp : Type} [Fintype X] [Fintype Comp] {m s : ℕ} {ε δ : ℝ}

/-- A table opened at one cut. It looks like a uniform table blind to `D`, and it is a single product with the windows
`w`, up to a remainder in the space `free`. -/
structure Factored (D : Finset X) (w : Comp → Fin 2 → Finset X) (free : Keys.Sub X) (s : ℕ) (ε : ℝ) : Type 1 where
  Key : Type
  [finite : Finite Key] [nonempty : Nonempty Key]
  /-- The components of the two factors. -/
  pair : Key → Comp → Fin 2 → Table X
  (value rest : Key → Table X)
  value_mem : ∀ k, value k ∈ Bl D
  pair_mem : ∀ k c a, pair k c a ∈ Bl (w c a)
  rest_mem : ∀ k, rest k ∈ free
  identity : ∀ k, value k = (∑ c, pair k c 0) * (∑ c, pair k c 1) + rest k
  hides : law value ≈[s, ε] unifOn (Bl D)

attribute [instance] Factored.finite Factored.nonempty

/-- The edges on the path from the empty string to `x`. -/
noncomputable def line (m : ℕ) (x : List Bool) : Finset (Step m) := {st | st.child.1 <:+ x}

theorem line_nil : line m [] = ∅ := by simp [line, Step.child]

/-- One more bit adds one edge to the path. -/
theorem sum_line_cons {M : Type} [AddCommMonoid M] (f : Step m → M) (b : Bool) (x : List Bool) (h : x.length < m) :
    ∑ st ∈ line m (b :: x), f st = f (⟨x, h⟩, b) + ∑ st ∈ line m x, f st := by
  rw [← Finset.sum_insert (s := line m x) fun e => by simpa [Step.child] using (Finset.mem_filter.1 e).2.length_le]
  refine Finset.sum_congr (Finset.ext fun ⟨⟨y, _⟩, c⟩ => ?_) fun _ _ => rfl
  rw [Finset.mem_insert, line, line, Finset.mem_filter_univ, Finset.mem_filter_univ]
  simp [Step.child, List.suffix_cons_iff, and_comm]

variable [DecidableEq X] [Fintype Cell] [DecidableEq Cell] {w : Cell → Word m → Comp → Fin 2 → Finset X}
  {σ : Copy (rounds w)}

/-- The factors of a box at a string. At the empty string they are the given factors `r`, and elsewhere they are the new
factors of the copy along the last edge. -/
def Copy.Maps.chain (μ : σ.Maps s ε) (e : Comp ≃ σ.Comp) (κ : Cell) (r : Comp → Fin 2 → Table X)
    (k : ∀ st : Step m, μ.Key (κ, st)) : Word m → Comp → Fin 2 → Table X
  | ⟨[], _⟩ => r
  | ⟨b :: x, h⟩ => fun c => μ.out (κ, ⟨x, h⟩, b) (k (⟨x, h⟩, b)) (e c)

omit [DecidableEq X] in
/-- Copying along the tree opens any tables that are single products up to a remainder. The identities of the copies add
up along a path. The posts of an edge read only its own key and that of the edge before it, so they look jointly uniform
by triangular replacement. -/
theorem Copy.Holds.rename_over (h : σ.Holds s ε) (e : Comp ≃ σ.Comp)
    (hw : ∀ κ (st : Step m) c a, w κ st.child c a ⊆ σ.out (κ, st) (e c) a) (D : Cell → Finset X)
    {free : Cell → Keys.Sub X} (nm : Name → Word m) {B : Cell → Type} {value rest : ∀ κ, B κ → Table X}
    {v : ∀ κ, B κ → Comp → Fin 2 → Table X} (hv : ∀ κ b c a, v κ b c a ∈ Bl (w κ ⟨[], m.zero_le⟩ c a))
    (hrest : ∀ κ b, rest κ b ∈ free κ) (eq : ∀ κ b, value κ b = (∑ c, v κ b c 0) * (∑ c, v κ b c 1) + rest κ b) :
    Nonempty ((σ.rename D free nm).Over value s (Fintype.card (Step m) * ε)) := by
  obtain ⟨μ⟩ := h
  -- A box has a key for each edge. The keys determine its factors at every string, and these have their windows.
  let Key (κ) := ∀ st : Step m, μ.Key (κ, st)
  let pair (κ) (b : B κ) (k : Key κ) := μ.chain e κ (v κ b) k
  have pair_mem (κ b k) : ∀ x c a, pair κ b k x c a ∈ Bl (w κ x c a)
    | ⟨[], _⟩, c, a => hv κ b c a
    | ⟨β :: x, h⟩, c, a => Bl.mono (μ.out_mem _ _ _ a) (hw κ (⟨x, h⟩, β) c a)
  -- The data for the copy along an edge are the factors at its start.
  let data (κ b) (k : Key κ) : (rounds w).Data := Pairs.dataOn _ (·.1 = κ) fun o => pair κ b k o.2.parent
  have valid (κ b k) : (rounds w).Valid (data κ b k) := Pairs.valid_dataOn (by rintro o rfl; exact pair_mem _ _ _ _)
  let right (κ b) (k : Key κ) (st : Step m) := ∑ c, pair κ b k st.parent c 1
  have right_mem (κ b k st) : right κ b k st ∈ (rounds w).rightSpace (κ, st) :=
    Pairs.sum_mem_rightSpace fun c => pair_mem κ b k _ c 1
  -- A posting of the opening is a posting of the copy.
  let flat (po : (σ.rename D free nm).Posts) : σ.Posts := fun o i => po o.1 ⟨o.2, i⟩
  have hflat : TableAffine X flat :=
    ⟨.pi fun o => .pi fun i => .proj (Sigma.mk o.2 i) ∘ₗ .proj o.1, fun _ => (add_zero _).symm⟩
  -- The remainders and cofactors at a string are summed along the path to it.
  refine ⟨{
    Key := Key
    post κ b k i := μ.post (κ, i.1) (k i.1) (data κ b k) i.2
    pair κ b k x := pair κ b k (nm x)
    rest κ b k x po := rest κ b + ∑ st ∈ line m (nm x), μ.rest (κ, st) (k st) (right κ b k st) (flat po)
    cof κ b k x l := ∑ st ∈ line m (nm x), μ.cof (κ, st) (k st) (right κ b k st) l
    post_mem κ b k i := μ.post_mem _ _ (valid κ b k) _
    pair_mem κ b k x := pair_mem κ b k _
    rest_mem κ b k x po hpo := Submodule.add_mem_sup (hrest κ b) (sum_mem fun st _ =>
      Submodule.mem_iSup_of_mem st (μ.rest_mem _ _ _ (right_mem κ b k st) _ fun o i => hpo o.1 ⟨o.2, i⟩))
    cof_mem κ b k x l := sum_mem fun st _ => Submodule.mem_iSup_of_mem st (μ.cof_mem _ _ _ (right_mem κ b k st) l)
    rest_posts κ b k x := (TableAffine.const _).add (.sum _ fun st _ => (μ.rest_posts ..).comp hflat)
    identity κ b k x po h := ?_
    hides κ b := ?_ }⟩
  · have total (l) : (σ.rename D free nm).total po l = σ.total (flat po) l := by
      refine .trans (Finset.sum_congr rfl fun κ _ => ?_) (Fintype.sum_prod_type _).symm
      simp only [Finset.sum_filter]
      exact Fintype.sum_sigma _
    -- The identity holds at every string: each new bit adds the identity of one copy.
    have along (x : List Bool) (hx : x.length ≤ m) : value κ b =
        (∑ c, pair κ b k ⟨x, hx⟩ c 0) * (∑ c, pair κ b k ⟨x, hx⟩ c 1) + (rest κ b +
          ∑ st ∈ line m x, μ.rest (κ, st) (k st) (right κ b k st) (flat po)) +
          ∑ l, σ.total (flat po) l * ∑ st ∈ line m x, μ.cof (κ, st) (k st) (right κ b k st) l := by
      induction x with
      | nil => simpa [line_nil, pair, Copy.Maps.chain] using eq κ b
      | cons β x ih =>
        have step := μ.identity (κ, ⟨x, hx⟩, β) (k _) (data κ b k) (flat po) fun i => congrFun h ⟨_, i⟩
        rw [show (rounds w).left (data κ b k) (κ, ⟨x, hx⟩, β) = _ from Pairs.left_dataOn rfl,
          show (rounds w).right (data κ b k) (κ, ⟨x, hx⟩, β) = right κ b k (⟨x, hx⟩, β) from Pairs.right_dataOn rfl,
          ← e.sum_comp, ← e.sum_comp] at step
        simp only [sum_line_cons _ β x hx, mul_add, Finset.sum_add_distrib]
        rw [ih (Nat.le_of_lt hx), show (∑ c, pair κ b k ⟨x, _⟩ c 0) * (∑ c, pair κ b k ⟨x, _⟩ c 1) = _ from step]
        simp only [pair, Copy.Maps.chain]
        abel
    simp only [total]
    exact along (nm x).1 (nm x).2
  -- Apart from their own key, the posts of an edge depend only on keys of shorter strings.
  · have congr (st : Step m) (k k' : Key κ) (h : ∀ st' : Step m, st'.1.1.length < st.1.1.length → k st' = k' st') (c) :
        μ.post (κ, st) c (data κ b k) = μ.post (κ, st) c (data κ b k') := by
      have : pair κ b k st.parent = pair κ b k' st.parent := by
        obtain ⟨⟨_ | ⟨β, x⟩, hx⟩, _⟩ := st
        · rfl
        · simp only [pair, Copy.Maps.chain, Step.parent]
          rw [h _ x.length.lt_succ_self]
      refine μ.post_congr _ _ ?_ ?_ <;> rintro ⟨_, i⟩ ⟨⟩ <;> simp only [data, Pairs.dataOn, this]
    -- So triangular replacement applies, with the length of the string as the rank.
    exact indist_unifIn_triangular (V := fun i : Σ st : Step m, σ.Post (κ, st) => Bl (σ.win (κ, i.1) i.2))
      (fun st : Step m => st.1.1.length) (f := fun k st => μ.post (κ, st) (k st) (data κ b k))
      (fun st k k' e h => by rw [e, congr st k k' h]) fun st k => by
        simp only [Function.update_self, congr st (Function.update k st _) k fun st' h =>
          Function.update_of_ne (by rintro rfl; exact h.false) ..]
        exact μ.post_hides (κ, st) (valid κ b k)

omit [DecidableEq X] in
/-- A table opened at one cut, together with a copy along every edge, gives an opening at all strings. -/
theorem Copy.Holds.rename (h : σ.Holds s ε) (e : Comp ≃ σ.Comp)
    (hw : ∀ κ (st : Step m) c a, w κ st.child c a ⊆ σ.out (κ, st) (e c) a) {D : Cell → Finset X}
    {free : Cell → Keys.Sub X} (root : ∀ κ, Factored (D κ) (w κ ⟨[], m.zero_le⟩) (free κ) s δ) (nm : Name → Word m) :
    (σ.rename D free nm).Holds s (δ + Fintype.card (Step m) * ε) :=
  (h.rename_over e hw D nm (fun κ => (root κ).pair_mem) (fun κ => (root κ).rest_mem)
    fun κ => (root κ).identity).elim fun ν => ν.holds (fun κ => (root κ).value_mem) fun κ => (root κ).hides

/-- A crude bound on the number of edges of the tree. -/
theorem card_step_le (m : ℕ) : Fintype.card (Step m) ≤ 3 ^ m := by
  have child : Function.Injective (Step.child (m := m)) := fun _ _ e =>
    Prod.ext (Subtype.ext (List.cons.inj (congrArg Subtype.val e)).2) (List.cons.inj (congrArg Subtype.val e)).1
  simpa using Fintype.card_le_of_injective _ ((Naming.entries Bool m).injective.comp child)

namespace Renaming
variable {T : PadTree X} {Kd Ta Nm : Type} (ρ : Renaming T Cell m Kd Ta Nm)

omit [Fintype Cell] [DecidableEq Cell] in
/-- By Lemma 21.7, a single pad is a product with the windows of the empty string, up to a remainder. -/
theorem nonempty_factored {idx size : ℕ} (pad : T.Holds idx size s ε) (κ : Cell) :
    Nonempty (Factored (ρ.D κ) (ρ.win κ ⟨[], m.zero_le⟩) (ρ.root κ).free s ε) := by
  obtain ⟨u⟩ := (ρ.root κ).nonempty_maps pad (N := 1) (Fintype.card_unit_le le_rfl)
  -- The components are indexed by pairs of nodes, and a single pad needs only the diagonal.
  refine ⟨{
    Key := u.Key
    pair k c := if c.1 = c.2 then ![u.p k c.1, u.q k c.1] else 0
    value k := u.z k ()
    rest := u.free
    value_mem k := u.z_mem k ()
    pair_mem k := fun (y, y') a => ?_
    rest_mem := u.free_mem
    identity k := ?_
    hides := ?_ }⟩
  -- The pad is cut along the primary set T¹ and a part of E₁, and T⁰ is disjoint from both.
  · dsimp only
    split_ifs with e
    · subst e
      fin_cases a
      · refine Bl.mono (u.p_mem k y) (Finset.union_subset_union_right (Finset.subset_sdiff.2
          ⟨Finset.inter_subset_left.trans Finset.inter_subset_left, Disjoint.mono_left Finset.inter_subset_right ?_⟩))
        exact Finset.disjoint_union_right.2
          ⟨((ρ.code false).disjoint_plus_minus _).symm, (ρ.code false).disjoint_minus_E ..⟩
      · exact Bl.mono (u.q_mem k y)
          (Finset.union_subset_union_right (Finset.inter_subset_inter_right Finset.inter_subset_left))
    · exact zero_mem _
  -- The identity and the pseudorandomness are those of Lemma 21.7.
  · simpa [Fintype.sum_prod_type, ite_apply, add_comm] using u.sum_z k
  · have := u.hides.map_proj (IsProj.apply ())
    simp only [law_map, Nat.cast_one, one_mul] at this
    exact (this.trans (.of_eq (law_comp (law_apply (K := fun _ : Unit => Bl (ρ.D κ)) ()) Subtype.val))).mono le_rfl
      (add_zero ε).le

variable [Fintype Kd]

/-- A form of **Lemma 21.13.** Pads realize the opening along strings. A box uses one pad for its value and one for each
of its posts. -/
theorem holds {idx size : ℕ} (pad : T.Holds idx size s ε) (nm : Name → Word m) :
    (ρ.opening nm).Holds s (ε + 3 ^ m * (2 * Fintype.card (T.Node × T.Node) * ε)) := by
  -- Open one pad at the empty string, and copy along every edge (Lemma 21.10).
  have root (κ) := (ρ.nonempty_factored pad κ).some
  have copy := ρ.plan.holds pad (fun o => card_fiber_fst o) fun o => card_fiber_fst o
  refine (copy.rename (.refl _) (fun _ _ => pairWin_mono subset_rfl (Target.side_subset_marked _ _ _)) root nm).mono
    le_rfl ?_
  -- It remains to count the edges. Any pad shows that `ε` is not negative.
  obtain ⟨u⟩ := pad.single (fun _ : Unit => ∅) fun _ _ => ∅
  have := (u.hides ()).nonneg
  gcongr
  exact_mod_cast card_step_le m

omit [Fintype X] in
/-- A box owns at most one post for each edge and each component of the two factors. -/
theorem card_post_le (nm : Name → Word m) (κ : Cell) :
    Fintype.card ((ρ.opening nm).Post κ) ≤ 3 ^ m * (2 * Fintype.card (T.Node × T.Node)) := by
  rw [Fintype.card_sigma]
  refine (Finset.sum_le_card_nsmul _ _ _ fun st _ => ?_).trans (Nat.mul_le_mul_right _ (card_step_le m))
  rw [Fintype.card_sum, two_mul]
  exact Nat.add_le_add (card_fiber_fst _) (card_fiber_fst _)

end Renaming

end Pke.IndependentFactors
