import ThreeXors.IndependentFactors.Shifts.SharingPolynomials.IdentityOfOneStep

/-! # Rows with larger masks

The step "replacing the visible rows" in the proof of Proposition 23.31. Once the submasks are ideal, the masks of a row
are uniform in larger spaces than its scheme asks for. Such rows look uniform in correspondingly larger spaces
(`Rows.Keyed.Hides.wide`). So the rows of either scheme look uniform, even given the key of the other
(`Twin.Hide.rows_first`, `Twin.Hide.rows_second`). -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 512

namespace Pke.IndependentFactors

open Pke.Keys

variable {X Name Col Mask : Type} [Fintype X] [DecidableEq X] [Fintype Name] [Fintype Col] [Fintype Mask]
  {T : PadTree X} {s : ℕ} {ε : ℝ}

omit [DecidableEq X] in
/-- For a family of independent uniform tables, each sum is uniform in the sum of the spaces of its summands. -/
theorem law_add_sum_sup {I : Type} [Finite I] (U : I → Keys.Sub X) (V : I → Mask → Keys.Sub X) :
    (law fun (q : (∀ i, U i) × ∀ i m, V i m) i => (q.1 i : Table X) + ∑ m, (q.2 i m : Table X)) =
      law fun (t : ∀ i, (U i ⊔ ⨆ m, V i m : Keys.Sub X)) i => (t i : Table X) := by
  refine .trans (law_eq_unifOn (AddMonoidHom.mk'
    (fun (q : (∀ i, U i) × ∀ i m, V i m) i => (q.1 i : Table X) + ∑ m, (q.2 i m : Table X)) fun _ _ =>
      funext fun i => (congrArg₂ (· + ·) rfl Finset.sum_add_distrib).trans (add_add_add_comm ..))
    fun y => ⟨fun hy => ?_, ?_⟩) (unifOn_pi fun i => U i ⊔ ⨆ m, V i m).symm
  · have split (i) : ∃ (u : U i) (v : ∀ m, V i m), (u : Table X) + ∑ m, (v m : Table X) = y i := by
      obtain ⟨u, hu, v, hv, e⟩ := Submodule.mem_sup.1 (hy i trivial)
      obtain ⟨w, rfl⟩ := (Submodule.mem_iSup_finset_iff_exists_sum (s := Finset.univ) (V i) v).1 (by simpa using hv)
      exact ⟨⟨u, hu⟩, w, e⟩
    choose u v e using split
    exact ⟨(u, v), funext e⟩
  · rintro ⟨q, rfl⟩ i -
    exact Submodule.add_mem_sup (q.1 i).2 (sum_mem fun m _ => Submodule.mem_iSup_of_mem m (q.2 i m).2)

/-- Adding coins that are never read leaves a distribution unchanged. -/
theorem law_idle {Ω Ξ α : Type} (Ω' : Type) [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω'] [Finite Ξ] [Nonempty Ξ]
    (Y : Ω × Ξ → α) : law Y = law fun q : (Ω × Ω') × Ξ => Y (q.1.1, q.2) :=
  ((law_right_comm _).trans (law_fst Y)).symm

/-- If the masks are uniform in larger spaces `V`, then the rows look uniform in the sums of their own spaces with
these. The proof draws each mask as a mask of the scheme plus an independent table. -/
theorem Rows.Keyed.Hides.wide {G : Rows X Name Col Mask} {S : Col → T.Node → Finset X} {f : G.Keyed T S} {I : Type}
    [Fintype I] {E : I → Finset X} {R : I → Name ⊕ Col → Finset X} (h : f.Hides E R s ε) {V : I → Mask → Keys.Sub X}
    (hV : ∀ i m, Bl (G.mask m ∪ E i) ≤ V i m) :
    (law fun (p : (f.K × ∀ w l, Bl (G.common (.inr w) ∪ T.leaf l)) × (∀ i m, V i m) × ∀ i y, Bl (R i y)) i =>
      ∑ m, (p.2.1 i m : Table X) + ∑ y, (p.2.2 i y : Table X) * f.common p.1.1 (fun w l => (p.1.2 w l : Table X)) y)
      ≈[s, ε] law fun (t : ∀ i, (Bl (E i) ⊔ ⨆ m, V i m : Keys.Sub X)) i => (t i : Table X) := by
  -- a uniform mask in `V` is a uniform mask of the scheme plus an independent uniform member of `V`
  let inc (μ : ∀ i m, Bl (G.mask m ∪ E i)) : ∀ i m, V i m := fun i m => ⟨μ i m, hV i m (μ i m).2⟩
  let e : (((f.K × ∀ w l, Bl (G.common (.inr w) ∪ T.leaf l)) × (∀ i m, Bl (G.mask m ∪ E i)) × ∀ i y, Bl (R i y)) ×
      ∀ i m, V i m) ≃ ((f.K × ∀ w l, Bl (G.common (.inr w) ∪ T.leaf l)) × (∀ i m, V i m) × ∀ i y, Bl (R i y)) ×
        ∀ i m, Bl (G.mask m ∪ E i) :=
    { toFun p := ((p.1.1, inc p.1.2.1 + p.2, p.1.2.2), p.1.2.1)
      invFun q := ((q.1.1, q.2, q.1.2.2), -inc q.2 + q.1.2.1)
      left_inv p := Prod.ext rfl (neg_add_cancel_left ..)
      right_inv q := Prod.ext (Prod.ext rfl (Prod.ext (add_neg_cancel_left ..) rfl)) rfl }
  rw [← law_comp (law_fst_of_bijective e.bijective), ← law_add_sum_sup]
  -- fix the latter, which then only shifts the rows
  refine Indist.law_prod' fun v => ?_
  have main := h.map_shift (f := fun t i => t i + ∑ m, (v i m : Table X)) (by fun_prop)
  simp only [law_map] at main
  refine ((Indist.of_eq (law_congr fun p => funext fun i => ?_)).trans main).mono le_rfl (zero_add ε).le
  exact (congrArg (· + _) Finset.sum_add_distrib).trans (add_right_comm ..)

namespace Twin
variable {a : Twin T Name Col Mask} {Cl : Type} (κ : DrawRole → Cl)

/-- The rows of each of the two schemes look uniform, with uniform masks. The row ∗ is among those of the first. -/
structure Hide (f : a.Keyed) (s : ℕ) (ε : ℝ) : Prop where
  first : (f true).Hides (fun i : Option (Name ⊕ Col) => a.rowWin (i.map (false, ·)))
    (fun i y => (a.own κ).win (.inl (i, y))) s ε
  second : (f false).Hides (a.G true).own (fun y z => (a.own κ).win (.inl (some z, y))) s ε

/-- Lemma 20.16 for both schemes of a step. -/
theorem Good.keyed (good : a.Good) {idx idx' size : ℕ} {η : ℝ} (rows : ∀ e, (a.G e).Holds idx s η)
    (few : Fintype.card Name + Fintype.card Col + 1 ≤ 2 ^ idx) (pad : T.Holds idx' size s ε) :
    ∃ f : a.Keyed, Hide κ f s (η + Fintype.card Col * ε) := by
  obtain ⟨f, hf⟩ := (rows true).keyed pad (a.S true) (I := Option (Name ⊕ Col)) (by simpa using few)
    (E := fun i => a.rowWin (i.map (false, ·))) (fun | none => good.base_left | some z => good.base_own true z)
    (fun | none => good.left_common | some z => good.own_common true z) fun _ _ => rfl
  obtain ⟨f', hf'⟩ := (rows false).keyed pad (a.S false) (I := Name ⊕ Col) (by simpa using Nat.le_of_succ_le few)
    (good.base_own false) (good.own_common false) (R := fun y z => (a.own κ).win (.inl (some z, y)))
    fun _ _ => Finset.union_comm _ _
  exact ⟨fun | true => f | false => f', hf, hf'⟩

variable (a) in
/-- The space in which a row looks uniform, when its masks are uniform in the spaces `V`. -/
abbrev rowSpace (V : DrawChild Name Col Mask → Keys.Sub X) (r : Option (Bool × (Name ⊕ Col))) : Keys.Sub X :=
  Bl (a.rowWin r) ⊔ ⨆ m, V (r, m)

/-- The randomness of a step with ideal submasks: the keys of the two schemes, the values of the new symbols, and masks
in the spaces `V`. -/
abbrev Coins (f : a.Keyed) (V : DrawChild Name Col Mask → Keys.Sub X) : Type :=
  ((∀ e, (f e).K) × ∀ o, Bl ((a.own κ).win o)) × ∀ c, V c

/-- Splits the randomness into the seed of the rows of the scheme + (on the right) and the rest. -/
def coinsFirst (f : a.Keyed) (V : DrawChild Name Col Mask → Keys.Sub X) :
    ((f false).K × (∀ w l, Bl ((a.own κ).win (.inr (false, w, l)))) × ∀ y m, V (some (true, y), m)) ×
      ((f true).K × ∀ w l, Bl ((a.own κ).win (.inr (true, w, l)))) ×
        (∀ (i : Option (Name ⊕ Col)) m, V (i.map (false, ·), m)) × (∀ i y, Bl ((a.own κ).win (.inl (i, y)))) ≃
      Coins κ f V :=
    { toFun p := ((fun | true => p.2.1.1 | false => p.1.1,
        fun | .inl (i, y) => p.2.2.2 i y | .inr (true, w, l) => p.2.1.2 w l | .inr (false, w, l) => p.1.2.1 w l),
        fun | (none, m) => p.2.2.1 none m | (some (false, z), m) => p.2.2.1 (some z) m
            | (some (true, y), m) => p.1.2.2 y m)
      invFun ω := ((ω.1.1 false, fun w l => ω.1.2 (.inr (false, w, l)), fun y m => ω.2 (some (true, y), m)),
        (ω.1.1 true, fun w l => ω.1.2 (.inr (true, w, l))), fun i m => ω.2 (i.map (false, ·), m),
        fun i y => ω.1.2 (.inl (i, y)))
      left_inv p := Prod.ext rfl (Prod.ext rfl (Prod.ext (funext fun i => by cases i <;> rfl) rfl))
      right_inv ω := Prod.ext (Prod.ext (funext fun e => by cases e <;> rfl)
        (funext fun o => by rcases o with _ | ⟨_ | _, _⟩ <;> rfl))
        (funext fun c => by rcases c with ⟨_ | ⟨_ | _, _⟩, _⟩ <;> rfl) }

/-- Splits the randomness into the seed of the rows of the scheme − (on the right) and the rest. -/
def coinsSecond (f : a.Keyed) (V : DrawChild Name Col Mask → Keys.Sub X) :
    ((f true).K × (∀ w l, Bl ((a.own κ).win (.inr (true, w, l)))) × (∀ y, Bl ((a.own κ).win (.inl (none, y)))) ×
        ∀ (i : Option (Name ⊕ Col)) m, V (i.map (false, ·), m)) ×
      ((f false).K × ∀ w l, Bl ((a.own κ).win (.inr (false, w, l)))) ×
        (∀ y m, V (some (true, y), m)) × (∀ y z, Bl ((a.own κ).win (.inl (some z, y)))) ≃ Coins κ f V :=
    { toFun p := ((fun | true => p.1.1 | false => p.2.1.1,
        fun | .inl (none, y) => p.1.2.2.1 y | .inl (some z, y) => p.2.2.2 y z
            | .inr (true, w, l) => p.1.2.1 w l | .inr (false, w, l) => p.2.1.2 w l),
        fun | (none, m) => p.1.2.2.2 none m | (some (false, z), m) => p.1.2.2.2 (some z) m
            | (some (true, y), m) => p.2.2.1 y m)
      invFun ω := ((ω.1.1 true, fun w l => ω.1.2 (.inr (true, w, l)), fun y => ω.1.2 (.inl (none, y)),
          fun i m => ω.2 (i.map (false, ·), m)),
        (ω.1.1 false, fun w l => ω.1.2 (.inr (false, w, l))), fun y m => ω.2 (some (true, y), m),
        fun y z => ω.1.2 (.inl (some z, y)))
      left_inv p := Prod.ext (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun i => by cases i <;> rfl)))) rfl
      right_inv ω := Prod.ext (Prod.ext (funext fun e => by cases e <;> rfl)
        (funext fun o => by rcases o with ⟨_ | _, _⟩ | ⟨_ | _, _⟩ <;> rfl))
        (funext fun c => by rcases c with ⟨_ | ⟨_ | _, _⟩, _⟩ <;> rfl) }

variable {κ} {f : a.Keyed} {V : DrawChild Name Col Mask → Keys.Sub X} (h : Hide κ f s ε)
  (hV : ∀ c, Bl (a.childWin c) ≤ V c) {b : Table X} {β : Type} [Bits β]
include h hV

/-- The rows of the scheme +, which are ∗ and the (−, y), look uniform given the key of the scheme −. The observer sees
a 1-local function `Ψ` of them. -/
theorem Hide.rows_first {Ψ : (f false).K → (Option (Name ⊕ Col) → Table X) → β} (hΨ : ∀ k, IsShift (Ψ k)) :
    (law fun ω : Coins κ f V => Ψ (ω.1.1 false) fun i =>
      row ω.1.1 (fun o => (ω.1.2 o : Table X)) b (fun c => ω.2 c) (i.map (false, ·))) ≈[s, ε]
      law fun q : (f false).K × ∀ i : Option (Name ⊕ Col), a.rowSpace V (i.map (false, ·)) =>
        Ψ q.1 fun i => q.2 i := by
  -- fix all randomness but the seed of these rows, which do not depend on the rest
  rw [← law_equiv (coinsFirst κ f V),
    law_idle ((∀ w l, Bl ((a.own κ).win (.inr (false, w, l)))) × ∀ y m, V (some (true, y), m))
    (Ω := (f false).K)]
  refine Indist.law_prod fun ξ => ?_
  have main := (h.first.wide (V := fun i m => V (i.map (false, ·), m))
    fun i m => by cases i; exacts [hV (none, m), hV (some (false, _), m)]).map_shift (hΨ ξ.1)
  simp only [law_map] at main
  refine ((Indist.of_eq (law_congr fun p => congrArg (Ψ ξ.1) (funext fun i => ?_))).trans main).mono le_rfl
    (zero_add ε).le
  cases i <;> exact congrArg₂ (· + ·) rfl (add_zero _)

/-- The rows (+, y) of the scheme − look uniform given the key of the scheme +. So they hide their summands R_y `b`,
which lie in their spaces. -/
theorem Hide.rows_second (hb : ∀ y, b ∈ Bl ((a.G true).own y)) {Ψ : (f true).K → (Name ⊕ Col → Table X) → β}
    (hΨ : ∀ k, IsShift (Ψ k)) :
    (law fun ω : Coins κ f V => Ψ (ω.1.1 true) fun y =>
      row ω.1.1 (fun o => (ω.1.2 o : Table X)) b (fun c => ω.2 c) (some (true, y))) ≈[s, ε]
      law fun q : (f true).K × ∀ y, a.rowSpace V (some (true, y)) => Ψ q.1 fun y => q.2 y := by
  -- fix all randomness but the seed of these rows
  rw [← law_equiv (coinsSecond κ f V), law_idle ((∀ w l, Bl ((a.own κ).win (.inr (true, w, l)))) ×
    (∀ y, Bl ((a.own κ).win (.inl (none, y)))) × ∀ (i : Option (Name ⊕ Col)) m, V (i.map (false, ·), m))
    (Ω := (f true).K)]
  refine Indist.law_prod fun ξ => ?_
  -- the summands R_y `b` are then fixed members of the spaces of the rows
  let δ (y) : a.rowSpace V (some (true, y)) := ⟨ξ.2.2.1 y * b,
    Submodule.mem_sup_left (Bl.mul (Bl.mono (ξ.2.2.1 y).2 Finset.subset_union_left) (hb y))⟩
  have main := (h.second.wide (V := fun y m => V (some (true, y), m)) fun y m => hV (some (true, y), m)).map_shift
    (f := fun t => Ψ ξ.1 (t + fun y => (δ y : Table X))) ((hΨ ξ.1).comp (by fun_prop))
  simp only [law_map] at main
  -- and uniform rows absorb them
  have shift := law_comp (law_add_right δ) fun t => Ψ ξ.1 fun y => t y
  refine (((Indist.of_eq (law_congr fun p => congrArg (Ψ ξ.1) (funext fun y => ?_))).trans main).trans
    (.of_eq ((law_congr fun _ => rfl).trans shift))).mono le_rfl (by simp)
  exact (add_assoc ..).symm

end Twin

end Pke.IndependentFactors
