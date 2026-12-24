import ThreeXors.IndependentFactors.Shifts.SharingPolynomials.IdentityOfSharing
import ThreeXors.IndependentFactors.Shifts.SharingPolynomials.SumsOfPseudorandomTables

/-! # The sharing hides the factors

(Share hiding) in Theorem 23.35(d): the aggregates, together with the shares of one side of each origin, hide the
factors that were shared (`hides`). The hybrids first replace the pairs of split masks, which makes the aggregates of
all kinds uniform. The rows then occur only in the aggregate of the left factors, and are replaced as well. -/

noncomputable section

set_option synthInstance.maxSize 512

namespace Pke.IndependentFactors.Top.Parts

open Pke.Keys MvPolynomial Classical

variable {X Cl : Type} [Fintype X] [DecidableEq X] {T : PadTree X} {O I I' Name Col Mask Sy J Cp Kd : Type}
  [Fintype Sy] [Fintype J] {a : Top T O I I' Name Col Mask}
  {D : O → TopTask I I' Name Col T.Node → Draw X Cl Sy J Cp} {s : ℕ} {δ η : ℝ} (P : a.Parts D s δ)
  (κ : DrawRole → Cl) {A : Set Cl}

/-- The randomness of the row of a left component: its key and the values of its top symbols. -/
abbrev RowCoins (g : O × I) : Type := (P.f g.1 g.2).K × ∀ n, Bl ((a.own κ g.1).win (g.2, n))

/-- The randomness of the split mask of a task: its key and the values of its symbols. -/
abbrev MaskCoins (o : O) (c : TopTask I I' Name Col T.Node) : Type := (P.M o c).K × ∀ ν, Bl ((D o c).sym.win ν)

/-- The randomness of all origins, regrouped by rows and by pairs of split masks. -/
def coins (A : Set Cl) (kind : Name ⊕ Col × T.Node → Kd) :
    ((∀ g, P.RowCoins κ g) × ∀ (z : (O × I × (Name ⊕ Col × T.Node)) × I') t, P.MaskCoins z.1.1 (z.1.2, z.2, t)) ≃
      ∀ o, P.Key o × ∀ ν, Bl (((a.share D κ A kind).sym o).win ν) where
  toFun p o := ((fun i => (p.1 (o, i)).1, fun c => (p.2 ((o, c.1), c.2.1) c.2.2).1),
    fun | .inl n => (p.1 (o, n.1)).2 n.2 | .inr x => (p.2 ((o, x.1.1), x.1.2.1) x.1.2.2).2 x.2)
  invFun ω := (fun g => ((ω g.1).1.1 g.2, fun n => (ω g.1).2 (.inl (g.2, n))),
    fun z t => ((ω z.1.1).1.2 (z.1.2, z.2, t), fun ν => (ω z.1.1).2 (.inr ((z.1.2, z.2, t), ν))))
  left_inv _ := rfl
  right_inv _ := _root_.funext fun _ => Prod.ext rfl (funext fun ν => by cases ν <;> rfl)

variable {P κ}

/-- The two split masks of a product and a right component hide any table `d` in their space, such as f b, whichever
side `t` is revealed. -/
theorem hides_mask_pair (fit : a.Fit D A) {o : O} {x : I × (Name ⊕ Col × T.Node)} {j : I'} {d : Table X}
    (hd : d ∈ Bl (a.first o x ∩ a.β o j)) {t : F2} {Ξ : F2 → Type} [∀ i, Finite (Ξ i)] [∀ i, Nonempty (Ξ i)]
    {w : ∀ i, P.MaskCoins o (x, j, i) → J → Fin 2 → Table X} {w' : ∀ i, Ξ i → J → Fin 2 → Table X}
    (h : ∀ i, (law fun k : P.MaskCoins o (x, j, i) => ((t + i) • (D o _).sym.value k.2 ((P.M o _).mask k.1), w i k))
      ≈[s, δ] law fun q : (D o (x, j, i)).space × Ξ i => ((t + i) • (q.1 : Table X), w' i q.2)) :
    (law fun k : ∀ i, P.MaskCoins o (x, j, i) =>
      (d + ∑ i, (D o _).sym.value (k i).2 ((P.M o _).mask (k i).1), fun i => w i (k i))) ≈[s, 2 * δ]
      law fun q : (D o (x, j, 0)).space × ∀ i, Ξ i => ((q.1 : Table X), fun i => w' i (q.2 i)) := by
  obtain ⟨c, hc⟩ := fit.win o (x, j, 0)
  exact indist_two_masks (W := fun i => (D o (x, j, i)).space) (K := fun i => P.MaskCoins o (x, j, i)) (K' := Ξ)
    (m := fun i k => (D o _).sym.value k.2 ((P.M o _).mask k.1)) (w := w) (w' := w')
    (fun i => by simp only [Draw.space, fit.space o x j i]) (fun i k => (P.M o _).value_mask_mem k.1 k.2) h
    (Submodule.mem_iSup_of_mem c (Bl.mono hd hc))

variable [Fintype Name] [Fintype Col] [Fintype Mask]

/-- The row of a left component looks uniform among the tables blind to the window of that component. -/
theorem hides_row {g : O × I}
    (h : (P.f g.1 g.2).Hides (fun _ : Unit => (a.G g.1 g.2).base) (fun _ => (a.G g.1 g.2).own) s η) :
    (law fun p : P.RowCoins κ g => ∑ m, (p.2 (.inl m) : Table X) + ∑ y, (p.2 (.inr (.inl y)) : Table X) *
      (P.f g.1 g.2).common p.1 (fun w l => (p.2 (.inr (.inr (w, l))) : Table X)) y) ≈[s, η]
      law fun t : Bl (a.G g.1 g.2).base => (t : Table X) := by
  let e : (((P.f g.1 g.2).K × ∀ w l, Bl ((a.G g.1 g.2).common (.inr w) ∪ T.leaf l)) ×
      (Unit → ∀ m, Bl ((a.G g.1 g.2).mask m ∪ (a.G g.1 g.2).base)) × (Unit → ∀ y, Bl ((a.G g.1 g.2).own y))) ≃
      P.RowCoins κ g :=
    { toFun p := (p.1.1, fun | .inl m => p.2.1 () m | .inr (.inl y) => p.2.2 () y | .inr (.inr x) => p.1.2 x.1 x.2)
      invFun q := ((q.1, fun w l => q.2 (.inr (.inr (w, l)))), fun _ m => q.2 (.inl m), fun _ y => q.2 (.inr (.inl y)))
      left_inv _ := rfl
      right_inv _ := Prod.ext rfl (funext fun n => by rcases n with _ | _ | _ <;> rfl) }
  rw [← law_equiv e, ← law_comp (law_apply (K := fun _ : Unit => Bl (a.G g.1 g.2).base) ())]
  exact h.map_proj (IsProj.apply ())

variable [Fintype O] [Fintype I] [Fintype I'] [Fintype Kd] (kind : Name ⊕ Col × T.Node → Kd)

omit [Fintype X] [Fintype Sy] [Fintype J] [Fintype Name] [Fintype Col] [Fintype Mask] [Fintype O] [Fintype I]
  [Fintype I'] [Fintype Kd] in
/-- The space of the aggregate of a kind is the sum of the spaces of the pairs of split masks of that kind. -/
theorem space_some [Fintype X] (fit : a.Fit D A) (l : Kd) : (a.share D κ A kind).space (some l) =
    ⨆ (z : (O × I × (Name ⊕ Col × T.Node)) × I') (_ : kind z.1.2.2 = l), (D z.1.1 (z.1.2, z.2, 0)).space := by
  refine le_antisymm (iSup₂_le fun o c => iSup_le fun h => ?_) (iSup₂_le fun z h => iSup_le fun i => ?_)
  · refine le_iSup₂_of_le ((o, c.1.1), c.1.2.1) h (le_iSup_of_le c.2 (le_of_eq ?_))
    exact congrArg (fun F => Bl (F c.2)) (fit.space o c.1.1 c.1.2.1 c.1.2.2)
  · exact le_iSup₂_of_le z.1.1 ((z.1.2, z.2, 0), i) (le_iSup_of_le h le_rfl)

/-- Puts the view together from the aggregate of the left factors, the other aggregates, and the live pairs of the split
masks. -/
private def assembleView
    (u : Table X) (r : (Kd → Table X) × ((O × I × (Name ⊕ Col × T.Node)) × I' → F2 → J → Fin 2 → Table X)) :
    (Option Kd → Table X) × (O → TopTask I I' Name Col T.Node × J → Fin 2 → Table X) :=
  (fun l => l.elim u r.1, fun o j => r.2 ((o, j.1.1), j.1.2.1) j.1.2.2 j.2)

omit [Fintype Sy] [Fintype J] [Fintype Name] [Fintype Col] [Fintype Mask] [Fintype O] [Fintype I] [Fintype I']
  [Fintype Kd] in
/-- The live pairs of an origin are those of its split masks, each at the side shifted by the side of its task. -/
private theorem onSide_share (o : O) (t : F2) (W : TopTask I I' Name Col T.Node × J → Fin 2 → Table X) :
    onSide ((a.share D κ A kind).side o) t W =
      fun j => onSide (D o j.1).side (t + j.1.2.2) (fun j' => W (j.1, j')) j.2 := _root_.funext fun j =>
  if_congr (by rw [← sub_eq_iff_eq_add, CharTwo.sub_eq_add]; rfl) rfl rfl

omit [Fintype Kd] in
/-- The view in the form that the hybrids use, with the right factors split into their components `b`: an aggregate of a
kind is a sum with one post for each pair of split masks. -/
private theorem view_eq (k : ∀ o, P.Key o)
    (v : O → TopSymbol I Name Col Mask T.Leaf ⊕ TopTask I I' Name Col T.Node × Sy → Table X) (x : O → Table X)
    (b : O → I' → Table X) (t : O → F2) :
    (post k v kind x fun o => ∑ j, b o j, fun o => onSide ((a.share D κ A kind).side o) (t o) fun j =>
      ![fst (k o) (v o) j, snd (k o) j]) =
    assembleView (∑ o, x o + ∑ g : O × I, row (k g.1) (v g.1) g.2)
      (fun l => ∑ z : (O × I × (Name ⊕ Col × T.Node)) × I' with kind z.1.2.2 = l,
        (first (k z.1.1) (v z.1.1) z.1.2 * b z.1.1 z.2 + ∑ i, mask (k z.1.1) (v z.1.1) (z.1.2, z.2, i)),
      fun z i => onSide (D z.1.1 (z.1.2, z.2, i)).side (t z.1.1 + i) fun j =>
        ![fst (k z.1.1) (v z.1.1) ((z.1.2, z.2, i), j), snd (k z.1.1) ((z.1.2, z.2, i), j)]) := by
  refine Prod.ext (funext fun l => ?_) (funext fun o => onSide_share ..)
  cases l with
  | none =>
    simp only [post, Sharing.post, pad, assembleView, Option.elim, Finset.sum_add_distrib, Fintype.sum_prod_type]
  | some l =>
    simp only [post_some, hidden, assembleView, Option.elim, Finset.mul_sum, Fintype.sum_prod_type (α₁ := I'),
      ← Finset.sum_add_distrib, Finset.sum_filter, Fintype.sum_prod_type (α₂ := I'), Finset.sum_ite_irrel,
      Finset.sum_const_zero]

/-- (Share hiding): given the shares of the sides `t`, the aggregates look uniform, and these shares look independent of
the data. Each origin loses `η` for each row and `δ` for each task. -/
theorem hides (fit : a.Fit D A)
    (rows : ∀ o i, (P.f o i).Hides (fun _ : Unit => (a.G o i).base) (fun _ => (a.G o i).own) s η) (t : O → F2) :
    ∃ (Ξ : Type) (_ : Finite Ξ) (_ : Nonempty Ξ) (U : Ξ → O → TopTask I I' Name Col T.Node × J → Fin 2 → Table X),
      (∀ ξ, (a.share D κ A kind).Fits (U ξ)) ∧ ∀ x y : O → Table X, (∀ o, x o ∈ ⨆ i, Bl (a.G o i).base) →
        (∀ o, y o ∈ ⨆ j, Bl (a.β o j)) →
        (law fun ω : ∀ o, P.Key o × ∀ ν, Bl (((a.share D κ A kind).sym o).win ν) =>
          (post (fun o => (ω o).1) (fun o ν => ((ω o).2 ν : Table X)) kind x y,
            fun o => onSide ((a.share D κ A kind).side o) (t o) fun j =>
              ![fst (ω o).1 (fun ν => ((ω o).2 ν : Table X)) j, snd (ω o).1 j]))
          ≈[s, Fintype.card O * (Fintype.card I * η + Fintype.card (TopTask I I' Name Col T.Node) * δ)]
          law fun q : (∀ l, (a.share D κ A kind).space l) × Ξ =>
            (fun l => (q.1 l : Table X), fun o => onSide ((a.share D κ A kind).side o) (t o) (U q.2 o)) := by
  -- the ideal shares are the ideal families of all split masks, which come in pairs
  choose Ξ _ _ U fits masks using fun o c => (P.M o c).hides (t o + c.2.2)
  let Slot := (O × I × (Name ⊕ Col × T.Node)) × I'
  refine ⟨∀ (z : Slot) i, Ξ z.1.1 (z.1.2, z.2, i), inferInstance, inferInstance,
    fun ξ o j => U o j.1 (ξ ((o, j.1.1), j.1.2.1) j.1.2.2) j.2, fun ξ o j => fits o j.1 _ j.2, fun x y hx hy => ?_⟩
  -- split the right factors into their components
  have split (o) : ∃ b : ∀ j, Bl (a.β o j), y o = ∑ j, (b j : Table X) := by
    simpa [eq_comm] using (Submodule.mem_iSup_finset_iff_exists_sum (s := .univ) _ (y o)).1 (by simpa using hy o)
  choose b hb using split
  obtain rfl := _root_.funext hb
  let row (g : O × I) (p : P.RowCoins κ g) : Table X := ∑ m, (p.2 (.inl m) : Table X) +
    ∑ y, (p.2 (.inr (.inl y)) : Table X) * (P.f g.1 g.2).common p.1 (fun w l => (p.2 (.inr (.inr (w, l))) : Table X)) y
  let w' (z : Slot) (i) (ξ : Ξ z.1.1 (z.1.2, z.2, i)) : J → Fin 2 → Table X :=
    onSide (D z.1.1 (z.1.2, z.2, i)).side (t z.1.1 + i) (U _ _ ξ)
  let ideal (q : (∀ l, (a.share D κ A kind).space (some l)) × ∀ (z : Slot) i, Ξ z.1.1 (z.1.2, z.2, i)) :
      (Kd → Table X) × (Slot → F2 → J → Fin 2 → Table X) := (fun l => q.1 l, fun z i => w' z i (q.2 z i))
  -- the last hybrid: once the split masks are ideal, the rows hide the sum of the left factors
  have pads : (law fun q : (∀ g, P.RowCoins κ g) × _ => assembleView (∑ o, x o + ∑ g, row g (q.1 g)) (ideal q.2))
      ≈[s, ∑ _ : O × I, η] law fun q : (a.share D κ A kind).space none × _ => assembleView q.1 (ideal q.2) :=
    Indist.law_prod' fun q => by
      have sum := indist_add_sum (v := row) (fun g => hides_row (rows g.1 g.2)) (d := ∑ o, x o)
        (sum_mem fun o _ => SetLike.le_def.1
          (iSup_le fun i => le_iSup_of_le (f := fun i : O × I => Bl (a.G i.1 i.2).base) (o, i) le_rfl) (hx o))
      rw [iSup_prod] at sum
      exact sum.map_proj (f := fun u => assembleView u (ideal q))
        (.prodMk (.pi fun | none => .id | some _ => .const _) (.const _))
  -- its result is the ideal view
  have ends : (law fun q : (a.share D κ A kind).space none × _ => assembleView q.1 (ideal q.2)) =
      law fun q : (∀ l, (a.share D κ A kind).space l) × ∀ (z : Slot) i, Ξ z.1.1 (z.1.2, z.2, i) =>
        (fun l => (q.1 l : Table X), fun o => onSide ((a.share D κ A kind).side o) (t o)
          fun j => U o j.1 (q.2 ((o, j.1.1), j.1.2.1) j.1.2.2) j.2) := by
    rw [← law_equiv (((Equiv.piOptionEquivProd (β := fun l => (a.share D κ A kind).space l)).prodCongr
      (.refl _)).trans (Equiv.prodAssoc ..))]
    simp only [onSide_share]
    exact law_congr fun q => Prod.ext (funext fun l => by cases l <;> rfl) rfl
  -- the first hybrid: fix the randomness `p` of the rows, and replace the split masks
  simp only [view_eq]
  rw [← law_equiv (P.coins κ A kind), ← ends]
  refine (Indist.trans (ε := ∑ _ : Slot, 2 * δ) (Indist.law_prod fun p => ?_) pads).mono le_rfl (le_of_eq ?_)
  -- each pair hides its table `d z` = f b, and the aggregates are sums over the pairs
  · let d (z : Slot) : Table X := ((p (z.1.1, z.1.2.1)).2 (.inr (.inl (Rows.row z.1.2.2))) : Table X) *
      (P.f z.1.1 z.1.2.1).first (p (z.1.1, z.1.2.1)).1 z.1.2.2 * (b z.1.1 z.2 : Table X)
    have hd (z) : d z ∈ Bl (a.first z.1.1 z.1.2 ∩ a.β z.1.1 z.2) := Bl.mul_inter (Bl.mul_inter (Subtype.property _)
      (Bl.mono ((P.f _ _).first_mem _ _) Finset.subset_union_left)) (b _ _).2
    let w (z : Slot) (i) (k : P.MaskCoins z.1.1 (z.1.2, z.2, i)) : J → Fin 2 → Table X :=
      onSide (D z.1.1 (z.1.2, z.2, i)).side (t z.1.1 + i) fun j => ![eval (Option.elim'
        ((P.f z.1.1 z.1.2.1).second (p (z.1.1, z.1.2.1)).1 z.1.2.2) fun ν => k.2 ν) ((P.M _ _).fst k.1 j),
        (P.M _ _).snd k.1 j]
    have sums := indist_fiberSum (K := fun z : Slot => ∀ i, P.MaskCoins z.1.1 (z.1.2, z.2, i))
      (K' := fun z => ∀ i, Ξ z.1.1 (z.1.2, z.2, i))
      (v := fun z k => d z + ∑ i, (D z.1.1 (z.1.2, z.2, i)).sym.value (k i).2 ((P.M _ _).mask (k i).1))
      (w := fun z k i => w z i (k i)) (w' := fun z k i => w' z i (k i))
      (fun z => kind z.1.2.2) (space_some (κ := κ) kind fit) fun z =>
      hides_mask_pair fit (hd z) (w := w z) (w' := w' z) fun i =>
        masks z.1.1 (z.1.2, z.2, i) _ (Bl.mono ((P.f _ _).second_mem _ _) (fit.cof z.1.1 (z.1.2, z.2, i)))
    exact sums.map_proj (f := assembleView (∑ o, x o + ∑ g, row g (p g)))
      (.prodMk (.pi fun | none => .const _ | some l => by simp only [Option.elim]; fun_prop) (by fun_prop))
  -- add up the losses
  · simp only [Slot, Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
    push_cast
    ring

end Pke.IndependentFactors.Top.Parts
