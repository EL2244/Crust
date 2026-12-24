import ThreeXors.Paper.General.Translation.Keys
import ThreeXors.Paper.General.Translation.Pads
import ThreeXors.ExplicitGeneralTheorem

/-! # Proofs of the ways to make pads

The mathematics is in `ExplicitGeneralTheorem` and the folder `Pads`. Here the hypothesis of each result is put into the
working definitions, and its conclusion is read back. -/

noncomputable section
namespace ThreeXors.Paper
open Filter Function Complexity Cryptography
variable {t : PadTree} {n T τ Λ : ℕ}

/-! ## Numbers -/

theorem PadTree.HasRoom.room (h : t.HasRoom T τ Λ) : Generic.Room t.κ t.j t.z t.n T τ Λ := by
  obtain ⟨⟨hκ, wide, hz, long⟩, hT, factors, products⟩ := h
  rw [exponent_eq] at wide long
  exact ⟨hκ, wide, hz, long, hT, Nat.log2_eq_log_two ▸ factors, products⟩

theorem PadTree.hasPads_of_level {L : ℕ} (h : Generic.Pads t.κ (2 ^ t.j) t.z t.n (2 ^ L) (Generic.inv L)) :
    t.HasPads (2 ^ L) (1 / 2 ^ L) :=
  cast_inv L ▸ (t.hasPads_iff ..).2 h

theorem PadTree.hasPads_of_rational {S : ℕ} {ε : ℝ} (q : RationalBelow ε)
    (h : Generic.Pads t.κ (2 ^ t.j) t.z t.n S ((2 ^ t.u : ℕ) * q.val)) : t.HasPads S (2 ^ t.u * ε) :=
  ((t.hasPads_iff ..).2 h).mono le_rfl (by push_cast; exact mul_le_mul_of_nonneg_left q.2 (by positivity))

/-- A sum of products, as the working definitions write it. -/
theorem sum_prod_eq {N : ℕ} (h : Fin N → Fin T → F2) :
    @Eq F2 (∑ ι, ∏ i, h ι i) (ThreeXors.sum N fun ι => ThreeXors.prod T (h ι)) :=
  ((Split.sum_eq _ _).trans (Finset.sum_congr rfl fun _ _ => Split.prod_eq _ _)).symm

/-! ## Two-part forms -/

/-- A rule of the working definitions. -/
def Rule.ofWindows {R G : Generic.Window n} {D : Fin T → Str n → Generic.Window n} (h : Generic.Rule R G D) :
    Rule {ξ | R ξ} {ξ | G ξ} T where
  sets x i := {ξ | D i x ξ}
  dependsOn x x' same := funext fun i => h.1 i x x' same
  subset x i := h.2.1 i x
  disjoint x i i' ne := Set.disjoint_left.2 fun ξ mem mem' => ne (h.2.2 i i' x ξ mem mem')

theorem Rule.IsForm.form {R G : Set (Fin n)} {D : Rule R G T} {f : Table n} :
    D.IsForm Λ f → Generic.Form (n := n) (fun i x ξ => ξ ∈ D.sets x i) Λ f := by
  rintro ⟨φ, blind, rfl⟩
  exact ⟨φ, blind, fun (x : Str n) => Eq.trans (α := F2) (by simp) (sum_prod_eq fun ι i => φ ι i x)⟩

instance (R G : Set (Fin n)) : _root_.Finite (Rule R G T) :=
  .of_injective Rule.sets fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ same => by simpa using same

theorem length_all_eq_ncard (G : Generic.Window n) : (Generic.all G).length = {ξ | G ξ}.ncard := by
  classical
  simpa [Set.ncard_eq_toFinset_card'] using Pke.GeneralProof.length_all (Finset.univ.filter G)

theorem forms_give_pads : FormsGivePads := by
  intro t T τ Λ S ε room forms
  replace forms (G : Fin 4 → Set (Fin t.n)) (disjoint : Pairwise (Disjoint on G)) :=
    forms (G 0) (G 1) (G 2) (G 3) ((List.pairwise_ofFn (f := G)).2 fun _ _ lt => disjoint lt.ne)
  obtain ⟨q, forms⟩ := (eventually_all.2 fun G => eventually_imp_distrib_left.2 fun disjoint =>
    eventually_all.2 fun D => eventually_all.2 fun Z => (forms G disjoint D Z).eventually_rational).exists
  refine t.hasPads_of_rational q (ThreeXors.forms_give_pads _ _ _ _ T τ Λ S q room.room fun G D Z disjoint hD hZ => ?_)
  have array := forms (fun a => {ξ | G a ξ})
    (fun a b ne => Set.disjoint_left.2 fun ξ ha hb => ne (disjoint a b ξ ha hb)) (.ofWindows hD) (.ofWindows hZ)
  obtain ⟨r, F, twoParts, secure⟩ := array.on_strings _ isProj_arrayString
  refine ⟨r, F, secure, fun k α β => ?_⟩
  obtain ⟨f, g, first, second, sum⟩ := twoParts k α β
  exact ⟨f, g, first.form, length_all_eq_ncard (G 1) ▸ second.form, congrFun sum⟩

/-! ## Matrices with a two-part identity -/

/-- The working definitions write a placement as a partial map. -/
theorem exists_placement {f : ℕ} (p : Fin n → Option (Fin T × Fin f))
    (distinct : ∀ ξ ξ' i i' c, p ξ = some (i, c) → p ξ' = some (i', c) → ξ = ξ') :
    ∃ p' : Placement n T f, ∀ o y, p'.put o y = Generic.place p o y := by
  let placed := Finset.univ.filter fun ξ => (p ξ).isSome
  have defined (ξ : placed) : ∃ i c, p ξ = some (i, c) := by
    simpa [Option.isSome_iff_exists] using (Finset.mem_filter.1 ξ.2).2
  choose block position eq using defined
  refine ⟨⟨placed, block, position, fun ξ ξ' same => Subtype.ext (distinct _ _ _ _ _ (eq ξ) (same ▸ eq ξ'))⟩,
    fun o y => funext fun ξ => ?_⟩
  change _ = (p ξ).elim (o ξ) fun q => y q.1 q.2
  by_cases mem : ξ ∈ placed
  · rw [eq ⟨ξ, mem⟩]
    exact dite_eq_left mem
  · rw [show p ξ = none by simpa [placed] using mem]
    exact dite_eq_right mem

theorem identity_gives_pads : IdentityGivesPads := by
  intro t T τ Λ S ε room b short matrices
  obtain ⟨q, matrices⟩ :=
    ((eventually_all_finite (Set.finite_Icc ..)).2 fun f mem => (matrices f mem).eventually_rational).exists
  refine t.hasPads_of_rational q
    (ThreeXors.identity_gives_pads _ _ _ _ T τ Λ b S q room.room short fun f low high => ?_)
  obtain ⟨r, θ, twoParts, secure⟩ := (matrices f ⟨low, high⟩).on_strings _ isProj_matrixString
  refine ⟨r, fun k => curry (θ k), secure, fun k p distinct a => ?_⟩
  obtain ⟨placement, same⟩ := exists_placement p distinct
  obtain ⟨e, identity⟩ := twoParts k placement a
  refine ⟨e, fun o => ?_⟩
  obtain ⟨W, h, ignores, eq⟩ := identity o
  exact ⟨W, h, ignores, fun x y => (congrArg (fun row => θ k (a, row) x) (same o y).symm).trans <|
    (eq x y).trans (congrArg₂ (· + ·) (Split.sum_eq _ _).symm (sum_prod_eq _))⟩

/-! ## Lookup matrices -/

theorem LookupMatrixExists.on_strings {K b b' L : ℕ} (h : LookupMatrixExists n K b b' L) :
    Generic.LookupMatrix n K b b' L := by
  obtain ⟨ν, few, Φ, matrix⟩ := h
  rw [← cast_inv] at matrix
  obtain ⟨r, θ, lookups, secure⟩ := matrix.on_strings _ isProj_matrixString
  choose index pointer table entries using lookups
  obtain rfl : θ = _ := funext₃ entries
  refine ⟨r, ν, pointer, index, fun k i => curry (table k i), Φ, few, ?_⟩
  exact (congrArg (Generic.Pseudorandom · _ _) (funext₂ fun _ _ => Split.sum_eq _ _)).mpr secure

theorem HasDecomposition.hasTwoParts {K f A B : ℕ} (h : HasDecomposition K f T A B) :
    Generic.HasTwoParts K f T A B := by
  obtain ⟨e, identity⟩ := h
  refine ⟨e, fun Φ S => ?_⟩
  obtain ⟨W, h, ignores, eq⟩ := identity (Φ, swap S)
  exact ⟨W, h, ignores, fun p y => (eq p y).trans (congrArg₂ (· + ·) (Split.sum_eq _ _).symm (sum_prod_eq _))⟩

theorem decomposition_gives_pads : DecompositionGivesPads := fun t T τ B K b b' L L' room short margin matrix parts =>
  t.hasPads_of_level <| two_parts_give_pads _ _ _ _ T τ B K b b' L L' room.room short margin matrix.on_strings
    fun f low high => (parts f ⟨low, high⟩).hasTwoParts

theorem matrix_gives_pads : MatrixGivesPads := by
  intro κ hκ c₀ x hx
  filter_upwards [eventually_atTop.2 (ThreeXors.matrix_gives_pads κ c₀ x hκ hx)] with j ⟨large, pads⟩
  refine ⟨⟨_, j, large⟩, rfl, by rw [exponent_eq], (eventually_atTop.2 pads).mono fun z pads K few L matrix => ?_⟩
  rw [Setting.U_eq] at few matrix
  rw [Setting.tree, Setting.U_eq]
  exact PadTree.hasPads_of_level (pads K L (few.trans_eq (by rw [Generic.U, pow_mul' 2 x]; ring)) matrix.on_strings)

end ThreeXors.Paper
