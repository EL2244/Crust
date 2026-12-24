import NearLinearGoldreich.Conditions
import NearLinearGoldreich.Scheme.Tree
import ThreeXors.GeneralTheorem.ExplicitTree.PadsFromTwoParts
import ThreeXors.GeneralTheorem.ExplicitTree.SecurityAtOneScale
import ThreeXors.GeneralTheorem.Parameters.ObfuscationFromTwoScales

/-! # Arrays that split give pads (Lemmas 12.4 and 12.5)

Every inner node of the tree leaves eight segments of its tier unused. Together with the coordinates below the node they
form a wide family, so (Split) gives an array for it, and what is thin there is blind to the path of a child. Three XORs
adds up such arrays to a pad, and derives from pads the other tools of its security proof. -/
noncomputable section
namespace NearLinearGoldreich.Scheme
open Finset Pke Pke.Keys Pke.Keys.Shape Pke.BiasedNoise Pke.IndependentFactors Pke.WeakPrfs.Lin
open Pke.GeneralProof (HoldsK holdsK lawsJ)

/-- (Split), (Shallow) and (Hint) hold at the scale z and the level L. -/
structure Conditions (c g z L : ℕ) : Prop where
  split : NearLinearGoldreich.Split c g z L
  shallow : Shallow g z L
  hint : Hint z L

variable {κ c g m : ℕ}

theorem Conditions.mono {z L L' : ℕ} (h : Conditions c g z L) (le : L' ≤ L) : Conditions c g z L' where
  split Y G wide :=
    let ⟨Ω, i, j, F, random, splits⟩ := h.split Y G wide
    ⟨Ω, i, j, F, random.mono (Nat.pow_le_pow_right two_pos le) (lv_le le), splits⟩
  shallow := HasWeakPrf.mono h.shallow le
  hint := HintHardAt.mono h.hint le

namespace Scale
variable (B : Scale κ c g m)

/-- A column for every coordinate, node and segment. -/
abbrev Columns : Type := Fin (B.z ^ g) → B.tree.Node → ∀ φ, Fin (B.tree.cols φ)

section
variable {C : Codes} (label : Fin (B.z ^ g) → C.Label) (col : B.Columns)

/-- An inner node has a wide family each of whose columns extends the path of the node to the path of a child. -/
theorem exists_wide (ν : B.tree.Node) (inner : (system B.segment label col).depth ν < (system B.segment label col).last) :
    ∃ G : Fin 8 → Partitioned (Fin (B.z ^ g)), IsWide c (B.z ^ 6) ((system B.segment label col).below ν) G ∧
      ∀ i k, ∃ ν' : B.tree.Node, ν'.1.length = ν.1.length + 1 ∧
        (system B.segment label col).path ν' ⊆ (system B.segment label col).path ν ∪ {x ∈ (G i).set | (G i).column x = k} := by
  classical
  obtain ⟨tier, r₀, increasing₀, current, unused₀⟩ := exists_unused ν inner
  let r (i : Fin 8) := r₀ (Fin.castLE le_rfl i)
  have increasing : StrictMono r := fun i j h => increasing₀ h
  have below {x} : x ∈ (system B.segment label col).below ν ↔ (B.segment x).1 < tier := by
    rw [mem_system_below, Below, Fin.lt_def]
    omega
  let F (i) : Finset (Fin (B.z ^ g)) := {x | B.segment x = (tier, r i)}
  have mem {i x} : x ∈ F i ↔ B.segment x = (tier, r i) := mem_filter_univ x
  have outside (i) : Disjoint ((system B.segment label col).below ν) (F i) :=
    disjoint_left.2 fun x hx hx' => (below.1 hx).ne (congrArg Prod.fst (mem.1 hx'))
  have apart : Pairwise fun i j => Disjoint (F i) (F j) := fun i j ne =>
    disjoint_left.2 fun x hx hx' => ne (increasing.injective (Prod.ext_iff.1 ((mem.1 hx).symm.trans (mem.1 hx'))).2)
  refine ⟨fun i => ⟨F i, B.tree.cols (tier, r i), fun x => col x ν (tier, r i)⟩,
    ⟨outside, apart, fun i => ?_, fun i => B.cols_le_card _⟩, fun i k => ?_⟩
  · have count := Keys.Fix.card_add_mul_sum_le (I := Iio i) (R := {x | B.tree.rank (B.segment x) < B.tree.rank (tier, r i)})
      one_pos outside apart (fun x hx => (mem_filter_univ x).2 (rank_lt_of_block_lt (below.1 hx)))
      fun j hj x hx => (mem_filter_univ x).2 (mem.1 hx ▸ Nat.add_lt_add_left (increasing (mem_Iio.1 hj)) _)
    rw [one_mul, one_mul] at count
    refine le_trans ?_ ((Nat.pow_le_pow_right (Nat.add_pos_left (Nat.pow_pos B.pos) _) c.le_succ).trans (B.wide (tier, r i)))
    rw [add_assoc]
    exact Nat.pow_le_pow_left (Nat.add_le_add_left count _) c
  · refine ⟨child ν ⟨(tier, r i), {k}, card_singleton k⟩ (unused₀ _) current, rfl, fun x hx => ?_⟩
    rcases (mem_path_child _ _).1 hx with h | ⟨h, h'⟩
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_filter.2 ⟨mem.2 h, mem_singleton.1 h'⟩)

/-- **Lemma 12.4.** If (Split) holds at the level L + u, then all truncated trees have pads at the level L. -/
theorem pads {L : ℕ} (h : NearLinearGoldreich.Split c g B.z (L + B.z ^ 4)) (d : ℕ) (hd : d ≤ (system B.segment label col).last) :
    HoldsK ((system B.segment label col).padTree (Fin (2 ^ B.z ^ 4)) d 0) (4 * B.z ^ 6) (2 ^ L) (lv L) := by
  classical
  have wide := B.exists_wide label col
  set σ := system B.segment label col
  suffices main : HoldsK (σ.padTree (Fin (2 ^ B.z ^ 4)) d 0) (4 * B.z ^ 6) (2 ^ (L + B.z ^ 4))
      (Fintype.card (σ.Inner d) * lv (L + B.z ^ 4)) from fun D S =>
    let ⟨Ω, i, j, P, Q, left, right, random⟩ := main D S
    ⟨Ω, i, j, P, Q, left, right, Indist.mono random (Nat.pow_le_pow_right two_pos (Nat.le_add_right ..))
      (Schemes.loss_lv ((Fintype.card_subtype_le _).trans B.card_node) le_rfl)⟩
  refine holdsK (fun ν inner D S => ?_) hd
  obtain ⟨G, wide, children⟩ := wide ν inner
  obtain ⟨Ω, _, _, F, random, splits⟩ := h _ G wide
  choose P Q left right rest using fun ω => splits ω S
  refine ⟨Ω, inferInstance, inferInstance, fun ω i => F ω i.1 i.2, fun ω j α x => P ω j α (zeroOn (D ∪ σ.path ν) x),
    fun ω j β x => Q ω j β (zeroOn (D ∪ σ.path ν) x), ?_, fun ω j α => ?_, fun ω j β => ?_, fun ω i => ?_⟩
  · exact random.map_proj (f := fun T (i : V (4 * B.z ^ 6) × V (4 * B.z ^ 6)) => T i.1 i.2) (by fun_prop)
      (law_bijective (Equiv.curry ..).symm.bijective)
  · refine Bl.mono (Bl.comp_zeroOn (left ω j α) _) fun x => ?_
    simp only [System.la, mem_union, mem_sdiff]
    tauto
  · refine Bl.mono (Bl.comp_zeroOn (right ω j β) _) fun x => ?_
    simp only [System.la, mem_union, mem_inter]
    tauto
  · have thin : (⨆ i, Thin (G i)) ≤ (⨆ (ν' : B.tree.Node) (_ : σ.depth ν' = σ.depth ν + 1), Bl (D ∪ σ.path ν')).comap
        (LinearMap.funLeft F2 F2 (zeroOn (D ∪ σ.path ν))) := iSup_le fun i => iSup_le fun k w hw => by
      obtain ⟨ν', next, path⟩ := children i k
      refine Submodule.mem_iSup_of_mem ν' (Submodule.mem_iSup_of_mem next (Bl.mono (Bl.comp_zeroOn hw _) ?_))
      rw [union_assoc]
      exact union_subset_union Subset.rfl path
    convert Submodule.mem_comap.1 (thin (rest ω i.1 i.2)) using 1
    funext x
    simp only [LinearMap.funLeft_apply, Pi.add_apply, Finset.sum_apply, Pi.mul_apply]

end

/-- The pads, the row schemes and the generator family are secure at the level L, for all labels and columns. The keys of
the pads have `lam` bits for each node, and k bounds the length of the names in the signature. -/
def Tools (k lam L : ℕ) : Prop := ∀ {C : Codes} (label : Fin (B.z ^ g) → C.Label) (col : B.Columns),
  PadsAndRows (system B.segment label col) (Fin (2 ^ B.z ^ 4)) (Fin (2 ^ B.z ^ 4)) (Fin (2 ^ (8 * B.z ^ 4))) lam
    (4 * (k * B.z ^ 4)) (2 ^ L) (lv L) ∧
  ∀ {Src : Type} {b : ℕ} (top : (shapeLevels B.segment label col).B = b + 1)
    (Φ : Quad.Frame B.tree.Node (Fin (2 ^ B.z ^ 4)) (Fin (2 ^ B.z ^ 4)) (Fin (2 ^ (8 * B.z ^ 4))) C b) (Sr : Sources C b Src),
    Φ.len ≤ k → Fintype.card C.Chunk ≤ 2 ^ B.z ^ 4 → (Sr.cutLaw Φ lam (shapeLevels B.segment label col) top).Holds (2 ^ L) (lv L)

/-- The coins of the pads can be taken to be strings, of one length for all labels, columns and depths. -/
theorem pads_on_strings {L : ℕ} (h : NearLinearGoldreich.Split c g B.z (L + B.z ^ 4)) : ∃ lam, ∀ width ≤ 4 * B.z ^ 6,
    ∀ {C : Codes} (label : Fin (B.z ^ g) → C.Label) (col : B.Columns), ∀ d ≤ (system B.segment label col).last, ∃ size,
      ((system B.segment label col).padTree (Fin (2 ^ B.z ^ 4)) d lam).Holds width size (2 ^ L) (1 / 2 ^ L + lv L) := by
  by_cases labels : ∃ C : Codes, Nonempty (Fin (B.z ^ g) → C.Label)
  swap
  · exact ⟨0, fun _ _ C label => (labels ⟨C, ⟨label⟩⟩).elim⟩
  obtain ⟨C₀, ⟨label₀⟩⟩ := labels
  choose l round using fun p : B.Columns × Fin (2 * B.tree.half * B.tree.steps + 1) =>
    (B.pads label₀ p.1 h p.2 (Nat.le_of_lt_succ p.2.2)).round L
  obtain ⟨lam, long⟩ := Finite.exists_le l
  refine ⟨lam, fun width le C label col d hd => round (col, ⟨d, Nat.lt_succ_of_le hd⟩) _ ?_ width le⟩
  rcases isEmpty_or_nonempty ((system B.segment label col).Inner d) with e | e
  · exact .inr ⟨fun y => e.false y.1⟩
  · exact .inl ((long _).trans (Nat.le_mul_of_pos_left _ Fintype.card_pos))

end Scale

/-- **Lemma 12.5,** apart from the circuit pair. The three conditions give the tools, at a tenth of the level. -/
theorem tools_of_conditions : ∃ K : ℕ, ∀ {κ c g m k L : ℕ} (B : Scale κ c g m), 0 < k → k ≤ m → K ≤ m → K * B.z ^ g ≤ L →
    Conditions c g B.z (10 * L) → ∃ lam, B.Tools k lam L := by
  obtain ⟨K, k₀, y₀, laws⟩ := lawsJ
  refine ⟨K + 5 * k₀ + y₀ + 200, fun {κ c g m k L} B hk km large high h => ?_⟩
  have : Nonempty (Fin (2 ^ B.z ^ 4)) := ⟨⟨0, Nat.two_pow_pos _⟩⟩
  have z := B.large
  have short := B.short
  have uℓ := B.pow_le (show 4 ≤ 6 by decide)
  have ku := B.mul_le km
  have zu : (5 * k₀ + 200) * B.z ≤ B.z ^ 4 :=
    (Nat.mul_le_mul_right _ (le_trans (by omega) (B.le_pow (i := 3) (by decide)))).trans_eq (pow_succ B.z 3).symm
  simp only [add_mul, mul_assoc] at high zu
  obtain ⟨lam, pads⟩ := B.pads_on_strings (h.mono (show 9 * L + B.z ^ 4 ≤ _ by omega)).split
  have h := h.mono (show 8 * L ≤ _ by omega)
  exact ⟨lam, fun label col => laws (y := 5 * B.z) (w := 3 * B.z) (Nat.succ_pos _) B.card_node (Fintype.card_fin _).le (by omega) hk
    (by omega) (by omega) (by rw [mul_left_comm]; omega) (by omega) (by omega) h.shallow h.hint label col
    (pads _ (Nat.mul_le_mul_left 4 ku) label col)⟩

end NearLinearGoldreich.Scheme
