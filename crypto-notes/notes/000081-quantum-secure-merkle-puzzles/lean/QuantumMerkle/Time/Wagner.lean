import QuantumMerkle.Time.Targets

/-!
# Sorting lists all solutions

Wagner's algorithm computes the list of each node from the lists of its two children (Definition 3.1(c)), and gives up when
a list has more than `k m` elements. There are polylogarithmically many merges, so the time is about `m`.
-/

noncomputable section
namespace QuantumMerkle.Time
open Complexity.WordRAM

/-! ## The algorithm -/

section
variable {α : Type} {h : ℕ}

/-- The tuple with the two given halves. -/
def glue (z : (Fin (2 ^ h) → α) × (Fin (2 ^ h) → α)) : Fin (2 ^ (h + 1)) → α :=
  fun j => if lt : j.val < 2 ^ h then z.1 ⟨j, lt⟩ else z.2 ⟨j - 2 ^ h, by have := j.2; omega⟩

theorem glue_eq_iff {z : (Fin (2 ^ h) → α) × (Fin (2 ^ h) → α)} {w : Fin (2 ^ (h + 1)) → α} :
    glue z = w ↔ z = (w ∘ leafOf false, w ∘ leafOf true) := by
  constructor <;> rintro rfl
  · ext j <;> simp [glue, leafOf]
  · funext j
    unfold glue
    split_ifs with lt
    exacts [rfl, congrArg w (Fin.ext (Nat.add_sub_cancel' (Nat.le_of_not_lt lt)))]

namespace Size
variable (p : Size)

/-- The limit `k m` on the length of a list. -/
abbrev limit : ℕ := leaves p.ℓ * 2 ^ p.ℓ

/-- A list of tuples that is within the limit. -/
abbrev ShortList (h : ℕ) : Type := {l : List (p.setup.Tuple h) // l.length ≤ p.limit}

/-- The list at a leaf. -/
def leafList : p.ShortList 0 :=
  ⟨List.ofFn fun i _ => p.nthLabel i, List.length_ofFn.trans_le (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))⟩

/-- The pairs from two lists whose labels, in the tables `F` and `G`, add up to the target. -/
def merge (F G : p.setup.Table h) (target : p.setup.Label) (l r : p.ShortList h) : Option (p.ShortList (h + 1)) :=
  (atMost p.limit (join (fun z => Scalar.toNat (target - p.setup.label (p.setup.restrict F z)))
    (fun z => Scalar.toNat (p.setup.label (p.setup.restrict G z))) l.1 r.1)).map
      fun pairs => ⟨pairs.1.map glue, (List.length_map _).trans_le pairs.2⟩

/-- Wagner's algorithm on a subtree. -/
def wagner : {h : ℕ} → p.setup.Table h → Targets p.setup.Label h → Option (p.ShortList h)
  | _, _, .leaf => some p.leafList
  | _, F, .node target child =>
    (wagner (p.setup.below false F) (child false)).elim none fun l =>
      (wagner (p.setup.below true F) (child true)).elim none fun r =>
        p.merge (p.setup.below false F) (p.setup.below true F) target l r

/-- It gives up exactly when some list is too long, and otherwise returns every element of the top list once. -/
theorem wagner_spec (F : p.setup.Table h) (s : Targets p.setup.Label h) :
    (p.wagner F s).elim (p.setup.Overflows F s) fun l =>
      ¬p.setup.Overflows F s ∧ l.1.Nodup ∧ l.1.toFinset = p.setup.list F s := by
  have mem_list {h} (F : p.setup.Table h) (s z) : z ∈ p.setup.list F s ↔ p.setup.targetsOf (p.setup.restrict F z) = s := by
    simp [Setup.list]
  induction s with
  | leaf =>
    refine ⟨id, List.nodup_ofFn.2 fun i j eq => p.nthLabel.injective (congrFun eq 0), Finset.ext fun z => ?_⟩
    refine iff_of_true (List.mem_toFinset.2 (List.mem_ofFn.2 ⟨p.nthLabel.symm (z 0), funext fun j => ?_⟩))
      ((mem_list ..).2 rfl)
    rw [Equiv.apply_symm_apply, show j = 0 from Fin.ext (Nat.lt_one_iff.1 j.2)]
  | node target child ih =>
    have left := ih false (p.setup.below false F)
    have right := ih true (p.setup.below true F)
    rw [wagner, Setup.Overflows, Bool.exists_bool]
    revert left right
    rcases p.wagner (p.setup.below false F) (child false) with _ | l
    · exact fun left _ => .inr (.inl left)
    rcases p.wagner (p.setup.below true F) (child true) with _ | r
    · exact fun _ right => .inr (.inr right)
    rintro ⟨left, nodupL, listL⟩ ⟨right, nodupR, listR⟩
    rw [Option.elim_some, Option.elim_some, merge, atMost]
    generalize pairs_eq : join _ _ l.1 r.1 = pairs
    have nodup : (pairs.map glue).Nodup :=
      pairs_eq ▸ ((nodupL.product nodupR).filter _).map fun z w eq => (glue_eq_iff.1 eq).trans (glue_eq_iff.1 rfl).symm
    have list : (pairs.map glue).toFinset = p.setup.list F (.node target child) := by
      ext z
      simp only [List.mem_toFinset, List.mem_map, glue_eq_iff, exists_eq_right]
      rw [← pairs_eq, join, List.mem_filter, List.mem_product, ← List.mem_toFinset, ← List.mem_toFinset, listL, listR]
      simp only [mem_list, Setup.targetsOf, Targets.node.injEq, funext_iff, Bool.forall_bool, decide_eq_true_eq,
        Scalar.injective.eq_iff, eq_sub_iff_add_eq']
      exact and_comm
    rw [← list, List.toFinset_card_of_nodup nodup, List.length_map]
    split_ifs with short
    · exact ⟨not_or.2 ⟨short.not_gt, not_or.2 ⟨left, right⟩⟩, nodup, rfl⟩
    · exact .inl (not_le.1 short)

/-! ## One level at a time -/

variable (F : p.setup.Table (depth p.ℓ)) (g : ℕ → ℕ → p.setup.Label)

/-- The part of the table below node `u` of height `h`. -/
def tableBelow (h u : ℕ) : p.setup.Table h := Function.uncurry (block (Function.curry F) h u)

theorem below_tableBelow (h u : ℕ) (side : Bool) :
    p.setup.below side (p.tableBelow F (h + 1) u) = p.tableBelow F h (2 * u + side.toNat) :=
  congrArg Function.uncurry (block_comp_leafOf (Function.curry F) h u side)

/-- A height, and the lists of the nodes at that height. -/
abbrev Level : Type := Σ h, Fin (leaves p.ℓ) → Option (p.ShortList h)

/-- The list of node `u` at height `h + 1`, from the lists of its children. -/
def mergeAt (u : ℕ) (l r : Option (p.ShortList h)) : Option (p.ShortList (h + 1)) :=
  l.elim none fun l => r.elim none fun r => p.merge (p.tableBelow F h (2 * u)) (p.tableBelow F h (2 * u + 1)) (g h u) l r

/-- All the merges of one level. -/
def nextLevel (L : p.Level) : p.Level :=
  if _ : L.1 < depth p.ℓ then
    ⟨L.1 + 1, fun u =>
      if lt : 2 * u.val + 1 < leaves p.ℓ then p.mergeAt F g u (L.2 ⟨2 * u, by omega⟩) (L.2 ⟨2 * u + 1, lt⟩) else none⟩
  else L

theorem iterate_nextLevel (le : h ≤ depth p.ℓ) : (p.nextLevel F g)^[h] ⟨0, fun _ => some p.leafList⟩ =
    ⟨h, fun u => if (u + 1) * 2 ^ h ≤ leaves p.ℓ then p.wagner (p.tableBelow F h u) (targetsBelow g h u) else none⟩ := by
  induction h with
  | zero => exact congrArg (Sigma.mk 0) (funext fun u => (ite_eq_left (by have := u.2; omega)).symm)
  | succ h ih =>
    rw [Function.iterate_succ_apply', ih (by omega), nextLevel]
    refine (dite_eq_left le).trans (congrArg (Sigma.mk (h + 1)) (funext fun u => ?_))
    have double : (u.val + 1) * 2 ^ (h + 1) = (2 * u.val + 1 + 1) * 2 ^ h := by ring
    have := Nat.le_mul_of_pos_right (2 * u + 1 + 1) h.two_pow_pos
    dsimp only
    rw [double]
    by_cases inside : (2 * u + 1 + 1) * 2 ^ h ≤ leaves p.ℓ
    · rw [dite_eq_left (by omega), ite_eq_left inside, ite_eq_left inside, ite_eq_left ((Nat.mul_le_mul_right _ (Nat.le_succ _)).trans inside),
        targetsBelow, wagner, below_tableBelow, below_tableBelow]
      rfl
    · have fails {α β : Type} (o : Option α) : o.elim (none : Option β) (fun _ => none) = none := by cases o <;> rfl
      simp only [mergeAt, ite_eq_right inside, Option.elim_none, fails, dite_eq_ite, ite_self]

end Size
end

/-! ## The running time -/

namespace Known
variable {Γ : Type} [Stored Γ] {p : Γ → Size} (hp : Known p) {h u : Γ → ℕ}
include hp

theorem limit : Quick fun a => (p a).limit := hp.k.quick.mulNat hp.m

theorem tableBelow {F : ∀ a, (p a).setup.Table (depth (p a).ℓ)} (hF : Accessible F) (width : Quick fun a => 2 ^ h a)
    (hu : Quick u) : Accessible fun a => (p a).tableBelow (F a) (h a) (u a) :=
  ((hF.same : Accessible fun a => Function.curry (F a)).block hp.k.quick width hu).same

/-- One merge takes time about `m`. -/
theorem merge {F G : ∀ a, (p a).setup.Table (h a)} {target : ∀ a, (p a).setup.Label} {l r : ∀ a, (p a).ShortList (h a)}
    (hh : Quick h) (lt : ∀ a, h a < depth (p a).ℓ) (hF : Accessible F) (hG : Accessible G) (htarget : Quick target)
    (hl : Quick l) (hr : Quick r) :
    Fast (fun a => 2 ^ (p a).ℓ) fun a => (p a).merge (F a) (G a) (target a) (l a) (r a) := by
  have width := (hp.width hh fun a => (lt a).le).quick
  have label {F : ∀ a, (p a).setup.Table (h a)} (hF : Accessible F) :
      Quick fun z : Σ a, (p a).setup.Tuple (h a) => (p z.1).setup.label ((p z.1).setup.restrict (F z.1) z.2) :=
    hp.weaken.label hh.weaken (fun z => lt z.1) (hF.weaken.restrict width.weaken (.ofArray width.weaken .var))
  have pairs := fast_join hl.subtypeVal hr.subtypeVal
    (f := fun a z => Scalar.toNat (target a - (p a).setup.label ((p a).setup.restrict (F a) z)))
    (g := fun a z => Scalar.toNat ((p a).setup.label ((p a).setup.restrict (G a) z)))
    (hp.weaken.sub htarget.weaken (label hF)).toNat (label hG).toNat (fun a => (l a).2) (fun a => (r a).2) hp.limit
  refine (pairs.optionMap (.subtypeMk (.map (φ := fun _ => glue) Fast.var.subtypeVal ?_ fun z => z.2.2))).within
    ((hp.k.within_mul .self).mono fun _ => (mul_comm ..).le)
  exact ((hp.width (hh.addNat (.const 1)) lt).weaken.weaken.comp Fast.self.subtypeVal).array (by unfold glue; fast)

theorem mergeAt {F : ∀ a, (p a).setup.Table (depth (p a).ℓ)} {s : ∀ a, Targets (p a).setup.Label (depth (p a).ℓ)}
    {l r : ∀ a, Option ((p a).ShortList (h a))} (hh : Quick h) (lt : ∀ a, h a < depth (p a).ℓ) (hF : Accessible F)
    (hs : Accessible s) (hu : Quick u) (hl : Quick l) (hr : Quick r) :
    Fast (fun a => 2 ^ (p a).ℓ) fun a => (p a).mergeAt (F a) (Time.lookUp (targetArray (s a))) (u a) (l a) (r a) := by
  have width := (hp.width hh fun a => (lt a).le).quick
  have left := (Fast.const 2).mulNat hu
  refine (fast_of_quick hl).optionElim .none ((fast_of_quick hr.weaken).optionElim .none ?_)
  exact hp.weaken.weaken.merge hh.weaken.weaken (fun _ => lt _) (hp.tableBelow hF width left).weaken.weaken
    (hp.tableBelow hF width (left.addNat (.const 1))).weaken.weaken (hp.lookUp hs.targetArray hh hu).weaken.weaken
    quick_var.weaken .var

theorem nextLevel {F : ∀ a, (p a).setup.Table (depth (p a).ℓ)} {s : ∀ a, Targets (p a).setup.Label (depth (p a).ℓ)}
    {L : ∀ a, (p a).Level} (hF : Accessible F) (hs : Accessible s) (hL : Quick L) :
    Fast (fun a => 2 ^ (p a).ℓ) fun a => (p a).nextLevel (F a) (Time.lookUp (targetArray (s a))) (L a) := by
  have below : Quick fun a : {a // (L a).1 < depth (p a).ℓ} => a.1 := by fast
  refine .dite (.ltNat (fast_of_quick hL.sigmaFst) (fast_of_quick hp.d.quick)) ?_ (fast_of_quick hL.restrict)
  refine .sigmaMk (fast_of_quick (by fast)) ((hp.k.comp below).array ?_)
  refine .dite (.ltNat (by fast) (fast_of_quick (hp.k.comp below).weaken.quick)) ?_ .none
  exact ((hp.comp below).weaken.comp Fast.self.subtypeVal).mergeAt (by fast) (fun z => z.1.1.2)
    ((hF.comp below).weaken.comp Fast.self.subtypeVal) ((hs.comp below).weaken.comp Fast.self.subtypeVal)
    (by fast) (by fast) (by fast)

/-- **Sorting lists all solutions** of a table that has been read, in time about `m`. -/
theorem wagner {F : ∀ a, (p a).setup.Table (depth (p a).ℓ)} {s : ∀ a, Targets (p a).setup.Label (depth (p a).ℓ)}
    (hF : Accessible F) (hs : Accessible s) : Fast (fun a => 2 ^ (p a).ℓ) fun a => (p a).wagner (F a) (s a) := by
  have leafList : Fast (fun a => 2 ^ (p a).ℓ) fun a => (p a).leafList :=
    .subtypeMk (fast_ofFn hp.m ((Few.const 1).array (quick_nthLabel quick_var.weaken)))
  have levels := hp.d.iterate (T := fun a => 2 ^ (p a).ℓ)
    (start := fun a => (⟨0, fun _ => some (p a).leafList⟩ : (p a).Level))
    (fun a => (p a).nextLevel (F a) (Time.lookUp (targetArray (s a))))
    (.sigmaMk (.const 0) (hp.k.array leafList.some.weaken))
    (hp.weaken.nextLevel hF.weaken hs.weaken .var) hp.m fun a h le => by
      rw [(p a).iterate_nextLevel _ _ le]
      exact ⟨(le.trans (depth_le_self _)).trans Nat.lt_two_pow_self.le,
        fun _ => fits_option.2 fun _ _ z _ j => ((p a).nthLabel.symm (z j)).2.le⟩
  have top := (levels.congr fun a => ((p a).iterate_nextLevel _ _ le_rfl).symm).sigmaSnd
  refine (Fast.app _ (fun _ => ⟨0, Nat.two_pow_pos _⟩) top (Fast.const 0).finMk).congr fun a => ?_
  simp [Size.tableBelow, block_root, targetsBelow_targetArray]

end Known
end QuantumMerkle.Time
