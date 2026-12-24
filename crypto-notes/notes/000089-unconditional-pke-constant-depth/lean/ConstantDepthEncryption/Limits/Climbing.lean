import ConstantDepthEncryption.NoErrors.Circuits

/-!
# Climbing the key tree (Section 10)

A few children determine a node, and their values fit in a lookup table. So Eve can interpolate her way up from the leaves, at the
price of two layers for each level. The climb to any one node reads few leaves, so she can also replace it by one large table.
-/

noncomputable section

namespace ConstantDepthEncryption

open Complexity Finset

variable {F X Y : Type} [Field F] [Bits X] {l : Level F} {L : List (Level F)} {m k δ : ℕ} {β : ℝ}

/-! ## What few leaves determine -/

/-- Some `k` leaves determine the quantity `f` of a key tree and its root. -/
def FewLeavesDetermine (L : List (Level F)) (k : ℕ) (f : F → KeyTree L → Y) : Prop :=
  ∃ S : Finset (Leaf L), #S ≤ k ∧ ∀ a a' T T', (∀ w ∈ S, leaves L a T w = leaves L a' T' w) → f a T = f a' T'

theorem Fits.exists_children (fits : Fits (l :: L) m β) : ∃ S : Finset l.points, #S = l.length :=
  (exists_subset_card_eq (s := univ) (fits.root.lt_points.le.trans_eq Nat.card_eq_fintype_card)).imp fun _ h => h.2

/-- The value and the mask of a node are determined by the leaves that determine a few of its children. -/
theorem FewLeavesDetermine.parent (child : FewLeavesDetermine L k fun a _ => a) (fits : Fits (l :: L) m β) (short : l.length ≤ δ)
    (f : F → l.Mask → Y) : FewLeavesDetermine (l :: L) (k * δ) fun a T => f a T.1 := by
  obtain ⟨S, few, determines⟩ := child
  obtain ⟨children, enough⟩ := fits.exists_children
  refine ⟨children ×ˢ S, by rw [card_product, enough, mul_comm]; exact Nat.mul_le_mul few short, fun a a' T T' same => ?_⟩
  have := l.eq_of_agree (a := a) (a' := a') (τ := T.1) (τ' := T'.1) enough.ge fun x hx =>
    determines _ _ (T.2 x) (T'.2 x) fun w hw => same (x, w) (mem_product.2 ⟨hx, hw⟩)
  exact congrArg₂ f this.1 this.2

theorem root_determined (fits : Fits L m β) [Fintype F] (short : ∀ l ∈ L, l.length ≤ δ) :
    FewLeavesDetermine L (δ ^ L.length) fun a _ => a := by
  induction L with
  | nil => exact ⟨{()}, le_rfl, fun _ _ _ _ same => same () (mem_singleton_self _)⟩
  | cons l L ih =>
    obtain ⟨here, below⟩ := List.forall_mem_cons.1 short
    exact (ih fits.tail below).parent fits here fun a _ => a

variable [Fintype F]

theorem bit_determined (fits : Fits L m β) (short : ∀ l ∈ L, l.length ≤ δ) (j : Idx (KeyTree L)) :
    FewLeavesDetermine L (δ ^ L.length) fun _ T => bit j T := by
  classical
  induction L with
  | nil => exact Empty.elim j
  | cons l L ih =>
    obtain ⟨here, below⟩ := List.forall_mem_cons.1 short
    rcases j with j | ⟨x, j⟩
    · exact (root_determined fits.tail below).parent fits here fun _ τ => bit j τ
    · obtain ⟨S, few, determines⟩ := ih fits.tail below j
      exact ⟨S.image (x, ·), card_image_le.trans (few.trans (Nat.le_mul_of_pos_right _ (l.length_pos.trans_le here))),
        fun a a' T T' same => determines _ _ (T.2 x) (T'.2 x) fun w hw => same (x, w) (mem_image_of_mem _ hw)⟩

/-! ## The two circuits -/

/-- Eve writes the value of a node as its indicator vector. -/
local instance : Bits F := indicatorBits F

local instance : Faithful F := faithful_indicator F

/-- A function of the values of a few nodes is a lookup table. -/
theorem lookup_values {ι : Type} {S : Finset ι} {w d : ℕ} {values : X → S → F} {P : X → Prop} (h : ShallowMap w d values)
    (few : Nat.card F ^ #S ≤ w) (determined : P.FactorsThrough values) : Shallow w (d + 2) P := by
  refine h.lookup (by simpa [Nat.card_fun] using few) (le_trans ?_ few) determined
  rw [len_fun, Fintype.card_coe, mul_comm]
  exact Nat.mul_le_pow (Finite.one_lt_card (α := F)).ne' _

/-- A leaf has the value `c` if the public key confirms some claim that it has. -/
theorem leaves_shallow (fits : Fits L m β) : ShallowMap m 1 fun keys : KeyPair (errorFreeScheme L m) => leaves L 1 keys.sk := by
  refine .pi fun w (c : F) => (Shallow.any (ι := {u // leafOf L u = w ∧ claimed L 1 u = c})
    ((Finite.card_subtype_le _).trans fits.paths) fun u =>
      .wire (fun keys : KeyPair (errorFreeScheme L m) => keys.pk u.1) fun j => .inl ⟨⟨u.1, j⟩, rfl⟩).congr ?_
  rintro ⟨pk, T, generated⟩
  obtain ⟨T, -, ⟨⟩⟩ := Law.mem_support_map.1 generated
  refine (bit_indicator c _).trans ?_
  simp only [publicKey, truthValues, decide_eq_true_eq]
  constructor
  · obtain ⟨u, selected, rfl⟩ := exists_selects L T w
    exact fun value => ⟨⟨u, rfl, (selected.claimed_eq 1).trans value⟩, selected.claimed_eq 1⟩
  · rintro ⟨⟨u, rfl, rfl⟩, confirmed⟩
    exact confirmed.symm

/-- A bound on the gates that Eve spends on one node. -/
def nodeCost (m : ℕ) : ℕ := 2 * m * (m + 1) ^ 3

/-- Two layers take Eve from the children to the node. -/
theorem exists_interpolation (fits : Fits (l :: L) m β) : ∃ interpolate : (l.points → F) → F × l.Mask,
    HasCircuit .andOr interpolate (nodeCost m) 2 ∧ ∀ a τ, interpolate (l.child a τ) = (a, τ) := by
  obtain ⟨S, enough⟩ := fits.exists_children
  let evaluate (node : F × l.Mask) (x : S) : F := l.child node.1 node.2 x
  have injective : evaluate.Injective := fun _ _ same =>
    Prod.ext_iff.2 (l.eq_of_agree enough.ge fun x hx => congrFun same ⟨x, hx⟩)
  have table : ShallowMap m 2 fun values : l.points → F => evaluate.invFun fun x => values x := fun _ =>
    lookup_values (d := 0) (values := fun (values : l.points → F) (x : S) => values x) .wiring
      (enough ▸ fits.polynomials l List.mem_cons_self) fun _ _ same => by simp only [same]
  refine ⟨_, (table.inAC0 (by have := fits.height_le; omega) two_pos).hasCircuit.mono (Nat.mul_le_mul_right _ ?_) le_rfl,
    fun a τ => Function.leftInverse_invFun injective (a, τ)⟩
  rw [len_prod, two_mul]
  exact Nat.add_le_add fits.field fits.masks

/-- From circuits for the leaves, the climb makes a circuit for the whole tree and its root. -/
theorem climb (fits : Fits L m β) {a : X → F} {T : X → KeyTree L}
    (leaf : ∀ w, HasCircuit .andOr (fun x => leaves L (a x) (T x) w) (nodeCost m) 1) :
    HasCircuit .andOr (fun x => (a x, T x)) ((guesses L + Nat.card (Path L)) * nodeCost m) (2 * L.length + 1) := by
  induction L generalizing a with
  | nil => exact ((leaf ()).prodMk (.wiring (f := fun _ => ()) (s := 0))).mono (by simp [guesses]) le_rfl
  | cons l L ih =>
    obtain ⟨interpolate, table, correct⟩ := exists_interpolation fits
    -- Eve climbs to all the children side by side, and then interpolates their values.
    have subtrees := HasCircuit.pi (f := fun x y => (l.child (a x) (T x).1 y, (T x).2 y)) fun y =>
      ih fits.tail fun w => leaf (y, w)
    have top := (table.comp_wiring fun (z : l.points → F × KeyTree L) y => (z y).1).prodMk
      (.wiring (f := fun z y => (z y).2) (s := 0))
    have reorder : HasCircuit .andOr (fun z : (F × l.Mask) × (l.points → KeyTree L) => (z.1.1, z.1.2, z.2)) 0 0 := .wiring
    refine ((reorder.comp (top.comp subtrees)).congr fun x => by simp only [correct]).mono ?_ (by simp; omega)
    refine le_trans (Nat.le_mul_of_pos_left _ (Nat.card_pos (α := l.Mask))) (le_of_eq ?_)
    rw [guesses, Nat.card_prod, Nat.card_prod]
    ring

/-- **Proposition 4.1 (a), for one prime.** The climb has polynomial size, and two layers for each level. -/
theorem climbing_attack (fits : Fits L m β) : KeyRecovered (errorFreeScheme L m) (2 * m * nodeCost m) (2 * L.length + 1) := by
  have two : 2 ≤ m := by have := fits.height_le; omega
  have tree := climb fits fun w => (((leaves_shallow fits).apply w).inAC0 two one_pos).hasCircuit.mono
    (Nat.mul_le_mul (fits.field.trans (by omega)) (Nat.pow_le_pow_right m.succ_pos (by omega))) le_rfl
  exact keyRecovered_iff.2 <| ((HasCircuit.wiring (f := Prod.snd) (s := 0) (d := 0)).comp tree).mono
    (Nat.mul_le_mul_right _ (by have := fits.guesses_lt; have := fits.paths; omega)) le_rfl

/-- **Proposition 4.1 (b), for one prime.** Each bit of the secret key is one lookup table in the values of `δ ^ L.length`
leaves. -/
theorem table_attack (fits : Fits L m β) (short : ∀ l ∈ L, l.length ≤ δ) (few : δ ^ L.length ≤ k) (pos : 0 < k) :
    KeyRecovered (errorFreeScheme L m) (m * (m ^ k + 1) ^ 4) 3 := by
  have := fits.height_le
  have wide : m ≤ m ^ k := Nat.le_self_pow pos.ne' m
  have table : ShallowMap (m ^ k) 3 (KeyPair.sk (E := errorFreeScheme L m)) := fun j => by
    obtain ⟨S, small, determines⟩ := bit_determined fits short j
    exact lookup_values (.pi fun w : S => ((leaves_shallow fits).mono wide le_rfl).apply w)
      (pow_le_pow fits.field (by omega) (small.trans few)) fun keys keys' same =>
        congrArg (· = 1) (determines 1 1 keys.sk keys'.sk fun w hw => congrFun same ⟨w, hw⟩)
  exact keyRecovered_iff.2 <| (table.inAC0 (by omega) three_pos).hasCircuit.mono
    (Nat.mul_le_mul_right _ ((len_keyTree_le L).trans fits.guesses_lt.le)) le_rfl

end ConstantDepthEncryption
