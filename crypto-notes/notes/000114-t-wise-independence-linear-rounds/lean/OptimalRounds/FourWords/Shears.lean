import OptimalRounds.FourWords.SlideAndTurn

/-!
# Adding a function of three words to the fourth (Definition 9.2)

Every map in the proof is a product of shears `xᵢ += c φ(x)`. The indices of the words are taken modulo 4, so the
paper's `x₄` is `x 0`.
-/

noncomputable section
namespace OptimalRounds.FourWords
open AESIndependence Equiv
open Subgroup (normalizer)

/-- A block of four words. -/
abbrev Block (F : Type) := Fin 4 → F

variable {F : Type} [Field F] {i j k l : Fin 4} {φ ψ : Block F → F} {H : Subgroup (Perm (Block F))}

/-- The map `xᵢ += c φ(x)`. It is meant for a function `φ` of the other words, and `φ` is shown zero in place of
`xᵢ`. -/
def shear (i : Fin 4) (φ : Block F → F) (c : F) : Perm (Block F) where
  toFun x k := if k = i then x i + c * φ (fun l => if l = i then 0 else x l) else x k
  invFun x k := if k = i then x i - c * φ (fun l => if l = i then 0 else x l) else x k
  left_inv x := by ext k; by_cases hk : k = i <;> simp +contextual [hk]
  right_inv x := by ext k; by_cases hk : k = i <;> simp +contextual [hk]

theorem shear_apply (c : F) (x : Block F) (k : Fin 4) :
    shear i φ c x k = if k = i then x i + c * φ (fun l => if l = i then 0 else x l) else x k := rfl

omit [Field F] in
theorem ext_words {g h : Perm (Block F)} (eq : ∀ x, g x 0 = h x 0 ∧ g x 1 = h x 1 ∧ g x 2 = h x 2 ∧ g x 3 = h x 3) :
    g = h := by
  ext x k
  fin_cases k <;> simp [eq x]

/-- Proves an identity between products of explicit shears, by computing each of the four words on both sides. -/
macro "compute_words" : tactic =>
  `(tactic| (refine ext_words fun x => ?_; simp [shear_apply, Perm.mul_apply, -Perm.coe_mul] <;> grind))

@[simp] theorem shear_zero : shear i φ 0 = 1 := by ext; simp +contextual [shear_apply]

theorem shear_mul_shear (a b : F) : shear i φ a * shear i ψ b = shear i (fun x => a * φ x + b * ψ x) 1 := by
  ext x k
  by_cases hk : k = i <;> simp +contextual [shear_apply, hk]
  ring

theorem shear_add (a b : F) : shear i φ (a + b) = shear i φ a * shear i φ b := by
  rw [shear_mul_shear]
  ext
  simp [shear_apply, add_mul]

theorem shear_neg (c : F) : shear i φ (-c) = (shear i φ c)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← shear_add, neg_add_cancel, shear_zero])

/-- The random step that adds a uniform multiple of `φ` to the word `i`: the paper's transvection group `Tvᵢ(φ)`. -/
def Tv (i : Fin 4) (φ : Block F → F) : Subgroup (Perm (Block F)) where
  carrier := Set.range (shear i φ)
  one_mem' := ⟨0, shear_zero⟩
  mul_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨_, shear_add a b⟩
  inv_mem' := by rintro _ ⟨c, rfl⟩; exact ⟨_, shear_neg c⟩

theorem mem_Tv (g : Perm (Block F)) : g ∈ Tv i φ ↔ ∃ c, shear i φ c = g := Iff.rfl

theorem shear_mem (c : F) : shear i φ c ∈ Tv i φ := ⟨c, rfl⟩

theorem Tv_le_iff : Tv i φ ≤ H ↔ ∀ c, shear i φ c ∈ H := Set.range_subset_iff

theorem commuting_Tv (h : ∀ a b, shear j ψ b * shear i φ a = shear i φ a * shear j ψ b) :
    Commuting (Tv i φ) (Tv j ψ) :=
  Tv_le_iff.2 fun a => by rintro _ ⟨b, rfl⟩; exact h a b

/-- Steps with the same target commute. -/
theorem commuting_same_target : Commuting (Tv i φ) (Tv i ψ) :=
  commuting_Tv fun a b => by simp only [shear_mul_shear, add_comm]

/-- A group that contains `a` and `b` contains their commutator `c`. -/
theorem mem_of_commutator {a b c : Perm (Block F)} (ha : a ∈ H) (hb : b ∈ H) (h : a * b = b * a * c) : c ∈ H :=
  (H.mul_mem_cancel_left (H.mul_mem hb ha)).1 (h ▸ H.mul_mem ha hb)

/-- If turning by `c` makes the slide along `φ` also add `c` times as much along `ψ`, then two slopes span the plane. -/
theorem spans_Tv {turn : F → Perm (Block F)}
    (slope : ∀ a c, shear i φ a * turn c = turn c * shear i φ a * shear j ψ (c * a)) :
    Spans turn (Tv i φ) (Tv i φ ⊔ Tv j ψ) := by
  have line_le (c : F) : after (turn c) (Tv i φ) ≤ Tv i φ ⊔ Tv j ψ := after_le_iff.2 <| by
    rintro _ ⟨a, rfl⟩
    simpa [mul_assoc, slope] using Subgroup.mul_mem_sup (shear_mem (i := i) (φ := φ) a) (shear_mem (c * a))
  have on_line (a c : F) : shear i φ a * shear j ψ (c * a) ∈ after (turn c) (Tv i φ) := by
    rw [mem_after, ← mul_assoc, ← slope, mul_inv_cancel_right]
    exact shear_mem a
  refine fun c c' ne => le_antisymm (sup_le (line_le c) (line_le c')) ?_
  set both := after (turn c) (Tv i φ) ⊔ after (turn c') (Tv i φ)
  have side (b : F) : shear j ψ b ∈ both := by
    obtain ⟨a, ha⟩ : ∃ a, c' * a = c * a + b := ⟨b / (c' - c), by grind⟩
    refine (both.mul_mem_cancel_left (Subgroup.mem_sup_left (on_line a c))).1 ?_
    rw [mul_assoc, ← shear_add, ← ha]
    exact Subgroup.mem_sup_right (on_line a c')
  exact sup_le (Tv_le_iff.2 fun a => (both.mul_mem_cancel_right (side _)).1 (Subgroup.mem_sup_left (on_line a c)))
    (Tv_le_iff.2 side)

/-! ## Linear steps -/

variable (F) in
/-- The step that adds a uniform multiple of the word `j` to the word `i`. It is a root subgroup of `SL₄(F)`. -/
abbrev root (i j : Fin 4) : Subgroup (Perm (Block F)) := Tv i (· j)

@[simp] theorem root_self : root F i i = ⊥ :=
  le_bot_iff.1 (Tv_le_iff.2 fun c => Subgroup.mem_bot.2 (by ext; simp +contextual [shear_apply]))

theorem commuting_roots (hil : i ≠ l) (hjk : j ≠ k) : Commuting (root F i j) (root F k l) :=
  commuting_Tv fun a b => by
    ext x m
    simp only [Perm.mul_apply, shear_apply]
    grind

/-- The slide `xᵢ += a xⱼ` and the turn `xⱼ += c xₖ`. -/
theorem root_slope (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (a c : F) :
    shear i (· j) a * shear j (· k) c = shear j (· k) c * shear i (· j) a * shear i (· k) (c * a) := by
  ext x m
  simp only [Perm.mul_apply, shear_apply, hij, hij.symm, hjk.symm, hik.symm, ite_true, ite_false]
  grind

theorem root_le_trans (h : root F i j ≤ H) (h' : root F j k ≤ H) : root F i k ≤ H := by
  obtain rfl | hij := eq_or_ne i j
  · exact h'
  obtain rfl | hjk := eq_or_ne j k
  · exact h
  obtain rfl | hik := eq_or_ne i k
  · simp
  exact Tv_le_iff.2 fun c =>
    mul_one c ▸ mem_of_commutator (h (shear_mem 1)) (h' (shear_mem c)) (root_slope hij hjk hik 1 c)

variable (F) in
/-- The group that adds multiples of the words in `J` to the words in `I`. -/
def adding (I J : Finset (Fin 4)) : Subgroup (Perm (Block F)) := ⨆ i ∈ I, ⨆ j ∈ J, root F i j

variable {I J : Finset (Fin 4)}

theorem adding_le_iff : adding F I J ≤ H ↔ ∀ i ∈ I, ∀ j ∈ J, root F i j ≤ H := by simp only [adding, iSup_le_iff]

theorem root_le_adding (i j : Fin 4) (hi : i ∈ I := by decide) (hj : j ∈ J := by decide) : root F i j ≤ adding F I J :=
  adding_le_iff.1 le_rfl i hi j hj

theorem adding_abelian (apart : ∀ i ∈ I, ∀ j ∈ J, i ≠ j := by decide) : Commuting (adding F I J) (adding F I J) :=
  adding_le_iff.2 fun i hi j hj => Commuting.symm <| adding_le_iff.2 fun k hk l hl =>
    commuting_roots (apart k hk j hj) (apart i hi l hl).symm

/-- A step that moves one source word by another, or one target word by another, normalises the group. -/
theorem root_normalizes_adding (k l : Fin 4) (inside : k ∈ J ∧ l ∈ J ∨ k ∈ I ∧ l ∈ I := by decide)
    (apart : ∀ i ∈ I, ∀ j ∈ J, i ≠ j := by decide) : root F k l ≤ normalizer (adding F I J) := by
  obtain rfl | hkl := eq_or_ne k l
  · simp
  refine le_normalizer_of_after ?_
  rintro _ ⟨c, rfl⟩
  rw [after_eq_map, Subgroup.map_le_iff_le_comap, adding_le_iff]
  refine fun i hi j hj => Tv_le_iff.2 fun a => ?_
  have mem {i j} (hi : i ∈ I) (hj : j ∈ J) (a : F) := root_le_adding i j hi hj (shear_mem a)
  suffices ∃ g ∈ adding F I J, shear i (· j) a * shear k (· l) c = shear k (· l) c * shear i (· j) a * g by
    obtain ⟨g, hg, eq⟩ := this
    simpa [mul_assoc, eq] using mul_mem (mem hi hj a) hg
  have hij := apart i hi j hj
  obtain rfl | hjk := eq_or_ne j k
  · have hl : l ∈ J := by grind
    exact ⟨_, mem hi hl _, root_slope hij hkl (apart i hi l hl) a c⟩
  obtain rfl | hil := eq_or_ne i l
  · have hk : k ∈ I := by grind
    exact ⟨_, inv_mem (mem hk hj _), eq_mul_inv_of_mul_eq (root_slope hkl hij hjk.symm c a).symm⟩
  exact ⟨1, one_mem _, (commuting_roots hil hjk (shear_mem a) _ (shear_mem c)).symm⟩

variable (F) in
/-- The group that all linear steps generate, which is `SL₄(F)`. -/
abbrev SL : Subgroup (Perm (Block F)) := adding F .univ .univ

theorem root_le_SL (i j : Fin 4) : root F i j ≤ SL F := root_le_adding i j (Finset.mem_univ i) (Finset.mem_univ j)

/-- **Lemma 8.8(a).** Four steps that go round all the words generate `SL₄(F)`. -/
theorem SL_le_of_cycle (hij : root F i j ≤ H) (hjk : root F j k ≤ H) (hkl : root F k l ≤ H) (hli : root F l i ≤ H)
    (all : ∀ m, m = i ∨ m = j ∨ m = k ∨ m = l := by decide) : SL F ≤ H := by
  refine adding_le_iff.2 fun m _ m' _ => root_le_trans (j := i) ?_ ?_
  · obtain rfl | rfl | rfl | rfl := all m
    exacts [by simp, root_le_trans hjk (root_le_trans hkl hli), root_le_trans hkl hli, hli]
  · obtain rfl | rfl | rfl | rfl := all m'
    exacts [by simp, hij, root_le_trans hij hjk, root_le_trans hij (root_le_trans hjk hkl)]

/-- A shear by an additive function sends a uniform key to a uniform key. -/
theorem Tv_normalizes_translations (additive : ∀ x y, φ (x + y) = φ x + φ y) :
    Tv i φ ≤ normalizer (translations (Block F)) :=
  Tv_le_iff.2 fun c => linear_normalizes ⟨shear i φ c, fun x y => funext fun k => by
    have : (fun l => if l = i then 0 else x l + y l) =
        (fun l => if l = i then 0 else x l) + fun l => if l = i then 0 else y l := by
      ext l
      by_cases hl : l = i <;> simp [hl]
    change shear i φ c (x + y) k = shear i φ c x k + shear i φ c y k
    simp only [shear_apply, Pi.add_apply, this, additive]
    split_ifs <;> ring⟩

theorem adding_normalizes_translations : adding F I J ≤ normalizer (translations (Block F)) :=
  adding_le_iff.2 fun _ _ _ _ => Tv_normalizes_translations fun _ _ => rfl

/-! ## Permuting the words -/

variable (F) in
/-- The map that moves the word in position `i` to position `σ i`. -/
def permuteWords (σ : Perm (Fin 4)) : Perm (Block F) := σ.arrowCongr (.refl F)

omit [Field F] in
@[simp] theorem permuteWords_apply (σ : Perm (Fin 4)) (x : Block F) (i : Fin 4) :
    permuteWords F σ x i = x (σ.symm i) := rfl

theorem permuteWords_mul_shear (σ : Perm (Fin 4)) (c : F) :
    permuteWords F σ * shear i φ c = shear (σ i) (fun x => φ fun l => x (σ l)) c * permuteWords F σ := by
  ext x k
  simp [shear_apply, symm_apply_eq]

/-- Three additions exchange two words. -/
theorem permuteWords_mem_SL [CharP F 2] (σ : Perm (Fin 4)) : permuteWords F σ ∈ SL F := by
  induction σ using Perm.swap_induction_on with
  | one => exact one_mem _
  | swap_mul σ i j hij ih =>
    have exchange : permuteWords F (swap i j) = shear i (· j) 1 * shear j (· i) 1 * shear i (· j) 1 := by
      ext x k
      simp only [permuteWords_apply, symm_swap, swap_apply_def, Perm.mul_apply, shear_apply, hij, hij.symm, ite_true,
        ite_false]
      grind
    have step (i j : Fin 4) := root_le_SL i j (shear_mem (1 : F))
    exact mul_mem (a := permuteWords F (swap i j)) (exchange ▸ mul_mem (mul_mem (step i j) (step j i)) (step i j)) ih

end OptimalRounds.FourWords
