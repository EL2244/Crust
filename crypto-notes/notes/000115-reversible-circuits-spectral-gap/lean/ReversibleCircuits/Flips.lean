import ReversibleCircuits.Line
import ReversibleCircuits.FirstBit
import Shared.Probability.Concentration.WithoutReplacement
/-!
# Controlled flips on a circle (Section 3)

Every gate on three adjacent wires is a product of a bounded number of flips at those wires. So the flips move every bias that
the gates on a line remove, and the walk of Feng and Ippoliti has a gap of order `1 / n`.
-/
noncomputable section
namespace ReversibleCircuits
open Equiv Function Finset Matrix

variable {n t : ℕ}

/-! ## Short products -/

/-- In a finite group, every element is a product of a bounded number `K` of generators, so it is at most `K` times as long as
the longest of them, by any measure of length. -/
theorem exists_bound_of_closure {G : Type} [Group G] [Finite G] {S : Set G} (generates : Subgroup.closure S = ⊤) :
    ∃ K : ℕ, ∀ (ℓ : G → ℝ) (B : ℝ), 0 ≤ B → ℓ 1 = 0 → (∀ g h, ℓ (g * h) ≤ ℓ g + ℓ h) → (∀ g, ℓ g⁻¹ = ℓ g) →
      (∀ s ∈ S, ℓ s ≤ B) → ∀ g, ℓ g ≤ K * B := by
  have each (g : G) : ∃ k : ℕ, ∀ (ℓ : G → ℝ) (B : ℝ), ℓ 1 = 0 → (∀ g h, ℓ (g * h) ≤ ℓ g + ℓ h) → (∀ g, ℓ g⁻¹ = ℓ g) →
      (∀ s ∈ S, ℓ s ≤ B) → ℓ g ≤ k * B := by
    have mem : g ∈ Subgroup.closure S := generates ▸ Subgroup.mem_top g
    induction mem using Subgroup.closure_induction with
    | mem s hs => exact ⟨1, fun ℓ B _ _ _ short => by simpa using short s hs⟩
    | one => exact ⟨0, fun ℓ B one _ _ _ => by simp [one]⟩
    | mul g h _ _ hg hh =>
      obtain ⟨⟨k, hk⟩, l, hl⟩ := And.intro hg hh
      refine ⟨k + l, fun ℓ B one mul inv short => ?_⟩
      push_cast
      linarith [mul g h, hk ℓ B one mul inv short, hl ℓ B one mul inv short]
    | inv g _ hg => exact hg.imp fun k hk ℓ B one mul inv short => (inv g).trans_le (hk ℓ B one mul inv short)
  choose k hk using each
  obtain ⟨K, hK⟩ := Finite.exists_le k
  exact ⟨K, fun ℓ B nonneg one mul inv short g =>
    (hk g ℓ B one mul inv short).trans (mul_le_mul_of_nonneg_right (mod_cast hK g) nonneg)⟩

/-- Of three wires in a row, `j` is next to `k`. -/
abbrev NextTo (k j : Fin 3) : Prop := j.val + 1 = k ∨ k.val + 1 = j

/-- `σ` adds to one of three wires in a row a function of the wires next to it. -/
def IsLocal (σ : Perm (Str 3)) : Prop :=
  ∃ (k : Fin 3) (g : Str 3 → ZMod 2), DependsOn g {j | NextTo k j} ∧ ∀ x, σ x = x + Pi.single k (g x)

theorem canAdd_of_nextTo (k : Fin 3) {g : Str 3 → ZMod 2} (h : DependsOn g {j | NextTo k j}) :
    CanAdd (.closure {σ | IsLocal σ}) k g := by
  have ignores : Ignores g k := h.mono fun j (hj : NextTo k j) (e : j = k) => by omega
  exact ⟨Involutive.toPerm (fun x => x + Pi.single k (g x)) fun x => by
      simp only [ignores.add_single, add_assoc, ZModModule.add_self, add_zero],
    Subgroup.subset_closure ⟨k, g, h, fun _ => rfl⟩, fun _ => rfl⟩

/-- NOT gates, CNOT gates between neighbours and the Toffoli gate on the middle wire generate all the gates. -/
theorem closure_isLocal : Subgroup.closure {σ | IsLocal σ} = ⊤ := by
  set K := Subgroup.closure {σ | IsLocal σ}
  have near {u v : Fin 3} (h : NextTo u v) : CanAdd K u (· v) := canAdd_of_nextTo u fun _ _ same => same v h
  have affine : HasAffineGates K := by
    refine ⟨fun u => canAdd_of_nextTo u fun _ _ _ => rfl, fun u v ne => ?_⟩
    rcases (by decide : ∀ u v : Fin 3, v ≠ u → NextTo u v ∨ NextTo u 1 ∧ NextTo 1 v) u v ne with h | h
    exacts [near h, (near h.1).trans (near h.2) (ignores_bit ne)]
  have middle (p : Str 3) : Equiv.swap p (p + Pi.single 1 1) ∈ K := by
    obtain ⟨π, mem, hπ⟩ := canAdd_of_nextTo 1 (g := fun x => if x 0 = p 0 ∧ x 2 = p 2 then 1 else 0) fun x y same => by
      simp only [same 0 (by decide), same 2 (by decide)]
    convert mem using 1
    refine Equiv.ext fun x => (Eq.trans ?_ (hπ x).symm)
    clear hπ
    revert p x
    decide
  have edge (k : Fin 3) (c : ZMod 2) (p : Str 3) : Equiv.swap p (p + Pi.single k c) ∈ K := by
    rcases bit_cases c with rfl | rfl
    · rw [Pi.single_zero, add_zero, swap_self]
      exact K.one_mem
    have moves := affine.relabel_mem (Equiv.swap 1 k)
    have := K.mul_mem (K.mul_mem moves (middle ((relabel (Equiv.swap 1 k))⁻¹ p))) (K.inv_mem moves)
    rw [← swap_apply_apply] at this
    convert this using 2
    · simp
    · clear this moves
      revert k p
      decide
  have all (p q : Str 3) : Equiv.swap p q ∈ K := by
    have := sum_induction (s := univ) (fun u => Pi.single u ((q - p) u)) (fun d : Str 3 => ∀ p, Equiv.swap p (p + d) ∈ K)
      (fun d e hd he p => add_assoc p d e ▸ SubmonoidClass.swap_mem_trans K (hd p) (he _))
      (fun p => by rw [add_zero, swap_self]; exact K.one_mem) (fun u _ => edge u _) p
    rwa [univ_sum_single, add_sub_cancel] at this
  rw [eq_top_iff, ← Perm.closure_isSwap, Subgroup.closure_le]
  rintro _ ⟨p, q, -, rfl⟩
  exact all p q

/-! ## The flips -/

/-- The four flips at a wire add to it any function of its two neighbours. -/
theorem moved_le_sum_flipAt (f : Tuple (n + 3) t → ℝ) (u : Fin (n + 3)) (g : ZMod 2 → ZMod 2 → ZMod 2) :
    moved f (gate (around u) (controlledFlip g)) ≤ ∑ p, moved f (flipAt u p) := by
  let ρ := (gateHom (around u)).comp controlledFlipHom
  let ℓ (g : ZMod 2 → ZMod 2 → ZMod 2) := moved f (ρ (.ofAdd g))
  have zero : ℓ 0 = 0 := by simp [ℓ, moved_one]
  have split : g = ∑ p : ZMod 2 × ZMod 2, fun a b => if (a, b) = p then g p.1 p.2 else 0 := by
    ext a b
    simp [Finset.sum_apply]
  change ℓ g ≤ _
  rw [split]
  refine (le_sum_of_subadditive ℓ zero.le (fun g g' => ?_) _ _).trans (sum_le_sum fun p _ => ?_)
  · simpa only [ℓ, ofAdd_add, map_mul] using moved_mul_le f _ _
  · rcases bit_cases (g p.1 p.2) with e | e <;> rw [e]
    · simp only [ite_self]
      exact zero.trans_le (moved_nonneg ..)
    · rfl

theorem moved_le_of_isLocal (f : Tuple (n + 3) t → ℝ) (l : Fin (n + 3 - 2)) {σ : Perm (Str 3)} (h : IsLocal σ) :
    moved f (gate (adjacent l) σ) ≤ ∑ k, ∑ p, moved f (flipAt (adjacent l k) p) := by
  obtain ⟨k, g, reads, adds⟩ := h
  have succ {j k : Fin 3} (e : j.val + 1 = k) : adjacent l j + 1 = adjacent l k := by
    refine Fin.ext ?_
    rw [Fin.val_add_one_of_lt (by simp only [Fin.lt_def, adjacent_val, Fin.val_last]; omega), adjacent_val, adjacent_val]
    omega
  have same : gate (adjacent l) σ =
      gate (around (adjacent l k)) (controlledFlip fun a b => g fun j => if j.val + 1 = k then a else b) := by
    refine Equiv.ext fun x => ?_
    have value : g (x ∘ adjacent l) = g fun j => if j.val + 1 = k then x (adjacent l k - 1) else x (adjacent l k + 1) := by
      refine reads fun j (hj : NextTo k j) => ?_
      split_ifs with e
      · rw [← succ e, add_sub_cancel_right]; rfl
      · rw [succ (hj.resolve_left e)]; rfl
    rw [gate_controlledFlip]
    refine gate_eq_iff.2 ⟨funext fun j => ?_, fun u hu => ?_⟩
    · rw [adds, value]
      change _ = x _ + Pi.single (M := fun _ => ZMod 2) (adjacent l k) _ (adjacent l j)
      simp only [Pi.add_apply, Pi.single_apply, (adjacent l).injective.eq_iff]
      rfl
    · exact (add_eq_left.2 (Pi.single_eq_of_ne (fun e => hu (mem_wires.2 ⟨k, e.symm⟩)) _)).symm
  rw [same]
  exact (moved_le_sum_flipAt f _ _).trans (single_le_sum (f := fun k => ∑ p, moved f (flipAt (adjacent l k) p))
    (fun _ _ => sum_nonneg fun _ _ => moved_nonneg ..) (mem_univ k))

/-- **The lower bound on the gap for controlled flips.** -/
theorem exists_dotProduct_neighbourFlip_le : ∃ c : ℝ, 0 < c ∧ ∀ n t, 14 ≤ n + 3 → t + 2 ≤ 2 ^ (n + 3) → ∀ f, IsBias f →
    f ⬝ᵥ transition (neighbourFlip n) t *ᵥ f ≤ (1 - c / (n + 3)) * f ⬝ᵥ f := by
  obtain ⟨K, hK⟩ := exists_bound_of_closure closure_isLocal
  refine ⟨1 / 10 ^ 4 / (144 * (K + 1) ^ 2), by positivity, fun n t hn ht f hf => ?_⟩
  let D (u : Fin (n + 3)) := ∑ p, moved f (flipAt u p) ^ 2
  have D_nonneg (u) : 0 ≤ D u := sum_nonneg fun _ _ => sq_nonneg _
  have each (l : Fin (n + 3 - 2)) : loss (brick l) f ^ 2 ≤ 6 * (K + 1) ^ 2 * ∑ k, D (adjacent l k) := by
    let B := ∑ k, ∑ p, moved f (flipAt (adjacent l k) p)
    have nonneg : 0 ≤ B := sum_nonneg fun _ _ => sum_nonneg fun _ _ => moved_nonneg ..
    have squared : B ^ 2 ≤ 12 * ∑ k, D (adjacent l k) := by
      refine sq_sum_le_card_mul_sum_sq.trans ?_
      grw [sum_le_sum fun k _ => sq_sum_le_card_mul_sum_sq, ← mul_sum]
      simp only [card_univ, Fintype.card_prod, ZMod.card, Fintype.card_fin, D]
      push_cast
      linarith
    refine (sq_loss_le_of_moved (B := (K + 1) * B) ?_).trans ?_
    · rw [brick, ← range_gateHom]
      rintro _ ⟨σ, rfl⟩
      have := hK (fun σ => moved f (gateHom (adjacent l) σ)) B nonneg (by simp [moved_one])
        (fun _ _ => by simpa using moved_mul_le f _ _) (fun _ => by simp [moved_inv])
        (fun _ h => moved_le_of_isLocal f l h) σ
      linarith
    · rw [mul_pow]
      linarith [mul_le_mul_of_nonneg_left squared (sq_nonneg (K + 1 : ℝ))]
  have thrice : ∑ l : Fin (n + 3 - 2), ∑ k, D (adjacent l k) ≤ 3 * ∑ u, D u := by
    rw [sum_comm]
    refine (sum_le_card_nsmul _ _ (∑ u, D u) fun k _ => ?_).trans_eq (by simp)
    rw [← sum_image (g := fun l => adjacent l k) fun l _ l' _ e => by simpa [Fin.ext_iff, adjacent_val] using e]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun u _ _ => D_nonneg u
  have total : ∑ u, D u = 8 * (n + 3) * (f ⬝ᵥ f - f ⬝ᵥ transition (neighbourFlip n) t *ᵥ f) := by
    rw [dotProduct_sub_transition, neighbourFlip, ex_law, ex_unif, Fintype.sum_prod_type]
    simp only [Fintype.card_prod, ZMod.card, Fintype.card_fin, D]
    push_cast
    field_simp
    ring
  have lower := (le_sum_loss_brick hn ht hf).trans (sum_le_sum fun l _ => each l)
  rw [← mul_sum, ← dotProduct_self_eq_l2Norm_sq] at lower
  replace lower := lower.trans (mul_le_mul_of_nonneg_left thrice (by positivity))
  rw [total] at lower
  rw [sub_mul, one_mul, le_sub_comm, div_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

theorem flipAt_inv (u : Fin (n + 3)) (p : ZMod 2 × ZMod 2) : (flipAt u p)⁻¹ = flipAt u p := by
  refine inv_eq_of_mul_eq_one_right ?_
  exact (((gateHom (around u)).comp controlledFlipHom).map_mul (.ofAdd _) (.ofAdd _)).symm.trans
    (by rw [← ofAdd_add, ZModModule.add_self, ofAdd_zero, map_one])

/-- Of the `4 (n + 3)` flips, just one changes a given bit of a given string. -/
theorem ex_bitSign_neighbourFlip (x : Str (n + 3)) :
    ((neighbourFlip n).ex fun π => bitSign (π x 0)) = (1 - 1 / (2 * (n + 3))) * bitSign (x 0) := by
  let only : Fin (n + 3) × ZMod 2 × ZMod 2 := (0, x (0 - 1), x (0 + 1))
  have each (c : Fin (n + 3) × ZMod 2 × ZMod 2) :
      bitSign (flipAt c.1 c.2 x 0) = if c = only then -bitSign (x 0) else bitSign (x 0) := by
    obtain ⟨u, p⟩ := c
    have bit : flipAt u p x 0 = x 0 + if (u, p) = only then 1 else 0 := by
      refine (congrFun (gate_controlledFlip ..) 0).trans (congrArg (x 0 + ·) ?_)
      change Pi.single (M := fun _ => ZMod 2) u (if (x (u - 1), x (u + 1)) = p then 1 else 0) 0 = _
      by_cases e : u = 0 <;> simp [only, e, eq_comm]
    simp only [bit]
    split_ifs <;> simp [bitSign_add]
  simp only [neighbourFlip, ex_law, each, Law.ex_ite, pr_unif_eq, Fintype.card_prod, ZMod.card, Fintype.card_fin]
  push_cast
  field_simp
  ring

theorem hasSlowBias_neighbourFlip (pos : 0 < t) (ht : t ≤ 2 ^ (n + 3)) : HasSlowBias (neighbourFlip n) t (1 / (2 * (n + 3))) := by
  refine ⟨signAt pos 0, isBias_signAt pos 0, signAt_ne_zero pos ht 0, funext fun x => ?_⟩
  have := ex_bitSign_neighbourFlip (x ⟨0, pos⟩)
  rw [neighbourFlip, ex_law] at this
  rw [transition_mulVec, neighbourFlip, ex_law]
  simp only [flipAt_inv, signAt, injective_smul_iff, Pi.smul_apply, smul_eq_mul]
  split_ifs
  exacts [this, by simp]

/-! ## Sets of strings -/

open Classical in
/-- Every set of `t` strings arises from the same number of tuples. -/
theorem exists_sum_tuples_eq (ht : t ≤ 2 ^ n) : ∃ k : ℝ, 0 < k ∧ ∀ G : Finset (Str n) → ℝ,
    ∑ x : Tuple n t, (if Injective x then G (univ.image x) else 0) = k * ∑ S ∈ powersetCard t univ, G S := by
  have some : (powersetCard t (univ : Finset (Str n))).Nonempty := powersetCard_nonempty.2 (by simpa using ht)
  obtain ⟨x, hx⟩ := exists_distinct ht
  have distinct : Finset.Nonempty {x : Tuple n t | Injective x} := ⟨x, by simpa⟩
  refine ⟨#{x : Tuple n t | Injective x} / #(powersetCard t (univ : Finset (Str n))),
    div_pos (mod_cast distinct.card_pos) (mod_cast some.card_pos), fun G => ?_⟩
  let lift (x : Tuple n t) := if Injective x then G (univ.image x) else 0
  calc ∑ x, lift x = (unif (Perm (Str n))).ex fun σ => ∑ x, lift (σ • x) := by simp only [sum_smul_tuple _ lift, Law.ex_const]
    _ = ∑ x : Tuple n t, if Injective x then (unifOn _ some).ex G else 0 := by
        rw [Law.ex_sum]
        refine sum_congr rfl fun x _ => ?_
        simp only [lift, injective_smul_iff]
        split_ifs with hx
        · rw [← law_perm_map_finset some (S := univ.image x) (by simp [card_image_of_injective _ hx]), ex_law]
          exact Law.ex_congr _ fun σ => congrArg G (by rw [map_eq_image, image_image]; rfl)
        · exact Law.ex_const ..
    _ = _ := by rw [← sum_filter, sum_const, nsmul_eq_mul, ex_unifOn]; ring

/-- A function of a set is a function of tuples that ignores their order. -/
theorem sum_sets_le {a : ℝ} (ht : t ≤ 2 ^ (n + 3))
    (tuples : ∀ f, IsBias f → f ⬝ᵥ transition (neighbourFlip n) t *ᵥ f ≤ a * f ⬝ᵥ f) (F : Finset (Str (n + 3)) → ℝ)
    (zero : ∑ S ∈ powersetCard t univ, F S = 0) :
    ∑ S ∈ powersetCard t univ, F S * (neighbourFlip n).ex (fun π => F (S.map π.toEmbedding)) ≤
      a * ∑ S ∈ powersetCard t univ, F S * F S := by
  classical
  obtain ⟨k, pos, total⟩ := exists_sum_tuples_eq ht
  let f (x : Tuple (n + 3) t) := if Injective x then F (univ.image x) else 0
  have := tuples f ⟨fun x hx => ite_eq_right hx, by rw [total, zero, mul_zero]⟩
  refine le_of_mul_le_mul_left ?_ pos
  rw [mul_left_comm, ← total, ← total]
  refine (sum_congr rfl fun x _ => ?_).trans_le (this.trans_eq (congrArg _ (sum_congr rfl fun x _ => ?_)))
  · simp only [f, transition_mulVec, neighbourFlip, ex_law, flipAt_inv, injective_smul_iff]
    split_ifs
    · exact congrArg _ (Law.ex_congr _ fun c => congrArg F (by rw [map_eq_image, image_image]; rfl))
    · exact (zero_mul _).symm
  · simp only [f]
    split_ifs <;> simp

/-- On sets, the slow function is the sum of the signs of the first bits. -/
theorem exists_slow_on_sets (pos : 0 < t) (ht : t < 2 ^ (n + 3)) : ∃ F : Finset (Str (n + 3)) → ℝ,
    ∑ S ∈ powersetCard t univ, F S = 0 ∧ (∃ S ∈ powersetCard t univ, F S ≠ 0) ∧
      ∀ S, (neighbourFlip n).ex (fun π => F (S.map π.toEmbedding)) = (1 - 1 / (2 * (n + 3))) * F S := by
  classical
  refine ⟨fun S => ∑ x ∈ S, bitSign (x 0), ?_, ?_, fun S => ?_⟩
  · refine sum_involution (fun S _ => S.map (notGate 0).toEmbedding) (fun S _ => ?_) (fun S _ nonzero same => ?_)
      (fun S hS => by simpa using hS) fun S _ => ?_
    · simp [notGate_apply, bitSign_add]
    · have : ∑ x ∈ S.map (notGate 0).toEmbedding, bitSign (x 0) = -∑ x ∈ S, bitSign (x 0) := by
        simp [notGate_apply, bitSign_add]
      rw [same] at this
      exact nonzero (by linarith)
    · ext x
      simp [notGate, add_assoc, ZModModule.add_self]
  · by_contra! zero
    obtain ⟨T, sub, card⟩ := exists_subset_card_eq (s := ({0, 1} : Finset (Str (n + 3)))ᶜ) (n := t - 1) (by
      have := card_le_two (a := (0 : Str (n + 3))) (b := 1)
      rw [card_compl, card_str]
      omega)
    have fresh {a : Str (n + 3)} (ha : a = 0 ∨ a = 1) : a ∉ T := fun h => mem_compl.1 (sub h) (by simpa using ha)
    have value {a : Str (n + 3)} (ha : a = 0 ∨ a = 1) : bitSign (a 0) + ∑ x ∈ T, bitSign (x 0) = 0 :=
      (sum_insert (fresh ha)).symm.trans (zero _ (by simp [card_insert_of_notMem (fresh ha), card]; omega))
    have := (value (.inl rfl)).trans (value (.inr rfl)).symm
    norm_num at this
  · simp only [sum_map, Law.ex_sum, mul_sum]
    exact sum_congr rfl fun x _ => ex_bitSign_neighbourFlip x

end ReversibleCircuits
