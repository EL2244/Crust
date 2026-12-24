import FourierGrowth.Generators.ShortParities
import Shared.Algebra.Fields.Cyclotomic
import Shared.Complexity.PolyTime.Binary.Nat
import Shared.Complexity.PolyTime.Search.Field
import Shared.LinearAlgebra.Logb
/-!
# The walk as an algorithm

The algorithm `runWalk` cuts its seed into elements of a finite field, four for each step, and computes the walk
exactly, with integers in binary. It takes polynomial time (`polyTime_runWalk`), and on a uniform seed its output is the
corner at which the walk ends (`law_runWalk`).
-/
noncomputable section
namespace FourierGrowth.Generators
open Complexity Finset

/-! ## Explicit fields -/

/-- The least number 2·3^j with 3^j ≥ r. For these degrees, X^(2·3^j) + X^(3^j) + 1 is irreducible over F₂. -/
def fieldDegree (r : ℕ) : ℕ := 2 * 3 ^ Nat.clog 3 r

theorem fieldDegree_pos (r : ℕ) : 0 < fieldDegree r := by unfold fieldDegree; positivity

theorem le_fieldDegree (r : ℕ) : r ≤ fieldDegree r := by
  have := Nat.le_pow_clog (b := 3) (by norm_num) r
  unfold fieldDegree; omega

theorem fieldDegree_le {r : ℕ} (hr : 0 < r) : fieldDegree r ≤ 6 * r := by
  have := Nat.pow_clog_lt_mul (b := 3) (by norm_num) hr
  unfold fieldDegree; omega

/-- For each `r` a field `L r` of degree `fieldDegree r` over F₂, with arithmetic in time polynomial in `r`. -/
abbrev Fields := ComputedExtension (enc : ℕ → Tree) (fun _ => ZMod 2) fieldDegree

theorem polyTime_pow_clog : PolyTime fun r : ℕ => 3 ^ Nat.clog 3 r := by
  refine (PTime.powNat (by polytime) (by polytime)
    (PBound.of_le (n := fun r => 3 * r + 1) (by polytime) fun r => ?_)).polyTime
  rcases r.eq_zero_or_pos with rfl | pos
  · simp
  · exact (Nat.pow_clog_lt_mul (by norm_num) pos).le.trans (Nat.le_succ _)

theorem polyTime_fieldDegree : PolyTime fieldDegree := (PTime.mulNat (.const 2) polyTime_pow_clog.ptime).polyTime

open Polynomial in
/-- Such fields exist: compute modulo the trinomial. -/
theorem nonempty_fields : Nonempty Fields := by
  have pos (r : ℕ) : 0 < 3 ^ Nat.clog 3 r := by positivity
  let lower (r : ℕ) (i : Fin (fieldDegree r)) : ZMod 2 :=
    (if 2 * i.1 = fieldDegree r then 1 else 0) + if i.1 = 0 then 1 else 0
  refine ComputedExtension.of_irreducible (c := lower) (.const _) (by polytime [polyTime_fieldDegree]) fun r => ?_
  have irreducible := irreducible_trinomial_two (Nat.clog 3 r)
  rw [← monicWith_coeff (monic_trinomial (pos r)) (natDegree_trinomial (pos r))] at irreducible
  refine (congrArg (fun c => Irreducible (monicWith c)) (funext fun i => ?_)).mp irreducible
  have low : i.1 ≠ 2 * 3 ^ Nat.clog 3 r := i.2.ne
  have middle (j : ℕ) : 2 * j = fieldDegree r ↔ j = 3 ^ Nat.clog 3 r := by unfold fieldDegree; omega
  simp only [lower, coeff_add, coeff_X_pow, coeff_one, ite_eq_right low, zero_add, middle]

/-! ## The walk in integers -/

/-- A step of size 1/B from the point `u / D - 1` leads to `integerStep B D down u / (B * D) - 1`. -/
def integerStep (B D : ℕ) (down : Bool) (u : ℕ) : ℕ :=
  if down then B * u - min u (2 * D - u) else B * u + min u (2 * D - u)

/-- After `t` steps of size 1/B, a coordinate is at `numerator / B^t - 1`. -/
def numerator (B : ℕ) (downs : List Bool) : ℕ → ℕ
  | 0 => 1
  | t + 1 => integerStep B (B ^ t) (downs.getD t false) (numerator B downs t)

theorem numerator_le {B : ℕ} (hB : 1 ≤ B) (downs : List Bool) (t : ℕ) : numerator B downs t ≤ 2 * B ^ t := by
  induction t with
  | zero => simp [numerator]
  | succ t ih =>
    obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le ih
    have total : 2 * B ^ (t + 1) = B * numerator B downs t + B * v := by rw [← mul_add, ← hv]; ring
    have := Nat.le_mul_of_pos_left v hB
    rw [numerator, integerStep]
    split_ifs <;> omega

/-- The integers follow the real walk exactly. -/
theorem foldl_step_eq {B : ℕ} (hB : 1 ≤ B) {downs : List Bool} {t : ℕ} (ht : t ≤ downs.length) :
    (downs.take t).foldl (step (1 / B)) 0 = numerator B downs t / B ^ t - 1 := by
  induction t with
  | zero => simp [numerator]
  | succ t ih =>
    rw [List.take_succ_eq_append_getElem ht, List.foldl_append, ih (by omega), numerator, integerStep,
      List.getD_eq_getElem _ _ ht]
    have le := numerator_le hB downs t
    generalize numerator B downs t = u at le
    have pos : (0 : ℝ) < B := Nat.cast_pos.2 hB
    have distance : (min u (2 * B ^ t - u) : ℕ) = (B : ℝ) ^ t * (1 - |u / (B : ℝ) ^ t - 1|) := by
      rw [div_sub_one (by positivity), abs_div, abs_of_pos (pow_pos pos t), mul_sub,
        mul_div_cancel₀ _ (by positivity), Nat.cast_min, Nat.cast_sub le]
      push_cast
      rcases le_total (u : ℝ) (B ^ t) with h | h
      · rw [min_eq_left (by linarith), abs_of_nonpos (by linarith)]; ring
      · rw [min_eq_right (by linarith), abs_of_nonneg (by linarith)]; ring
    have room : min u (2 * B ^ t - u) ≤ B * u := (min_le_left _ _).trans (Nat.le_mul_of_pos_left u hB)
    cases downs[t] <;>
      simp only [List.foldl_cons, List.foldl_nil, step, bitSign_true, bitSign_false, Bool.false_eq_true, ite_true,
        ite_false, Nat.cast_add, Nat.cast_sub room, Nat.cast_mul, distance, pow_succ] <;>
      generalize |u / (B : ℝ) ^ t - 1| = a <;> field_simp <;> ring

/-- Whether a coordinate ends below zero, after steps of size 1/(B + 1). -/
def endsBelow (B : ℕ) (downs : List Bool) : Bool := numerator (B + 1) downs downs.length < (B + 1) ^ downs.length

theorem endsBelow_eq (B : ℕ) (downs : List Bool) :
    endsBelow B downs = decide (downs.foldl (step (1 / (B + 1 : ℕ))) 0 < 0) := by
  have position := foldl_step_eq B.succ_pos (le_refl downs.length)
  rw [List.take_length] at position
  rw [endsBelow, decide_eq_decide, position, sub_neg, div_lt_one (by positivity)]
  norm_cast

/-- The numerators have few digits. -/
theorem numerator_lt (B : ℕ) (downs : List Bool) (t : ℕ) (ht : t ≤ downs.length) :
    numerator (B + 1) downs t < 2 ^ (B * downs.length + 2) := by
  have : (B + 1) ^ t ≤ 2 ^ (B * downs.length) := by
    rw [pow_mul]
    exact (Nat.pow_le_pow_right B.succ_pos ht).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self _)
  have := numerator_le (B := B + 1) B.succ_pos downs t
  have := Nat.two_pow_pos (B * downs.length)
  rw [pow_add 2]
  omega

theorem btime_numerator : BTime enc fun a : ℕ × List Bool => numerator (a.1 + 1) a.2 a.2.length := by
  refine BTime.recurrence (σ := fun a : ℕ × List Bool => numerator (a.1 + 1) a.2) (n := fun a => a.2.length)
    (k := fun a => a.1 * a.2.length + 2) (fun a t u => integerStep (a.1 + 1) ((a.1 + 1) ^ t) (a.2.getD t false) u)
    (fun _ _ _ => rfl) ?_ (fun a => numerator_lt a.1 a.2) ?_ (PTime.const 1).btime ?_
  all_goals polytime

theorem polyTime_endsBelow : PolyTime fun a : ℕ × List Bool => endsBelow a.1 a.2 := by
  have : PDec enc fun a : ℕ × List Bool => numerator (a.1 + 1) a.2 a.2.length < (a.1 + 1) ^ a.2.length :=
    .ltBinary btime_numerator (by polytime)
  polytime

/-! ## The algorithm -/

variable (F : Fields)

/-- The bits by which a field element is written. -/
def coordinates (r : ℕ) : F.L r ≃+ (Fin (fieldDegree r) → ZMod 2) :=
  letI := F.algebra r
  (F.coordinates r).toAddEquiv

theorem ptime_iff_coordinates {α : Type} {e : α → Tree} {r : α → ℕ} {x : ∀ a, F.L (r a)} :
    PTime e x ↔ PTime e fun a => coordinates F (r a) (x a) := F.ptime_iff

/-- The field element whose coordinates are block number `c` of the seed. -/
def block (r : ℕ) (seed : List Bool) (c : ℕ) : F.L r :=
  (coordinates F r).symm fun j => if seed.getD (j + fieldDegree r * c) false then 1 else 0

/-- The first coordinate of a field element. -/
def firstCoordinate (r : ℕ) : F.L r →+ ZMod 2 :=
  .mk' (fun x => coordinates F r x ⟨0, fieldDegree_pos r⟩) fun _ _ => by rw [map_add]; rfl

/-- The first coordinate, as a bit. -/
def firstBit (r : ℕ) (x : F.L r) : Bool := firstCoordinate F r x = 1

/-- The walk in `n` dimensions with `T` steps of size 1/B, each guided by a string that is computed in the field
`F.L r` and is meant to fool the parities of `k` bits. -/
def runWalk (n B T k r : ℕ) (seed : List Bool) (i : Fin n) : Bool :=
  endsBelow (B - 1) <| List.ofFn fun t : Fin T =>
    guideBit (firstBit F r) (Nat.clog 2 n) k (fun c => block F r seed (c + 4 * t)) i

theorem polyTime_block : PolyTime fun a : ℕ × List Bool × ℕ => block F a.1 a.2.1 a.2.2 := by
  refine PTime.polyTime ((ptime_iff_coordinates F).2 ?_)
  simp only [block, AddEquiv.apply_symm_apply]
  polytime [polyTime_fieldDegree]

theorem ptime_firstBit {α : Type} {e : α → Tree} {r : α → ℕ} {x : ∀ a, F.L (r a)} (hx : PTime e x) :
    PTime e fun a => firstBit F (r a) (x a) := by
  have table := (ptime_iff_coordinates F).1 hx
  obtain ⟨v, hv⟩ : ∃ v : ∀ a, Fin (fieldDegree (r a)) → ZMod 2, ∀ a, coordinates F (r a) (x a) = v a :=
    ⟨_, fun _ => rfl⟩
  show PTime e fun a => decide (coordinates F (r a) (x a) ⟨0, fieldDegree_pos _⟩ = 1)
  simp only [hv] at table ⊢
  polytime

/-- **The algorithm takes polynomial time.** -/
theorem polyTime_runWalk : PolyTime fun a : ℕ × ℕ × ℕ × ℕ × ℕ × List Bool =>
    runWalk F a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2 := by
  have field : PTime enc fun a : ℕ × ℕ × ℕ × ℕ × ℕ × List Bool => a.2.2.2.2.1 := by polytime
  have ⟨_, _, _, _⟩ := F.pfield.pull _ field
  polytime [polyTime_endsBelow, polyTime_block F, ptime_firstBit]

/-- A uniform seed is cut into uniform and independent field elements. -/
theorem law_blocks (T r : ℕ) :
    (law fun (seed : Fin (T * 4 * fieldDegree r) → Bool) (t : Fin T) (c : Fin 4) =>
      block F r (List.ofFn seed) (c + 4 * t)) = unif (Fin T → Fin 4 → F.L r) := by
  refine law_bijective ((Fintype.bijective_iff_injective_and_card _).2 ⟨fun seed seed' eq => funext fun u => ?_, ?_⟩)
  · obtain ⟨⟨v, j⟩, rfl⟩ := finProdFinEquiv.surjective u
    obtain ⟨⟨t, c⟩, rfl⟩ := finProdFinEquiv.surjective v
    have read (s : Fin (T * 4 * fieldDegree r) → Bool) :
        (List.ofFn s).getD (j + fieldDegree r * (c + 4 * t)) false = s (finProdFinEquiv (finProdFinEquiv (t, c), j)) :=
      (List.getD_eq_getElem _ _ ((finProdFinEquiv (finProdFinEquiv (t, c), j)).2.trans_eq List.length_ofFn.symm)).trans
        (List.getElem_ofFn _)
    have bit := congrFun ((coordinates F r).symm.injective (congrFun (congrFun eq t) c)) j
    simp only [read] at bit
    exact (by decide : ∀ a b : Bool, (if a then 1 else 0 : ZMod 2) = (if b then 1 else 0) → a = b) _ _ bit
  · simp only [Fintype.card_fun, F.card_eq, ZMod.card, Fintype.card_fin, Fintype.card_bool, ← pow_mul]
    exact congrArg _ (by ring)

/-- **The algorithm runs the polarizing walk**, with independent strings that fool short parities. -/
theorem law_runWalk {n B k r : ℕ} (T : ℕ) (hB : 1 ≤ B) (large : (k * k * Nat.clog 2 n + k) * 2 ^ k ≤ 2 ^ r) :
    ∃ X : Law (Fin n → Bool), FoolsShortParities k X ∧
      (law fun seed : Fin (T * 4 * fieldDegree r) → Bool => runWalk F n B T k r (List.ofFn seed)) =
        (X.iid (Fin T)).map fun guide => nearestCorner (walk (1 / B) 0 guide) := by
  have onto : Function.Surjective (firstCoordinate F r) := fun u =>
    ⟨(coordinates F r).symm fun _ => u, congrFun ((coordinates F r).apply_symm_apply _) _⟩
  refine ⟨_, foolsShortParities_guideBit onto (Nat.le_pow_clog one_lt_two n) (large.trans ?_), ?_⟩
  · rw [F.card_eq, ZMod.card]
    exact Nat.pow_le_pow_right two_pos (le_fieldDegree r)
  · rw [Law.iid, ← law_pi_eq_pi, law_map, ← law_comp (law_blocks F T r)]
    refine law_congr fun seed => funext fun i => ?_
    rw [runWalk, endsBelow_eq, Nat.sub_add_cancel hB]
    rfl

end FourierGrowth.Generators
