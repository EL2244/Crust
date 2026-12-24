import QuantumSponge.Hashing.Variants
import QuantumSponge.Hashing.Functions

/-! # The theorems for all construction queries (Theorems 7.4 and 11.2)

The simulator reads only that part of a path's state which the construction outputs, so an oracle for these parts is enough. -/

noncomputable section
namespace QuantumSponge
open Matrix Finset Shared.Quantum

theorem Distinguisher.probFrom_fixed {K K' Q N Kind W : Type} {R : Kind → Type} [Fintype Q] [∀ κ, Fintype (R κ)] [Fintype N]
    [DecidableEq N] {start : N} {call : K → ℕ → Op (Q × N)} {call' : K' → ℕ → Op (Q × N)} {k k'} (same : call k = call' k')
    (O : ∀ κ, Op (R κ)) (b : Bool) [Fintype W] (D : Distinguisher Q R W) :
    ∀ t ψ, D.probFrom (.fixed start call) k O b t ψ = D.probFrom (.fixed start call') k' O b t ψ := by
  induction D with
  | output => exact fun _ _ => rfl
  | measure _ _ _ ih => exact fun _ _ => sum_congr rfl fun i _ => ih i _ _
  | call _ ih => exact fun _ _ => by simp only [probFrom, same]; exact ih _ _
  | hash _ _ ih => exact fun _ _ => ih _ _

namespace Setting

theorem reading_congr {Φ Z M Ω X G A : Type} {S : Setting Φ Z M Ω X G} [DecidableEq M] [Fintype Ω] [DecidableEq Ω] [Fintype X]
    [DecidableEq X] [Fintype G] [DecidableEq G] [Inhabited G] [Zero A] (shown : X → A) {f f' : S.paths → X}
    (h : ∀ p, S.stateAt p (S.extend S.iv f p) = S.stateAt p (S.extend S.iv f' p)) : S.reading shown f = S.reading shown f' := by
  funext z
  have route : S.routeOf z f = S.routeOf z f' := funext fun μ => by simp only [routeOf, Iteration.route, h]
  have answer : S.answerOn z f = S.answerOn z f' := funext₂ fun μ e => by cases e <;> simp only [answerOn, h]
  simp only [reading, route, answer]

variable {r c : ℕ} (pos : 0 < r) (iv : Word (r + c)) {paths : Finset (List (Word r))} (nil : [] ∉ paths)
  (parent : ∀ p m, p ++ [m] ∈ paths → p = [] ∨ p ∈ paths)

/-- The sponge on a tree of paths. -/
@[reducible] def tree :
    Setting (Equiv.Perm (Word (r + c))) (Bool × Word (r + c)) (Word r) (Word (r + c)) (Word (r + c)) (Word c) where
  toIteration := (Scheme.bare pos iv).toIteration
  prim := .permutation _
  paths := paths
  nil_notMem := nil
  parent_mem := parent _ _
  parent_not_terminal _ := id
  of_inverse := (Scheme.bare pos iv).of_inverse

end Setting

theorem affine_resize {a b : ℕ} : Affine (Word.resize a : Word b → Word a) := fun x y z => funext fun _ => Word.affine_bit _ x y z

/-- One query gives the value at one path. -/
theorem Setting.serves {K Φ Z M Ω G : Type} {a b : ℕ} [DecidableEq M] (S : Setting Φ Z M Ω (Word b) G) (f : K → S.paths → Word a) :
    S.Serves (fun k => either (1 : Op Unit) (standardOracle (f k))) (fun k p => (f k p).resize b) 1 := by
  intro B _ _ _ p v affine
  have shift (a : B) : IsUnitary (basisMap (· + a : B → B)) := isIsometry_basisMap (add_left_injective a)
  by_cases hp : p ∈ S.paths
  swap
  · exact (queryImplements_unused _ (shift (v S.iv)) 1).congr fun k => by rw [extend, dite_eq_right hp]
  have both : Affine fun x : Word a => v (x.resize b) := affine.comp affine_resize
  have linear := QueryImplements.representation f ⟨p, hp⟩
    (ρ := fun x => basisMap (· + (v (x.resize b) - v ((0 : Word a).resize b)) : B → B)) (fun _ => shift _) fun x x' => by
      rw [basisMap_mul_basisMap, show v ((x + x').resize b) = _ by simpa only [sub_zero] using both x x' 0]
      exact congrArg basisMap (funext fun a => by simp only [Function.comp]; abel)
  refine ((linear.const_mul (shift (v ((0 : Word a).resize b)))).substitute (queryImplements_either_one _)).congr fun k => ?_
  rw [basisMap_mul_basisMap, extend, dite_eq_left hp]
  exact congrArg basisMap (funext fun a => by simp only [Function.comp, add_assoc, sub_add_cancel])

set_option synthInstance.maxSize 512 in
theorem construction_queries : ConstructionQueries := fun r c iv paths wide nil parent => by
  obtain ⟨e, close, -⟩ := IdealOracle.exists_permutation_embedding (Word (r + c))
  have pos : 0 < r := by omega
  let S := Setting.tree pos iv nil parent
  refine ⟨.fixed ((fun _ => none, ∅) : S.Memory) fun f _ => Reading.query (S.reading id fun p => (f p).resize (r + c)),
    fun t => usesQueries_of_queryImplements ((S.serves fun f => f).three_queries
      ((Scheme.bare pos iv).affineAnswers affine_id 0) ZModModule.add_self), fun q D cost => ?_⟩
  have outer {y y' : Word (r + c)} {p} (hp : p ∈ paths) : S.stateAt p y = S.stateAt p y' ↔ y.resize r = y'.resize r := by
    have ne : p ≠ [] := fun e => nil (e ▸ hp)
    have state (y g) : S.stateAt p y g = Word.setPart r y g := by rw [Iteration.stateAt, ite_eq_right ne, ite_eq_right id]
    refine ⟨fun h => funext fun i => ?_, fun h => funext₂ fun g i => ?_⟩
    · have inside : i.val < r + c := by omega
      have := congrFun₂ h 0 ⟨i, inside⟩
      rwa [state, state, Word.setPart_of_lt (i := ⟨i, inside⟩) i.2, Word.setPart_of_lt (i := ⟨i, inside⟩) i.2,
        ← y.bit_of_lt, ← y'.bit_of_lt] at this
    · rw [state, state, Word.setPart, Word.setPart]
      split_ifs with inner
      · rfl
      · simpa [Word.resize] using congrFun h ⟨i, by omega⟩
  let narrow (F : paths → Word (r + c)) (p : paths) : Word r := (F p).resize r
  have back (x : Word r) : (x.resize (r + c)).resize r = x := funext fun i => by
    rw [Word.resize, Word.bit_resize (Nat.le_add_right r c), Word.bit_val]
  have bounds := S.withinBounds (U := fun κ : ConstructionQuery paths r => Fin κ.size) (B := fun κ => Word κ.width) (c := c) (q := q)
    (by simp) (by simpa [pow_add] using Nat.pow_le_pow_right two_pos (show 8 + c ≤ r + c by omega)) e close id ZModModule.add_self
    (fun _ => ZModModule.add_self)
    (fun κ u F => κ.γ u ((κ.path u).val.inits.tail.map fun p => if p ∈ paths then (F p).resize r else 0)) (·.cost)
    (fun κ u _ => ⟨κ.path u, le_sup (f := fun u => (κ.path u).val.length) (mem_univ u), .inr (κ.path u).2, fun F F' same =>
      congrArg (κ.γ u) (List.map_congr_left fun p hp => if_ctx_congr Iff.rfl
        (fun mem => (outer mem).1 (same p ((List.mem_inits _ _).1 (List.mem_of_mem_tail hp)))) fun _ => rfl)⟩) D cost
  rw [← ex_comp_of_additive narrow (fun _ _ => funext₂ fun _ i => by simp [narrow, Word.resize, Word.bit, i.2.trans_le (Nat.le_add_right r c)])
    fun f => ⟨fun p => (f p).resize (r + c), funext fun p => back _⟩]
  refine (congrArg (WithinBounds c q _) (Law.ex_congr _ fun F => ?_)).mpr bounds
  refine (D.probFrom_fixed (funext fun _ => congrArg Reading.query (Setting.reading_congr id fun p => ?_)) _ _ _ _).trans
    (congrArg (D.acceptance _ F) (funext fun κ => congrArg standardOracle (funext fun u => congrArg (κ.γ u)
      (List.map_congr_left fun p _ => ?_))))
  · by_cases hp : p ∈ S.paths
    · simp only [Setting.extend, dite_eq_left hp]
      exact (outer hp).2 (back _)
    · simp only [Setting.extend, dite_eq_right hp]
  · exact dite_congr rfl (fun hp => congrArg (Word.resize r) (Eq.symm (dite_eq_left hp))) fun _ => rfl

/-! ## Over a random function -/

namespace Iterated
open Word
variable {Block Ω : Type} [DecidableEq Ω] {r c : ℕ} (C : Iterated Block Ω r c)

theorem resize_setPart (s : Word (r + c + 8)) (g : Word c) : (setPart r s g).resize (r + c) = setPart r (s.resize (r + c)) g :=
  funext fun i => by simp only [resize, setPart, bit_of_lt _ (by omega : i.val < r + c + 8)]

theorem resize_resize (s : Word (r + c)) : (s.resize (r + c + 8)).resize (r + c) = s :=
  funext fun i => by rw [resize, bit_resize (by omega), bit_val]

/-- The construction, with eight more bits at the end of the state. -/
@[reducible] def setting : Setting (Ω → Word (r + c + 8)) Ω Block Ω (Word (r + c + 8)) (Word c) where
  iv := C.iv.resize _
  input s := C.input (s.resize _)
  input_injective _ := C.input_injective _
  inner := part r c
  setInner := setPart r
  inner_setInner := part_setPart (by omega)
  setInner_inner := setPart_part
  setInner_setInner := setPart_setPart
  innerOfInput := C.innerOf
  innerOfInput_input s m := funext fun i => (C.innerOf_input _ m i).trans (bit_of_lt _ (by omega))
  Terminal := (· ∈ C.whole)
  not_terminal_nil h := C.nil_notMem (C.whole_subset h)
  prim := .function Ω _
  paths := C.paths
  nil_notMem := C.nil_notMem
  parent_mem h := (C.parent_mem _ _ h).1
  parent_not_terminal h := (C.parent_mem _ _ h).2
  of_inverse := nofun

theorem routeOf_congr {f f' : C.paths → Word (r + c + 8)} (h : ∀ p m g, p ++ [m] ∈ C.paths →
    C.setting.input (C.setting.stateAt p (C.setting.extend C.setting.iv f p) g) =
      C.setting.input (C.setting.stateAt p (C.setting.extend C.setting.iv f' p) g)) (z : Ω) :
    C.setting.routeOf z f = C.setting.routeOf z f' := by
  refine funext fun μ => Option.ext fun edge => ?_
  simp only [Setting.routeOf, Iteration.route_eq_some, Iteration.Follows]
  exact exists_congr fun p => and_congr_right' (and_congr_right' (and_congr_left fun mem => (congrFun (h p _ _ mem) _).congr_left))

variable [DecidableEq Block]

/-- The state that the ideal world gives to a path depends only on what is output there. -/
theorem stateAt_congr {f f' : C.paths → Word (r + c + 8)} (p : C.paths) :
    (∀ g, (C.setting.stateAt p (f p) g).resize (r + c) = (C.setting.stateAt p (f' p) g).resize (r + c)) ↔
      C.output (fun p => (f p).resize _) p = C.output (fun p => (f' p).resize _) p := by
  have ne : p.val ≠ [] := fun e => C.nil_notMem (e ▸ p.2)
  simp only [Iteration.stateAt, ite_eq_right ne, funext_iff, output]
  by_cases whole : p.val ∈ C.whole
  · simp [whole]
  simp only [whole, ite_false, or_false, resize_setPart, setPart]
  refine ⟨fun h i => ?_, fun h g i => ?_⟩
  · split_ifs with outer
    exacts [by simpa only [ite_eq_right (by omega : ¬(r ≤ i.val ∧ i.val < r + c))] using h 0 i, rfl]
  · split_ifs with inner
    exacts [rfl, by simpa only [ite_eq_left (by omega : i.val < r)] using h i]

end Iterated

set_option synthInstance.maxSize 512 in
theorem iterated_constructions : IteratedConstructions := fun Block Ω _ _ _ _ r c n C hn => by
  obtain ⟨e, exact⟩ := IdealOracle.exists_function_embedding Ω (Word (r + c + 8))
  let S := C.setting
  have affine : S.AffineAnswers (Word.resize (r + c)) := fun z edge p g => by
    have reply : Affine (S.reply S.prim.back z edge) := by cases z; exacts [fun _ _ _ => rfl, affine_const 0]
    refine affine_resize.comp (reply.comp fun x y w => ?_)
    simp only [Iteration.stateAt]
    split_ifs
    exacts [(add_sub_cancel_right _ _).symm, rfl, Word.affine_setPart g x y w]
  refine ⟨.fixed ((fun _ => none, ∅) : S.Memory) fun s _ => Reading.query (S.reading (Word.resize _) fun p => (C.output s p).resize _),
    fun t => usesQueries_of_queryImplements ?_, fun q D cost => ?_⟩
  · rcases hn with rfl | ⟨rfl, ignores⟩
    · exact (S.serves C.output).three_queries affine ZModModule.add_self
    refine (S.serves C.output).one_query affine fun z f => C.routeOf_congr (fun p m g mem => ignores _ _ fun i inner => ?_) z
    by_cases root : p = []
    · simp only [Iteration.stateAt, ite_eq_left root]
    · simp only [Iteration.stateAt, ite_eq_right root, ite_eq_right (C.parent_mem p m mem).2, Iterated.resize_setPart, Word.setPart,
        ite_eq_left (And.intro inner i.2)]
  have uniform (I : Type) [Finite I] := ex_comp_of_additive (fun (F : I → Word (r + c + 8)) x => (F x).resize (r + c))
    (fun _ _ => funext₂ fun _ i => by simp [Word.resize, Word.bit, (by omega : i.val < r + c + 8)])
    fun f => ⟨fun x => (f x).resize _, funext fun x => Iterated.resize_resize _⟩
  have bounds := S.withinBounds (U := fun κ : ConstructionQuery C.paths (r + c) => Fin κ.size) (B := fun κ => Word κ.width) (c := c)
    (q := q) (by simp) (by simpa [pow_add] using Nat.pow_le_pow_right two_pos (show 8 + c ≤ r + c + 8 by omega)) e
    (fun t _ z ψ hψ => (exact t z ψ hψ).trans (mul_le_mul_of_nonneg_right (by positivity) (norm₂_nonneg _))) (Word.resize (r + c))
    ZModModule.add_self (fun _ => ZModModule.add_self)
    (fun κ u F => κ.γ u ((κ.path u).val.inits.tail.map fun p =>
      if h : p ∈ C.paths then C.output (fun p => (F p).resize _) ⟨p, h⟩ else 0)) (·.cost)
    (fun κ u _ => ⟨κ.path u, le_sup (f := fun u => (κ.path u).val.length) (mem_univ u), .inr (κ.path u).2, fun F F' same =>
      congrArg (κ.γ u) (List.map_congr_left fun p hp => dite_congr rfl
        (fun mem => (C.stateAt_congr (f := (F ·)) (f' := (F' ·)) ⟨p, mem⟩).1 fun g => congrArg (Word.resize _)
          (congrFun (same p ((List.mem_inits _ _).1 (List.mem_of_mem_tail hp))) g)) fun _ => rfl)⟩) D cost
  rw [← uniform Ω, ← uniform C.paths]
  refine (congrArg₂ (WithinBounds c q) (Law.ex_congr _ fun φ => ?_) (Law.ex_congr _ fun F => ?_)).mpr bounds
  · have walk : C.state (fun x => (φ x).resize _) = fun p : C.paths => (S.walk (S.prim.eval φ) p).resize _ := funext fun p => by
      rw [Iterated.state, ← Iterated.resize_resize C.iv]
      exact List.foldl_hom (Word.resize (r + c)) fun _ _ => rfl
    rw [walk]
    exact D.probFrom_fixed (N := Unit) (by rfl) _ _ _ _
  have known : (fun p : C.paths => S.extend S.iv F p) = F := funext fun p => dite_eq_left p.2
  have state (p g) : (S.stateAt p (S.extend S.iv (fun p => (C.output (fun p => (F p).resize _) p).resize _) p) g).resize (r + c) =
      (S.stateAt p (S.extend S.iv F p) g).resize (r + c) := by
    by_cases hp : p ∈ S.paths
    · simp only [Setting.extend, dite_eq_left hp]
      refine (C.stateAt_congr (f := fun p => (C.output (fun p => (F p).resize _) p).resize _) (f' := F) ⟨p, hp⟩).2 (funext fun i => ?_) g
      simp only [Iterated.resize_resize, Iterated.output]
      split_ifs <;> rfl
    · simp only [Setting.extend, dite_eq_right hp]
  refine (D.probFrom_fixed (funext fun _ => congrArg Reading.query (funext fun z => ?_)) _ _ _ _).trans
    (congrArg (D.acceptance _ F) (funext fun κ => ?_))
  · have route : S.routeOf z _ = S.routeOf z F := C.routeOf_congr (fun p _ g _ => congrArg C.input (state p g)) z
    simp only [Setting.reading, route]
    refine congrArg _ (funext fun μ => ?_)
    cases S.routeOf z F μ
    exacts [rfl, state _ _]
  · conv_lhs => rw [← known]
    rfl

end QuantumSponge
