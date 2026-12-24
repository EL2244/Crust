import TriangleKeys.Models.Circuits.Coins
import TriangleKeys.Models.Circuits.Formulas

/-!
# Circuits obey the seven rules

Each rule wires copies of the given circuits together, and gives each copy coins of its own. The wiring is printed in
polynomial time, so the result is explicit if the given circuits are.
-/

namespace TriangleKeys.Models.Circuits
open Complexity Filter
set_option synthInstance.maxSize 1024

variable {explicit : Bool} {X Y Z : ℕ → Type} [∀ n, Written (X n)] [∀ n, Written (Y n)] [∀ n, Written (Z n)] {a b c : ℝ}
  {N : ℕ → ℕ} {A : ∀ n, X n → Law (Y n)}

theorem of_formula {f : ∀ n, X n → Y n} {F : ℕ → (ℕ → F2) → ℕ → ℕ} (hX : Sized X a) (hY : Sized Y c) (le : c ≤ a)
    (formula : Formula (a - c) F) (spec : ∀ n x k, F n (bit x) k = (bit (f n x) k).val) :
    HasExponent (.circuits explicit) a fun n x => .pure (f n x) := by
  refine Implements.hasExponent ⟨fun _ => 0, _, .const 0, .const 0 hX.param.nonneg,
    (hasCircuits_formula hX.param hY.param le formula).inputs _ UProj.id.fst, .of_forall fun n x => ?_⟩
    .none (ptime_of_param hY.param)
  have input : memory (wires x) = bit x := funext fun k => by rw [memory, ofFn_wires, bit]
  simp only [input, spec, ZMod.natCast_zmod_val]
  exact law_const (wires (f n x))

theorem coins (hN : Param N a) : HasExponent (.circuits explicit) a fun n (_ : Unit) => unif (Str (N n)) :=
  have output : Param (fun n => length (Str (N n))) a := hN.congr (by simp)
  Implements.hasExponent ⟨_, _, ptime_of_param output, .of_param output, .wiring hN.nonneg UProj.id.snd,
    .of_forall fun n _ => (law_bijective (Full.bits (Str (N n))).bijective).symm⟩ .none (ptime_of_param output)

theorem bind {B : ∀ n, Y n → Law (Z n)} (hZ : Sized Z a) (hA : HasExponent (.circuits explicit) a A)
    (hB : HasExponent (.circuits explicit) a B) : HasExponent (.circuits explicit) a fun n x => (A n x).bind (B n) := by
  obtain ⟨e, advice, first, second⟩ : ∃ e, IsAdvice explicit e ∧ Implements e a A ∧ Implements e a B :=
    let ⟨_, advice, first⟩ := exists_implements hA
    let ⟨_, advice', second⟩ := exists_implements hB
    ⟨_, advice.join advice', first.more_advice PTree.self.fst, second.more_advice PTree.self.snd⟩
  obtain ⟨r, f, coins, few, first, specA⟩ := first
  obtain ⟨r', g, coins', few', second, specB⟩ := second
  have both : HasCircuits e a fun n (p : Str (length (X n)) × Str (r n) × Str (r' n)) => g n (f n (p.1, p.2.1), p.2.2) :=
    second.comp ((first.inputs _ (UProj.id.fst.prodMk UProj.id.snd.fst)).pair (.wiring hZ.param.nonneg UProj.id.snd.snd))
  refine (Implements.of_coins both ((PSpace.cube coins).prod (.cube coins')).idx ((few.add few').of_le (by simp))
    ?_).hasExponent advice (advice.param hZ.param)
  filter_upwards [specA, specB] with n specA specB x
  calc (law fun coins : Str (r n) × Str (r' n) => g n (f n (wires x, coins.1), coins.2))
    _ = (law fun coins => f n (wires x, coins)).bind fun y => law fun coins => g n (y, coins) := law_prod _
    _ = ((A n x).bind (B n)).map wires := by simp only [specA, Law.map_bind, specB, Law.bind_map]

theorem keep (hX : Sized X a) (hY : Sized Y a) (h : HasExponent (.circuits explicit) a A) :
    HasExponent (.circuits explicit) a fun n x => (A n x).map fun y => (x, y) := by
  obtain ⟨e, advice, r, g, coins, few, circuits, spec⟩ := exists_implements h
  have both : HasCircuits e a fun n (p : Str (length (X n)) × Str (r n)) => Fin.append p.1 (g n p) :=
    ((HasCircuits.wiring hX.param.nonneg UProj.id.fst).pair circuits).outputs _
      (.append (advice.param hX.param) UProj.id.fst UProj.id.snd)
  refine Implements.hasExponent ⟨r, _, coins, few, both, spec.mono fun n spec x => ?_⟩ advice
    ((advice.param hX.param).addNat (advice.param hY.param))
  exact (congrArg (Law.map · (Fin.append (wires x))) (spec x)).trans
    (congrArg (A n x).map (funext fun y => (wires_pair x y).symm))

/-! An array is written row after row. -/

section Rows
variable {U : Type} [Written U] {N : ℕ}

noncomputable def toRows (z : Str (length (Fin N → U))) (i : Fin N) : Str (length U) :=
  fun k => z ⟨i.val * length U + k.val, (place_lt i.2 k.2).trans_eq length_array.symm⟩

noncomputable def ofRows (rows : Fin N → Str (length U)) : Str (length (Fin N → U)) := fun k =>
  rows ⟨k.val / length U, Nat.div_lt_of_lt_mul (k.2.trans_eq (length_array.trans (mul_comm ..)))⟩
    ⟨k.val % length U, Nat.mod_lt _ (Nat.pos_of_mul_pos_left (k.pos.trans_eq length_array))⟩

theorem toRows_wires (x : Fin N → U) (i : Fin N) : toRows (wires x) i = wires (x i) :=
  funext fun k => by simpa only [rank_fin] using! bit_table x i k.2

theorem ofRows_wires (x : Fin N → U) : ofRows (fun i => wires (x i)) = wires x :=
  funext fun k => (congrFun (toRows_wires x _) _).symm.trans (congrArg (bit x) (Nat.div_add_mod' k (length U)))

end Rows

theorem batch (hX : Sized X b) (hY : Sized Y b) (hN : Param N c) (h : HasExponent (.circuits explicit) b A) :
    HasExponent (.circuits explicit) (c + b) fun n (x : Fin (N n) → X n) => Law.pi fun i => A n (x i) := by
  obtain ⟨e, advice, r, g, coins, few, circuits, spec⟩ := exists_implements h
  have count := advice.param hN
  have input := advice.param hX.param
  have output := advice.param hY.param
  have all := ((circuits.each count (.of_param hN)).inputs
    (fun n (p : Str (length (Fin (N n) → X n)) × (Fin (N n) → Str (r n))) i => (toRows p.1 i, p.2 i))
    (by unfold toRows; ptime)).outputs (fun n => ofRows (U := Y n)) (by unfold ofRows; ptime)
  have tosses := (Grows.of_param hN).mul few
  refine (Implements.of_coins all (PSpace.arrow (.fin count) (.cube coins)).idx (tosses.of_le (by simp))
    (spec.mono fun n spec x => ?_)).hasExponent advice ((count.mulNat output).congr fun _ => length_array)
  calc (law fun coins : Fin (N n) → Str (r n) => ofRows fun i => g n (toRows (wires x) i, coins i))
    _ = (Law.pi fun i => law fun coins => g n (wires (x i), coins)).map ofRows := by
      simp only [← law_pi_eq_pi, law_map, toRows_wires]
    _ = (Law.pi fun i => A n (x i)).map wires := by simp only [spec, Law.pi_map, Law.map_map, ofRows_wires]

theorem iterate {f : ∀ n, X n → X n} (hX : Sized X a) (hN : Param N 0)
    (h : HasExponent (.circuits explicit) a fun n x => .pure (f n x)) :
    HasExponent (.circuits explicit) a fun n x => .pure ((f n)^[N n] x) := by
  obtain ⟨e, advice, r, g, -, -, circuits, spec⟩ := exists_implements h
  -- The result does not depend on the coins, so they may all be 0.
  have all := (circuits.chain (advice.param hN) (.of_param hN) (PSpace.cube (advice.param hX.param)).idx).inputs
    (fun n (p : Str (length (X n)) × Str 0) => (p.1, 0)) (UProj.id.fst.prodMk .zero)
  refine Implements.hasExponent ⟨_, _, .const 0, .const 0 hX.param.nonneg, all.mono (zero_add a).le, ?_⟩ advice
    (advice.param hX.param)
  filter_upwards [spec] with n spec x
  have round : Function.Semiconj wires (f n) fun y => g n (y, 0) := fun x => by
    have possible := (mem_support_law (X := fun coins => g n (wires x, coins))).2 ⟨0, rfl⟩
    rwa [spec, Law.map_pure, Law.support_pure, Finset.mem_singleton, eq_comm] at possible
  simp only [Pi.zero_apply, List.foldl_const, List.length_finRange, law_const, Law.map_pure, round.iterate_right (N n) x]

theorem resize (hY : Sized Y b) (hN : Param N a) (grows : Tendsto N atTop atTop) (h : HasExponent (.circuits explicit) b A) :
    HasExponent (.circuits explicit) (a * b) fun n => A (N n) := by
  obtain ⟨e, advice, r, g, coins, few, ⟨s, small, circuits⟩, spec⟩ := exists_implements h
  have resized {S : ℕ → ℕ} (h : Grows b S) : Grows (a * b) fun n => S (N n) := h.comp hN grows hY.param.nonneg
  have inner : PTree (fun n => .node (enc n) (e (N n))) fun n => e (N n) := PTree.self.snd
  exact Implements.hasExponent ⟨_, _, coins.pull N inner, resized few, ⟨_, resized small, circuits.pull N inner⟩,
    grows.eventually spec⟩ (.of_computed fun yes => (advice.computed yes).pull N (ptime_of_param hN))
    ((advice.param hY.param).pull N inner)

end TriangleKeys.Models.Circuits
