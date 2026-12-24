import ThreeXors.Paper.General.Translation.Probability
import ThreeXors.Background.Translation.SumsAndAffineForms
import ThreeXors.ThreeObjects.MatrixAndFunction.FunctionAndHintHypotheses
import Shared.Algebra.MvPolynomial.Functions

/-! # Shallow weak pseudorandom functions in three forms

The statements speak of polynomials of degree one and two. The general construction wants their coefficients,
with the key and the point joined into one string, and the first half of this file reads them off. The second half goes
from the form in which a local generator supplies such a function back to that of the statements. -/

noncomputable section
namespace ThreeXors.Paper
open Complexity Cryptography Pke.GeneralProof
open ThreeXors.Split (aff aff_eq snc snc_cast snc_last nod nod_cast nod_last)
variable {X : Type} {a b m n q w B D L S W : ℕ} {ε : ℝ}

/-- The ideal experiment, written with one sample space as the proof writes it. -/
theorem pseudorandomGiven_law_iff {Ω Y : Type} [_root_.Finite Ω] [Nonempty Ω] [Complexity.Bits X] [Complexity.Bits Y]
    [_root_.Finite Y] [Nonempty Y] (known : Ω → X) (hidden : Ω → Y) :
    PseudorandomGiven (law fun ω => (known ω, hidden ω)) S ε ↔
      Indist S ε (law fun ω => (known ω, hidden ω)) (law fun p : Ω × Y => (known p.1, p.2)) := by
  rw [← unif_map (Ω := Ω × Y), ← unif_prod_unif]
  rfl

/-! ## Reading off coefficients -/

section Coefficients
variable {v : X → Str m} {g : X → F2}

/-- An affine function of the bits of `v x` is a form `aff c`, whose last coefficient is the constant. -/
theorem exists_affine_coefficients (h : HasDegreeLEIn v g 1) : ∃ c : Str (m + 1), ∀ x, g x = aff c (v x) := by
  obtain ⟨c, constant, value⟩ := hasDegreeLEIn_one_iff.1 h
  exact ⟨Fin.snoc c constant, fun x => by simp [aff_eq, value]⟩

/-- A quadratic polynomial is a sum over the variables and 1, each multiplied by an affine form. -/
theorem exists_quadratic_coefficients {d : ℕ} (h : HasDegreeLEIn v g d) (two : d ≤ 2) :
    ∃ c : Fin (m + 1) → Str (m + 1), ∀ x, g x = ∑ i, snc (v x) i * aff (c i) (v x) := by
  have form (c : Str (m + 1)) (y : Str m) : aff c y = c ⬝ᵥ snc y := Split.sum_eq _ fun i => c i * snc y i
  have one_term (i : Fin (m + 1)) (c : Str (m + 1)) (y : Str m) :
      ∑ j, snc y j * aff (if j = i then c else 0) y = snc y i * aff c y := by
    simp [apply_ite (aff · y), form 0]
  induction h using HasDegreeLEIn.induction with
  | const constant =>
    obtain ⟨c, value⟩ := exists_affine_coefficients (v := v) (.const constant)
    exact ⟨fun j => if j = Fin.last m then c else 0, fun x => by rw [one_term, snc_last, one_mul, ← value]⟩
  | add _ _ _ _ _ left right =>
    obtain ⟨⟨c, hc⟩, c', hc'⟩ := And.intro (left two) (right two)
    exact ⟨c + c', fun x => by simp only [Pi.add_apply, hc, hc', form, add_dotProduct, mul_add, Finset.sum_add_distrib]⟩
  | mul_coord _ _ i affine =>
    obtain ⟨c, value⟩ := exists_affine_coefficients (affine.mono (by omega))
    exact ⟨fun j => if j = i.castSucc then c else 0, fun x => by rw [one_term, snc_cast, ← value, mul_comm]⟩

variable [Complexity.Bits X] (hasBits : ∀ i : Idx X, ∃ j, ∀ x, v x j = bit i x)
include hasBits

/-- Here and below, the string `v x` contains all the bits of x. -/
theorem exists_input_coefficients (h : HasBitDegreeLE g 1) : ∃ c : Str (m + 1), ∀ x, g x = aff c (v x) :=
  exists_affine_coefficients <| h.comp_affine (g := id) fun i =>
    let ⟨j, same⟩ := hasBits i
    (HasDegreeLEIn.coord j).congr same

/-- `level base c y e` lists the values of level e on the input y, for the coefficients `base` and c. -/
theorem HasDepthAndWidth.on_strings (h : HasDepthAndWidth g D W) :
    ∃ base c o, ∀ x, g x = level (m := m) (w := W) base c (v x) D o := by
  obtain ⟨wire, affine, quadratic, o, rfl⟩ := h
  choose base first using fun i => exists_input_coefficients hasBits (affine i)
  choose c next using fun e i => exists_quadratic_coefficients (quadratic e i) le_rfl
  refine ⟨base, c, o, fun x => ?_⟩
  induction D generalizing o with
  | zero => exact first o x
  | succ e below =>
    rw [next, show flip (wire e) x = _ from funext below]
    exact (Split.sum_eq _ _).symm

/-- `nod A B i y` is the value of node i on the input y, where A holds the coefficients of the edge labels. -/
theorem HasBranchingProgram.on_strings (h : HasBranchingProgram g B) : ∃ A, ∀ x, g x = nod A B (Fin.last B) (v x) := by
  obtain ⟨A, p, affine, source, next, rfl⟩ := h
  choose c label using fun i j => exists_input_coefficients hasBits (affine i (j + 1))
  suffices ∀ x s (i : Fin (s + 1)), p i x = nod c s i (v x) from ⟨c, fun x => this x B (Fin.last B)⟩
  intro x s
  induction s with
  | zero => exact fun i => by rw [Fin.val_eq_zero i, source]; rfl
  | succ s earlier =>
    refine Fin.lastCases ?_ fun i => by rw [nod_cast]; exact earlier i
    rw [nod_last, Fin.val_last, next _ s.succ_pos, Finset.sum_apply, Finset.sum_range]
    simp only [Pi.mul_apply, earlier, label]

end Coefficients

/-- A function of at most one bit of the key is given by a position and a truth table. -/
theorem exists_position {g : Str a → F2} {s : Set (Fin a)} (one : s.Subsingleton) (h : DependsOn g s) :
    ∃ (p : ℕ) (φ : F2 → F2), ∀ k, g k = φ (nth (k := a) k p) := by
  obtain rfl | ⟨p, rfl⟩ := one.eq_empty_or_singleton
  · exact ⟨0, fun _ => g 0, fun k => h.empty k 0⟩
  · exact ⟨p, fun c => g fun _ => c, fun k => h fun _ same => same ▸ (dite_eq_left p.2 : nth (k := a) k p = k p).symm⟩

/-- A shallow function in the sense of the statements is one in the sense of the general construction. -/
theorem ShallowWeakPRFExists.on_strings (h : ShallowWeakPRFExists n w D (2 ^ L) (1 / 2 ^ L)) :
    Generic.ShallowWeakPrf n w D L := by
  obtain ⟨a, ha, b, hb, f, depth, program, Coins, _, _, H, isLocal, secure⟩ := h
  -- Join the key and the point, and number the coins.
  let join : Str a × Str b ≃ Str (a + b) := Fin.appendEquiv a b
  obtain ⟨f, rfl⟩ : ∃ f' : Str (a + b) → F2, f' ∘ join = f := join.injective.surjective_comp_right f
  obtain ⟨r, ⟨coins⟩⟩ := exists_fin_equiv Coins
  have hasBits : ∀ i : Idx (Str a × Str b), ∃ j, ∀ x, join x j = bit i x
    | .inl i => ⟨Fin.castAdd b i.1, fun _ => Fin.append_left ..⟩
    | .inr i => ⟨Fin.natAdd a i.1, fun _ => Fin.append_right ..⟩
  obtain ⟨base, c, o, layers⟩ := depth.on_strings hasBits
  obtain ⟨A, paths⟩ := program.on_strings hasBits
  refine ⟨a, b, f, ha, hb, ⟨base, c, o, join.surjective.forall.2 layers⟩, ⟨A, join.surjective.forall.2 paths⟩, r,
    fun ρ => H (coins ρ), fun ρ i j => let ⟨_, one, depends⟩ := isLocal (coins ρ) i j; exists_position one depends, ?_⟩
  refine (indist_iff_lists ((enum_finRange _).pairs (enum_bits a))
    (((enum_finRange _).pairs (enum_bits a)).pairs (enum_bits _)) _ _ _).1 ?_
  have flat := ((pseudorandomGiven_law_iff _ _).1 secure).map_proj
    (f := fun y => Sum.elim (fun p : Fin _ × Fin b => y.1 p.1 p.2) y.2) (by fun_prop)
  rw [law_map, law_map, ← law_equiv (coins.prodCongr (.refl _)),
    ← law_equiv ((coins.prodCongr (.refl _)).prodCongr (.refl _))] at flat
  rw [cast_inv, Bridge.append_fun]
  exact flat

/-! ## From the form of the proof to that of the statements -/

section
variable {f : Str a × Str b → F2}

theorem degree_le_one_of_isAffine (h : Pke.IsAffine f) : HasBitDegreeLE f 1 := by
  refine (Submodule.span_le (p := lowDegreeIn (flip bit) 1)).2 ?_ (h ())
  rintro _ (rfl | ⟨i, rfl⟩ | ⟨c, rfl⟩)
  exacts [HasDegreeLEIn.const 1, HasDegreeLEIn.coord (v := flip (bit (α := Str a × Str b))) i, HasDegreeLEIn.const c]

/-- A tower is a quadratic circuit with at most W wires on each level. -/
theorem hasDepthAndWidth_of_hasTower (h : Pke.Split.HasTower f D W) : HasDepthAndWidth f D W := by
  obtain ⟨Wire, _, v, o, few, tower, rfl⟩ := h
  -- Repeat some wires, so that there are exactly W.
  obtain ⟨wire, onto⟩ : ∃ wire : Fin W → Wire, wire.Surjective :=
    Function.exists_surjective_iff.2 ⟨⟨fun _ => o⟩, Function.Embedding.nonempty_of_card_le (by simpa using few)⟩
  refine ⟨fun e => v e ∘ wire, fun i => degree_le_one_of_isAffine (tower.base _), fun e i => ?_, ?_⟩
  · have affine : ∀ g ∈ insert 1 (Set.range (v e)), HasDegreeLEIn (flip (v e ∘ wire)) g 1 :=
      Set.forall_mem_insert.2 ⟨.const 1, Set.forall_mem_range.2 (onto.forall.2 .coord)⟩
    refine (Submodule.span_le (p := lowDegreeIn (flip (v e ∘ wire)) 2)).2 ?_ (tower.step e (wire i))
    rintro _ ⟨_, left, _, right, rfl⟩
    exact (affine _ left).mul (affine _ right)
  · exact (onto o).imp fun _ => congrArg (v D)

theorem hasBranchingProgram_of_hasProg (h : Pke.HasProg f B) : HasBranchingProgram f B := by
  obtain ⟨A, affine, paths⟩ := Pke.hasProg_iff_pathSum.1 h
  -- Beyond node B, all labels and nodes are zero.
  refine ⟨fun i j => if h : i < B + 1 ∧ j < B + 1 then A ⟨i, h.1⟩ ⟨j, h.2⟩ else 0,
    fun j => if h : j < B + 1 then fun x => Pke.nodeSum (A · · x) ⟨j, h⟩ else 0, fun i j => ?_, ?_, fun j pos => ?_,
    (dite_eq_left B.lt_succ_self).trans (funext paths).symm⟩
  · dsimp only
    split
    exacts [degree_le_one_of_isAffine (affine _ _), HasDegreeLEIn.const 0]
  · exact (dite_eq_left B.succ_pos).trans (funext fun _ => Pke.nodeSum_zero _)
  by_cases inside : j < B + 1
  · lift j to Fin (B + 1) using inside
    funext x
    rw [← Nat.Iio_eq_range, ← Fin.map_valEmbedding_Iio, Finset.sum_map]
    simpa [Fin.is_le] using Pke.nodeSum_of_ne (A · · x) (Fin.pos_iff_ne_zero.1 pos)
  · simp only [inside, and_false, dite_false, mul_zero, Finset.sum_const_zero]

end

/-- A shift is a constant, or one bit of the key plus a constant. -/
theorem exists_dependsOn_of_isShift {g : Str a → F2} (h : Pke.IsShift g) : ∃ s, s.Subsingleton ∧ DependsOn g s := by
  obtain ⟨_, ⟨i, rfl⟩ | ⟨_, rfl⟩, c, value⟩ := h ()
  · exact ⟨{i.1}, Set.subsingleton_singleton, fun x y same =>
      (value x).trans ((congrArg (· + c) (same i.1 rfl)).trans (value y).symm)⟩
  · exact ⟨∅, Set.subsingleton_empty, fun x y _ => (value x).trans (value y).symm⟩

/-- The function that a local generator supplies is shallow in the sense of the statements. -/
theorem shallow_of_hasWeakPrf (h : Pke.WeakPrfs.Lin.HasWeakPrf n w D L) :
    ShallowWeakPRFExists n w D (2 ^ L) (1 / 2 ^ L) := by
  obtain ⟨a, b, f, ha, hb, tower, program, weak⟩ := h
  obtain ⟨Coins, _, _, H, shift, secure⟩ := weak.of_card_le (A' := Fin (2 ^ (4 * n + 3))) (by simp)
  refine ⟨a, ha, b, hb, _, hasDepthAndWidth_of_hasTower tower, hasBranchingProgram_of_hasProg program, Coins, ‹_›, ‹_›,
    H, fun ρ i j => exists_dependsOn_of_isShift fun _ => shift ρ ⟨i, j, ()⟩, (pseudorandomGiven_law_iff _ _).2 ?_⟩
  -- The two notions of indistinguishability agree on plain strings.
  have flat := (indist_iff_foundations _ _ _).2 <| secure.map_proj
    (f := fun y => Sum.elim (fun p : Fin _ × Fin b => y.1 p.1 p.2) y.2) (by fun_prop)
  exact (flat.map_proj (f := fun y => (fun i j => y (.inl (i, j)), fun i => y (.inr i))) (by fun_prop)).mono le_rfl
    (by simp)

end ThreeXors.Paper
