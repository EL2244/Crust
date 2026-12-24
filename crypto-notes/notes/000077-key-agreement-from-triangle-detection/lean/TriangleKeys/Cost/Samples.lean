import TriangleKeys.Cost.Sums
import TriangleKeys.Models
import Shared.Complexity.WordRAM.Random
import Shared.Probability.Basic

/-!
# Building algorithms

An algorithm is described as an exact mathematical function or distribution. The rules here put it together from local steps
and from calls of other algorithms. They add up the negligible errors of the parts, so that the descriptions can ignore them.
-/

namespace TriangleKeys
open Filter

variable {m : Model} {X Y Z I : ℕ → Type} [∀ n, Written (X n)] [∀ n, Written (Y n)] [∀ n, Written (Z n)]
  [∀ n, Written (I n)] [∀ n, Finite (I n)] {a b c s t : ℝ} {N : ℕ → ℕ} {A A' : ∀ n, X n → Law (Y n)} {f f' : ∀ n, X n → Y n}

/-! ## Exact costs -/

theorem HasCost.mono {S T : ℕ → ℝ} (h : HasCost m S A) (le : ∀ᶠ n in atTop, S n ≤ T n) : HasCost m T A := by
  cases m with
  | circuits explicit =>
    obtain ⟨C, printed, computes⟩ := h
    exact ⟨C, printed, (computes.and le).mono fun _ h => ⟨h.1.1.trans h.2, h.1.2⟩⟩
  | programs =>
    obtain ⟨M, computes⟩ := h
    exact ⟨M, (computes.and le).mono fun _ h x => (h.1 x).mono (Nat.floor_mono h.2)⟩

theorem HasCost.hasExponent (h : HasCost m (· ^ a) A) : HasExponent m a A := ⟨_, .power a, h⟩

namespace HasExponent

theorem hasCost (h : HasExponent m a A) (lt : a < b) : HasCost m (· ^ b) A :=
  let ⟨_, growth, cost⟩ := h
  cost.mono (growth.eventually_le lt)

theorem mono (h : HasExponent m a A) (le : a ≤ b) : HasExponent m b A := h.imp fun _ => And.imp_left (·.mono le)

theorem implemented (h : HasExponent m a A) : Implemented m a A := ⟨A, _, h, .zero, .of_forall fun _ _ => .refl _⟩

end HasExponent

/-- A local map costs the size of its result times the number of terms in its formula. -/
theorem HasExponent.of_local [hX : Sized X s] [hY : Sized Y t] (h : Local (a - t) f := by locality)
    (le : max s t ≤ a := by exponents) : HasExponent m a fun n x => .pure (f n x) :=
  let ⟨_, formula, spec⟩ := h.known.formula (sub_nonneg.2 (le_of_max_le_right le))
  .of_formula (hX.mono (le_of_max_le_left le)) hY (le_of_max_le_right le) formula spec

/-! ## Costs up to a negligible error -/

/-- The model draws from `A n x` at cost `Õ(n ^ a)`, up to a negligible error. This cost covers the input and the output. -/
structure Samples (m : Model) (a : ℝ) (A : ∀ n, X n → Law (Y n)) : Prop where
  input : Sized X a
  output : Sized Y a
  implemented : Implemented m a A

/-- The model computes `f n x` at cost `Õ(n ^ a)`, except with negligible probability. -/
structure Computes (m : Model) (a : ℝ) (f : ∀ n, X n → Y n) : Prop where
  samples : Samples m a fun n x => .pure (f n x)

theorem Implemented.mono (h : Implemented m a A) (le : a ≤ b) : Implemented m b A :=
  let ⟨B, δ, cost, rest⟩ := h
  ⟨B, δ, cost.mono le, rest⟩

theorem Implemented.samples [hX : Sized X s] [hY : Sized Y t] (h : Implemented m b A) (le : max b (max s t) ≤ a := by exponents) :
    Samples m a A := by
  simp only [max_le_iff] at le
  exact ⟨hX.mono le.2.1, hY.mono le.2.2, h.mono le.1⟩

theorem Computes.of_local [Sized X s] [Sized Y t] (h : Local (a - t) f := by locality) (le : max s t ≤ a := by exponents) :
    Computes m a f :=
  ⟨(HasExponent.of_local h le).implemented.samples (max_le le_rfl le)⟩

/-- A step without long sums costs no more than its input and its output. -/
theorem Local.computes (h : Local 0 f) (hX : Sized X a) (hY : Sized Y a) : Computes m a f :=
  .of_local (s := a) (t := a) (sub_self a ▸ h) (max_self a).le

namespace Samples

theorem mono (h : Samples m b A) (le : b ≤ a := by exponents) : Samples m a A :=
  ⟨h.input.mono le, h.output.mono le, h.implemented.mono le⟩

theorem congr (h : Samples m a A) (eq : ∀ n x, A' n x = A n x) : Samples m a A' := (funext₂ eq : A' = A) ▸ h

theorem of_close {δ : ℕ → ℝ} (h : Samples m a A) (small : Negligible δ)
    (close : ∀ᶠ n in atTop, ∀ x, Close (δ n) (A n x) (A' n x)) : Samples m a A' :=
  let ⟨B, _, cost, small', close'⟩ := h.implemented
  ⟨h.input, h.output, B, _, cost, small'.add small, (close'.and close).mono fun _ h x => (h.1 x).trans (h.2 x)⟩

theorem andThen {B : ∀ n, Y n → Law (Z n)} (hA : Samples m a A) (hB : Samples m a B) :
    Samples m a fun n x => (A n x).bind (B n) :=
  let ⟨_, _, cost, small, close⟩ := hA.implemented
  let ⟨_, _, cost', small', close'⟩ := hB.implemented
  ⟨hA.input, hB.output, _, _, cost.bind hA.input hA.output hB.output cost', small.add small',
    (close.and close').mono fun _ h x => (h.1 x).bind_bind h.2⟩

theorem keep (h : Samples m a A) : Samples m a fun n x => (A n x).map fun y => (x, y) :=
  let ⟨_, _, cost, small, close⟩ := h.implemented
  ⟨h.input, (Sized.pair (hX := h.input) (hY := h.output)).mono (max_self a).le, _, _, cost.keep h.input h.output, small,
    close.mono fun _ h x => (h x).map _⟩

theorem bind {B : ∀ n, X n → Y n → Law (Z n)} (hA : Samples m a A) (hB : Samples m a fun n (p : X n × Y n) => B n p.1 p.2) :
    Samples m a fun n x => (A n x).bind (B n x) :=
  (hA.keep.andThen hB).congr fun _ _ => rfl

theorem map {g : ∀ n, X n → Y n → Z n} (hA : Samples m a A) (hg : Computes m a fun n (p : X n × Y n) => g n p.1 p.2) :
    Samples m a fun n x => (A n x).map (g n x) :=
  hA.bind (B := fun n x y => .pure (g n x y)) hg.samples

theorem comp {B : ∀ n, Y n → Law (Z n)} (hB : Samples m a B) (hf : Computes m a f) : Samples m a fun n x => B n (f n x) :=
  (hf.samples.andThen hB).congr fun _ _ => rfl

/-- Follow `A` by a local step, which sees the input and the result. -/
theorem step (hA : Samples m a A) (g : ∀ n, X n → Y n → Z n) [Sized Z t]
    (h : Local (a - t) fun n (p : X n × Y n) => g n p.1 p.2 := by locality) (le : t ≤ a := by exponents) :
    Samples m a fun n x => (A n x).map (g n x) :=
  have := hA.keep.output
  hA.map (.of_local (s := a) h (max_le le_rfl le))

/-- Call `B` on an argument that is computed locally. -/
theorem call {B : ∀ n, Y n → Law (Z n)} (hB : Samples m b B) (f : ∀ n, X n → Y n) [hX : Sized X s] (h : Local 0 f := by locality)
    (le : max s b ≤ a := by exponents) : Samples m a fun n x => B n (f n x) :=
  have hB := hB.mono (le_of_max_le_right le)
  hB.comp (h.computes (hX.mono (le_of_max_le_left le)) hB.input)

theorem prod {B : ∀ n, X n → Law (Z n)} (hA : Samples m a A) (hB : Samples m a B) :
    Samples m a fun n x => (A n x).prod (B n x) := by
  have := hA.input
  have := hA.output
  have := hB.output
  have second : Samples m a fun n (p : X n × Y n) => B n p.1 := hB.call fun n (p : X n × Y n) => p.1
  exact hA.bind (B := fun n x y => (B n x).map fun z => (y, z)) (second.step fun _ p z => (p.2, z))

private theorem batch (hN : Param N c) (h : Samples m b A) :
    Samples m (c + b) fun n (x : Fin (N n) → X n) => Law.pi fun i => A n (x i) :=
  let ⟨B, _, cost, small, close⟩ := h.implemented
  ⟨.table (hY := h.input), .table (hY := h.output), _, _, cost.batch h.input h.output hN, small.poly_mul hN.polyBounded,
    close.mono fun _ h x => by simpa using Close.pi fun i => h (x i)⟩

/-- Call `B` once for each index, with independent coins. -/
theorem each {B : ∀ n, Y n → Law (Z n)} (hB : Samples m b B) (f : ∀ n, X n → I n → Y n) [Sized X s] [hI : Index I c]
    (h : Local 0 f := by locality) (le : max s (c + b) ≤ a := by exponents) :
    Samples m a fun n x => Law.pi fun i => B n (f n x i) := by
  have := hB.input
  have := hB.output
  have enough := le_of_max_le_right le
  have inOrder := (hB.batch hI.card).call (fun n x k => f n x (enumerate (I n) k)) (le := le)
  refine (inOrder.step fun n _ results (i : I n) => results ⟨rank i, rank_lt i⟩).congr fun n x => ?_
  refine .trans ?_ (Law.pi_map_comp (fun k => B n (f n x (enumerate (I n) k))) (enumerate (I n)).symm.injective).symm
  simp only [Equiv.apply_symm_apply]

/-- A uniform element of a type that amounts to the strings of some length. -/
protected theorem unif [∀ n, Finite (Y n)] [∀ n, Nonempty (Y n)] [∀ n, Full (Y n)] [Sized X s] [hY : Sized Y t]
    (le : max s t ≤ a := by exponents) : Samples m a fun n (_ : X n) => unif (Y n) := by
  have coins : Samples m t fun n (_ : Unit) => unif (Str (length (Y n))) := (HasExponent.coins hY.param).implemented.samples
  have decode : Local 0 fun n x => (Full.bits (Y n)).symm x := .ofBits .id
  exact ((coins.andThen (decode.computes coins.output hY).samples).call (fun n (_ : X n) => ()) (le := le)).congr fun n _ =>
    (law_bijective (Full.bits (Y n)).symm.bijective).symm

private theorem _root_.TriangleKeys.Sized.resize (h : Sized X b) (hN : Param N a) (large : Large N) :
    Sized (fun n => X (N n)) (a * b) :=
  ⟨Complexity.PTime.pull h.param.time (fun n : Complexity.Binary ℕ => ⟨N n.val⟩) hN.time, mul_nonneg hN.nonneg h.nonneg,
    h.param.growth.comp hN.growth large.tendsto h.nonneg⟩

/-- Call an algorithm at another size. -/
theorem resize (h : Samples m b A) (hN : Param N a) (large : Large N) : Samples m (a * b) fun n => A (N n) :=
  let ⟨_, _, cost, small, close⟩ := h.implemented
  ⟨h.input.resize hN large, h.output.resize hN large, _, _, cost.resize h.input h.output hN large.tendsto,
    large.negligible small, large.tendsto.eventually close⟩

end Samples

namespace Computes

theorem mono (h : Computes m b f) (le : b ≤ a := by exponents) : Computes m a f := ⟨h.samples.mono le⟩

theorem congr (h : Computes m a f) (eq : ∀ n x, f' n x = f n x) : Computes m a f' := (funext₂ eq : f' = f) ▸ h

theorem comp {g : ∀ n, Y n → Z n} (hg : Computes m a g) (hf : Computes m a f) : Computes m a fun n x => g n (f n x) :=
  ⟨hg.samples.comp hf⟩

theorem pair {g : ∀ n, X n → Z n} (hf : Computes m a f) (hg : Computes m a g) : Computes m a fun n x => (f n x, g n x) :=
  ⟨hf.samples.prod hg.samples⟩

/-- Follow `f` by a local step, which sees the input and the result. -/
theorem step (hf : Computes m a f) (g : ∀ n, X n → Y n → Z n) [Sized Z t]
    (h : Local (a - t) fun n (p : X n × Y n) => g n p.1 p.2 := by locality) (le : t ≤ a := by exponents) :
    Computes m a fun n x => g n x (f n x) :=
  ⟨hf.samples.step g h le⟩

/-- Call `g` on an argument that is computed locally. -/
theorem call {g : ∀ n, Y n → Z n} (hg : Computes m b g) (f : ∀ n, X n → Y n) [Sized X s] (h : Local 0 f := by locality)
    (le : max s b ≤ a := by exponents) : Computes m a fun n x => g n (f n x) :=
  ⟨hg.samples.call f h le⟩

/-- Call `g` once for each index. -/
theorem each {g : ∀ n, Y n → Z n} (hg : Computes m b g) (f : ∀ n, X n → I n → Y n) [Sized X s] [Index I c]
    (h : Local 0 f := by locality) (le : max s (c + b) ≤ a := by exponents) : Computes m a fun n x i => g n (f n x i) :=
  ⟨(hg.samples.each f h le).congr fun _ _ => (Law.pi_pure _).symm⟩

theorem resize (h : Computes m b f) (hN : Param N a) (large : Large N) : Computes m (a * b) fun n => f (N n) :=
  ⟨h.samples.resize hN large⟩

/-- A loop of `Õ(1)` local steps, which runs through the states `state n x 0`, `state n x 1`, and so on. -/
theorem loop (rounds : Param N 0) [Sized Y t] (state : ∀ n, X n → ℕ → Y n) (next : ∀ n, ℕ → Y n → Y n)
    (start : Computes m a fun n x => state n x 0) (spec : ∀ n x, ∀ k < N n, state n x (k + 1) = next n k (state n x k))
    (h : Local (a - t) fun n (p : Fin (N n + 1) × Y n) => next n p.1.val p.2 := by locality) (le : t ≤ a := by exponents) :
    Computes m a fun n x => state n x (N n) := by
  let round (n) (p : Fin (N n + 1) × Y n) := (Fin.ofNat (N n + 1) (p.1.val + 1), next n p.1.val p.2)
  have follows (n x) : ∀ k ≤ N n, (round n)^[k] (Fin.ofNat _ 0, state n x 0) = (Fin.ofNat _ k, state n x k) := fun k le => by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih (by omega), spec n x k le]
      simp only [round, Fin.val_ofNat, Nat.mod_eq_of_lt (show k < N n + 1 by omega)]
  have := start.samples.input
  have isLocal : Local (a - t) round := Local.pair (by locality) h
  have sized : Sized (fun n => Fin (N n + 1) × Y n) t := Sized.pair.mono (by exponents)
  have all : Computes m a fun n p => (round n)^[N n] p :=
    ⟨((HasExponent.of_local isLocal).iterate (sized.mono le) rounds).implemented.samples⟩
  exact ((all.comp (start.step fun n _ y => (Fin.ofNat (N n + 1) 0, y))).step fun _ _ p => p.2).congr fun n x => by
    rw [follows n x _ le_rfl]

end Computes
end TriangleKeys
