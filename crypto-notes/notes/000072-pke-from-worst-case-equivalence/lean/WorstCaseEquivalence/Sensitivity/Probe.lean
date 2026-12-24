import WorstCaseEquivalence.Background.UniformNumbers
import WorstCaseEquivalence.Scheme.Efficiency
import WorstCaseEquivalence.Sensitivity.Form

/-!
# Sampling an entry of the sensitivity (Section 8.4)

Each entry of `H` is the mean of a weight times the answer of the test, for a random matrix and weight that can be drawn in
polynomial time. All numbers are integers, so there is no loss of precision to account for.
-/

noncomputable section
namespace WorstCaseEquivalence
open Complexity Cryptography Equiv Grid PermGroups

namespace Stripes
variable {n : ℕ} {Sub : Type} (S : Stripes n Sub) (T : Test n)

/-- Go to a random point of the path, add noise with the first cube confined to one of its two faces across the axis `p`, and
build a matrix around the displaced cell. The sign of the weight tells the face. -/
def pathProbe (D₁ D₂ : Sub) (c p : Position n) : Law (KeyMatrix n × ℤ) :=
  S.far.bind fun y => (upTo (n ^ 15 * S.width)).bind fun s =>
  (cube (Position n) S.width).bind fun z => (unif F2).bind fun face => (noise (Position n) S.width n).bind fun z' =>
  (S.cell D₁ D₂ (waypoint y c s + Function.update z p (face.val * (S.width + 1)) + z')).bind fun cell =>
  (matrixAround (S.planted D₁ D₂) cell).map fun A => (A, if s < y c then if face = 0 then -2 else 2 else 0)

theorem ex_pathProbe (D₁ D₂ : Sub) (c p : Position n) :
    ((S.pathProbe D₁ D₂ c p).ex fun x => x.2 * (T x.1).pr (· = 1)) = S.pathIntegral T D₁ D₂ c p := by
  simp only [pathProbe, pathIntegral, Law.ex_bind, Law.ex_map]
  refine Law.ex_congr _ fun y => Law.ex_congr _ fun s => ?_
  by_cases h : s < y c
  · simp only [ite_eq_left h, gradient, Grid.slope, iterate_blur, response, Law.pr_bind, Law.ex_bind, Law.ex_const_mul, ex_unif_F2]
    refine Law.ex_congr _ fun z => ?_
    simp only [show (0 : F2).val = 0 from rfl, show (1 : F2).val = 1 from rfl, ite_true, ite_eq_right (show (1 : F2) ≠ 0 by decide),
      Nat.cast_zero, Nat.cast_one, zero_mul, one_mul]
    push_cast
    ring
  · simp [h]

variable [MulAction (Perm (Fin n)) Sub] (G : Subgroup (Perm (Fin n))) (D₁ D₂ : Sub) (c p : Position n)

/-- A matrix and a weight for one entry of `H(D₁, D₂)`. -/
def probe : Law (KeyMatrix n × ℤ) :=
  (uniformIn G).bind fun g => (uniformIn G).bind fun g' => S.pathProbe (g • D₁) (g' • D₂) (g c.1, g' c.2) (g p.1, g' p.2)

/-- The weighted answer of the test has the right mean. -/
theorem ex_probe : ((S.probe G D₁ D₂ c p).ex fun x => x.2 * (T x.1).pr (· = 1)) = S.sensitivity T G D₁ D₂ c p := by
  simp only [probe, sensitivity, Law.ex_bind, ex_pathProbe]

variable {S G D₁ D₂ c p} in
theorem abs_weight_le {x : KeyMatrix n × ℤ} (h : x ∈ (S.probe G D₁ D₂ c p).support) : |x.2| ≤ 2 := by
  simp only [probe, pathProbe, Law.mem_support_bind, Law.mem_support_map] at h
  obtain ⟨_, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, rfl⟩ := h
  dsimp only
  split_ifs <;> decide

end Stripes

/-! ## Running time -/

variable {α α' : Type} {e : α → Tree} {e' : α' → Tree} {n w : α → ℕ} {Sub Y : α → Type} [∀ a, Coded (Sub a)] [∀ a, Coded (Y a)]
  {S : ∀ a, Stripes (n a) (Sub a)} {D₁ D₂ : ∀ a, Sub a} {c p : ∀ a, Position (n a)}

theorem PStripes.pull (h : PStripes e S) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : PStripes e' fun a => S (φ a) :=
  ⟨PTime.pull h.width φ hφ, h.cell.pull _ (hφ.ext_map _), h.far.pull φ hφ⟩

private theorem PStripes.papprox_cell {x : ∀ a, Shift (n a)} (h : PStripes e S) (h₁ : PTime e D₁) (h₂ : PTime e D₂)
    (hx : PTime e fun a i => Binary.mk (x a i)) : PApprox e fun a => (S a).cell (D₁ a) (D₂ a) (x a) :=
  h.cell.pull (fun a => ⟨a, D₁ a, D₂ a, fun i => Binary.mk (x a i)⟩) (h₁.pair (h₂.pair hx)).ptree_ext

/-- A displacement is drawn in binary, and then used. -/
private theorem papprox_bind_shift {μ : ∀ a, Law (Shift (n a))} {f : ∀ a, Shift (n a) → Law (Y a)}
    (hμ : PApprox e fun a => (μ a).map fun y i => Binary.mk (y i))
    (hf : PApprox (ext e fun a => Position (n a) → Binary ℤ) fun p => f p.1 fun i => (p.2 i).val) :
    PApprox e fun a => (μ a).bind (f a) :=
  hμ.bind (f := fun a (y : Position (n a) → Binary ℤ) => f a fun i => (y i).val) hf

private theorem papprox_upTo (hw : BTime e w) : PApprox e fun a => (upTo (w a)).map Binary.mk :=
  (papprox_uniform_binary hw).map (f := fun _ (s : Binary ℕ) => Binary.mk (s.val : ℤ)) (by polytime)

private theorem papprox_bind_upTo {f : ∀ a, ℤ → Law (Y a)} (hw : BTime e w)
    (hf : PApprox (ext e fun _ => Binary ℤ) fun p => f p.1 p.2.val) : PApprox e fun a => (upTo (w a)).bind (f a) :=
  (papprox_upTo hw).bind (f := fun a (s : Binary ℤ) => f a s.val) hf

private theorem papprox_cube (hn : PTime e n) (hw : BTime e w) :
    PApprox e fun a => (cube (Position (n a)) (w a)).map fun y i => Binary.mk (y i) :=
  ((papprox_upTo hw).iid (ι := fun a => Position (n a)) (by ptime)).congr fun _ => (Law.pi_map _ fun _ => Binary.mk).symm

private theorem papprox_noise {k : α → ℕ} (hn : PTime e n) (hw : BTime e w) (hk : PTime e k) :
    PApprox e fun a => (noise (Position (n a)) (w a) (k a)).map fun y i => Binary.mk (y i) :=
  (((papprox_cube hn hw).iid (.fin hk)).map (f := fun a z (p : Position (n a)) => Binary.mk (∑ i, (z i p).val))
    (by polytime)).congr fun a => by rw [Law.iid, Law.pi_map]; rfl

open scoped Scheme in
private theorem papprox_matrixAround {planted : ∀ a, Law (Cell (n a))} {cell : ∀ a, Cell (n a)} (hn : PTime e n)
    (hp : PApprox e planted) (hc : PTime e cell) : PApprox e fun a => matrixAround (planted a) (cell a) := by
  unfold matrixAround hybridCells ofCells Place.number splitRow
  simp only [Equiv.trans_apply, finCongr_apply]
  polytime

private theorem papprox_pathProbe (hn : PTime e n) (hS : PStripes e S) (h₁ : PTime e D₁) (h₂ : PTime e D₂) (hc : PTime e c)
    (hp : PTime e p) : PApprox e fun a => (S a).pathProbe (D₁ a) (D₂ a) (c a) (p a) := by
  have hw := hS.width
  have planted : PApprox e fun a => (S a).planted (D₁ a) (D₂ a) :=
    papprox_bind_shift (papprox_noise hn hw hn.succ) (PStripes.papprox_cell (by ptime) (by ptime) (by ptime) .var)
  refine papprox_bind_shift hS.far <| papprox_bind_upTo (by polytime) <|
    papprox_bind_shift (papprox_cube (by ptime) (by polytime)) <|
    .bind (by ptime) <| papprox_bind_shift (papprox_noise (by ptime) (by polytime) (by ptime)) <|
    .bind (PStripes.papprox_cell (by ptime) (by ptime) (by ptime) ?_) <|
      .map (papprox_matrixAround (by ptime) (by ptime) .var) ?_
  · simp only [Pi.add_apply, waypoint, Function.update_apply]
    polytime
  · polytime

theorem papprox_probe [∀ a, MulAction (Perm (Fin (n a))) (Sub a)] {G : ∀ a, Subgroup (Perm (Fin (n a)))} (hn : PTime e n)
    (hG : PTime e G) (act : PAct e (fun a => Fin (n a)) Sub) (hS : PStripes e S) (h₁ : PTime e D₁) (h₂ : PTime e D₂)
    (hc : PTime e c) (hp : PTime e p) : PApprox e fun a => (S a).probe (G a) (D₁ a) (D₂ a) (c a) (p a) := by
  refine .bind (by ptime) <| .bind (by ptime) <| papprox_pathProbe ?_ ?_ ?_ ?_ ?_ ?_ <;> polytime

end WorstCaseEquivalence
