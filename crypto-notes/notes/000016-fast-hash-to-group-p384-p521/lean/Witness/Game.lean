import Proof.Game.Lower
import Proof.Game.Eager
import Proof.Claims.Derive
import Witness.GameValues

/-! # The definition of indifferentiability, from both sides -/
namespace HashToGroup.Game
open Proof
open Values

variable {M X Y : Type} [DecidableEq M] [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]

theorem advantage_le_one (f : X → Y) (S : Simulator M X Y) (D : Distinguisher M X Y) : advantage f S D ≤ 1 := by
  have a := accept_mem D (realWorld f) fun _ => none
  have b := accept_mem D (idealWorld S) (S.init, fun _ => none)
  rw [advantage, abs_le]; constructor <;> linarith [a.1, a.2.1, b.1, b.2.1]

theorem out_of_asks_zero {Q α σ τ : Type} {A : Q → Type} (O : Oracle Q A σ) (O' : Oracle Q A τ) (s t) :
    ∀ P : Prog Q A α, P.Asks 0 → P.out O s = P.out O' t
  | .ret _, _ => by rw [out_ret, out_ret]
  | .ask _ _, h => h.elim
  | .rand _ k, h => by
    rw [out_rand, out_rand]; exact congrArg _ (funext fun ω => out_of_asks_zero O O' s t (k ω) (h ω))

theorem advantage_of_asks_zero (f : X → Y) (S : Simulator M X Y) {D : Distinguisher M X Y} (h : D.Asks 0) :
    advantage f S D = 0 :=
  abs_eq_zero.2 (sub_eq_zero.2 (congrArg pr (out_of_asks_zero _ _ _ _ D h)))

/-- The oracle that also counts its questions. -/
noncomputable def counting {Q σ : Type} {A : Q → Type} (O : Oracle Q A σ) : Oracle Q A (σ × ℕ) := fun q s =>
  (O q s.1).map fun r => (r.1, r.2, s.2 + 1)

/-- A program within its budget puts no more questions to any oracle. -/
theorem asks_counts {Q α σ : Type} {A : Q → Type} (O : Oracle Q A σ) (P : Prog Q A α) (q : ℕ) (h : P.Asks q) (s n r)
    (hr : r ∈ (P.run (counting O) (s, n)).support) : r.2.2 ≤ n + q := by
  induction P generalizing q s n with
  | ret a => simp only [Prog.run, PMF.mem_support_pure_iff] at hr; simp [hr]
  | rand p k ih =>
    obtain ⟨ω, -, hω⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact ih ω q (by cases q <;> exact h ω) s n hω
  | ask m k ih =>
    cases q with
    | zero => exact h.elim
    | succ q =>
      simp only [Prog.run, counting, PMF.bind_map] at hr
      obtain ⟨a, -, ha⟩ := (PMF.mem_support_bind_iff ..).1 hr
      exact (ih a.1 q (h _) _ _ ha).trans (by omega)

/-- The constant map on one bit has error 1/2, and no simulator does better. -/
theorem constant_half : Indifferentiable (fun _ => true) toss (1 / 2) :=
  indifferentiable_of_sampler _ _ distances.2.1.le

theorem constant_not_less : ¬∃ S : Simulator Bool Bool Bool, Indifferentiable (fun _ => true) S (1 / 4) :=
  fun ⟨S, h⟩ => by
    have a := const_distinguishable (X := Bool) true true S
    have b := h 1 _ a.1
    rw [a.2] at b; norm_num at b

/-- A bijection has error 0 with the simulator that inverts it, and not with one that ignores its oracle. -/
theorem identity_zero : Indifferentiable id echo 0 := indifferentiable_of_sampler _ _ distances.2.2.le

theorem identity_not_toss : ¬Indifferentiable id toss (1 / 5) := fun h => by
  have a : advantage id toss thenConstruction = 1 / 2 := by evaluate
  have b := h 2 thenConstruction fun _ _ => trivial
  rw [a] at b; norm_num at b

/-- The simulator that passes on the answer of its oracle, except at step n. -/
abbrev late (n : ℕ) : Simulator Bool Bool Bool := ⟨ℕ, 0, fun m i => .ask m fun y => .ret (if i = n then !y else y, i + 1)⟩

/-- The bound grows with the number of questions, and not faster. -/
theorem late_three : ¬Indifferentiable id (late 2) (3 / 10) := fun h => by
  let D : Test := .ask (.inl true) fun x => .ask (.inl true) fun _ => .ask (.inl true) fun x' => .ret (x == x')
  have a : advantage id (late 2) D = 1 := by simp only [D]; evaluate
  have b := h 3 D fun _ _ _ => trivial
  rw [a] at b; norm_num at b

theorem late_five : ¬Indifferentiable id (late 4) (19 / 100) := fun h => by
  let D : Test := .ask (.inl true) fun x => .ask (.inl true) fun _ => .ask (.inl true) fun _ =>
    .ask (.inl true) fun _ => .ask (.inl true) fun x' => .ret (x == x')
  have a : advantage id (late 4) D = 1 := by simp only [D]; evaluate
  have b := h 5 D fun _ _ _ _ _ => trivial
  rw [a] at b; norm_num at b

/-- Every bijection has error 0 with one question a step, multiplication of a base point by a number among
them: there the simulator takes logarithms. -/
theorem bijection_zero (e : X ≃ Y) : Indifferentiable (M := M) e (samplerSim fun y (_ : Unit) => e.symm y) 0 := by
  classical
  refine indifferentiable_of_sampler _ _ (le_of_eq ?_)
  rw [jointDist, Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_, mul_zero]
  by_cases h : e x = y
  · subst h; simp [Fintype.card_congr e]
  · simp [h, show ¬e.symm y = x from fun h' => h (by simp [← h'])]

/-- The distance of the joint laws is at least that of the map, and at most twice the error. -/
theorem tv_le_jointDist {Ω : Type} [Fintype Ω] [Nonempty Ω] (f : X → Y) (S : Y → Ω → X) : tv f ≤ jointDist f S :=
  (exists_simulator_iff (M := Unit) f _).1 ⟨_, indifferentiable_of_sampler S f le_rfl⟩

theorem jointDist_le_two_mul [Nonempty M] {Ω : Type} [Fintype Ω] [Nonempty Ω] {f : X → Y} {S : Y → Ω → X} {ε : ℝ}
    (h : Indifferentiable (M := M) f (samplerSim S) ε) : jointDist f S ≤ 2 * ε := by
  obtain ⟨a, b⟩ := advantage_eq_jointDist f S (Classical.arbitrary M)
  exact b ▸ h 2 _ a

/-- The answers of the construction read through π. -/
def readReply {I Z : Type} {R : I → Type} (π : Z → Y) : (q : I ⊕ M) → Reply R M Z q → Reply R M Y q
  | .inl _ => id
  | .inr _ => π

omit [DecidableEq M] [Fintype Y] [Nonempty Y] in
/-- A game that reads the answers through π respects every relation under which π is constant. -/
theorem respects_rename {I Z : Type} {R : I → Type} {r : Z → Z → Prop} {π : Z → Y} (h : ∀ z z', r z z' → π z = π z')
    (G : SecurityGame R M Y) :
    Respects r (G.rename id (readReply π)) := by
  induction G with
  | ret a => trivial
  | rand p k ih => exact ih
  | ask q k ih =>
    cases q with
    | inl c => exact ih
    | inr m => exact ⟨fun z z' e => by simp only [readReply, h z z' e], fun z => ih _⟩

end HashToGroup.Game

namespace HashToGroup
open Standards Sp800186 HashToGroup.Game

variable {p : ℕ} [NeZero p] [GF.OddPrime p] (E : Weierstrass (GF p)) [E.Smooth]

/-- A game that reads triples as X/Z, Y/Z treats all triples of a point alike. -/
theorem respects_affine {I M : Type} {R : I → Type} (G : SecurityGame R M (Option (GF p × GF p))) :
    Respects (fun T T' => ∃ P, Represents E T P ∧ Represents E T' P) (G.rename id (readReply affine)) :=
  respects_rename (by rintro _ _ ⟨_, a, b⟩; exact a.affine_eq.trans b.affine_eq.symm) G

/-- A game that looks at a coordinate does not. -/
theorem not_respects : ¬Respects (R := fun _ : Unit => Unit) (fun T T' => ∃ P, Represents E T P ∧ Represents E T' P)
    (.ask (.inr ()) fun T : Triple p => .ret (T.2.1 = 1)) := fun h => by
  have two : (-1 : GF p) ≠ 1 := fun e => GF.two_ne_zero' (p := p) (by linear_combination -e)
  have := h.1 (0, 1, 0) (0, -1, 0) ⟨0, ⟨rfl, one_ne_zero, rfl⟩, rfl, neg_ne_zero.2 one_ne_zero, rfl⟩
  simp [two] at this

/-- The hypotheses of separation hold for two tags of one byte. -/
theorem tags : Function.Injective (fun m : List Byte => 1 :: m) ∧ Function.Injective (fun m : List Byte => 2 :: m) ∧
    ∀ m m' : List Byte, 1 :: m ≠ 2 :: m' :=
  ⟨List.cons_injective, List.cons_injective, fun _ _ e => absurd (List.cons.inj e).1 (by decide)⟩

theorem order_of_ne_zero {n : ℕ} (hn : n.Prime) (h : N E = n) {G : E.Point} (hG : G ≠ 0) :
    Fintype.card E.Point = n ∧ addOrderOf G = n :=
  ⟨Fintype.card_eq_nat_card.trans h, ((Nat.dvd_prime hn).1 (h ▸ addOrderOf_dvd_natCard G)).resolve_left
    fun e => hG (AddMonoid.addOrderOf_eq_one_iff.1 e)⟩

/-- Every point but the identity is a base for logarithms. -/
theorem bases : (∀ G : E384.Point, G ≠ 0 → Fintype.card E384.Point = P384.n ∧ addOrderOf G = P384.n) ∧
    ∀ G : E521.Point, G ≠ 0 → Fintype.card E521.Point = P521.n ∧ addOrderOf G = P521.n :=
  ⟨fun _ => order_of_ne_zero _ P384.valid.prime Claim.order.1,
    fun _ => order_of_ne_zero _ P521.valid.prime Claim.order.2.1⟩

end HashToGroup
