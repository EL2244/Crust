import OneWayActions.Actions.Basic
import OneWayActions.LinearGroups.Elementary
import Shared.Complexity.Boolean.GateSets

/-!
# Actions and subgroups that meet the definitions, and some that fail them

An action with a fixed point is not one-way. An action on one orbit is pseudorandom on one sample for free, which is why the
theorems bound the mass of the orbits, but it need not be so on two. An action that leaves a fair bit in view is not
pseudorandom. Permutation matrices and block triangular matrices form easy subgroups, and the whole linear group is not
easy.
-/

noncomputable section
namespace OneWayActions
open Complexity Cryptography Matrix

variable {O : Oracle} {S : ℝ}

/-- A circuit need not ask the oracle. -/
theorem Oracle.hasCircuit_of_binary {ι : Type} {f : (ι → Bool) → Bool} {s : ℕ} (h : InSize .binary f s) (le : s ≤ S) :
    O.HasCircuit S fun x (_ : Unit) => f x :=
  (MapInSize.mono h (Nat.le_floor le)).mono_gates fun _ => .inl

/-- One gate compares two bits. -/
theorem inSize_beq {ι : Type} (i j : ι) : InSize .binary (fun x => x i == x j) 1 :=
  InSize.op (s := 0) (s' := 0) (· == ·) (.input i) (.input j)

namespace Action
variable {G : Type} [Group G] [Finite G] {A : Action G}

/-! ## One-wayness -/

/-- The attacker can always name the identity, so a one-way action rarely fixes a point that can be drawn. -/
theorem OneWay.pr_fixes_le [Bits G] (hard : A.OneWay O S) {x : Str A.length} (mem : x ∈ A.points.support) :
    ((unif G).pr fun g => A.act g x = x) ≤ 1 / S :=
  le_trans (Law.pr_mono (unif G) fun g fixes => ⟨1, rfl, by simpa using fixes.symm⟩)
    (hard.2 x mem _ (MapInSize.wiring fun j => .inr (bitsOf (1 : G) j)))

/-- In particular, an action with a fixed point that can be drawn is not one-way. -/
theorem not_oneWay_of_fixed [Bits G] {x : Str A.length} (mem : x ∈ A.points.support) (fixed : ∀ g, A.act g x = x)
    (large : 1 < S) : ¬A.OneWay O S := fun hard => by
  have := hard.pr_fixes_le mem
  rw [Law.pr_eq_one _ fixed, le_div_iff₀ (by linarith)] at this
  linarith

/-! ## Pseudorandomness -/

/-- On one orbit, a sample is two independent points. -/
theorem pseudorandom_of_one_orbit {x : Str A.length} (one : A.orbitMass x = 1) (pos : 0 < S) : A.Pseudorandom O S := by
  have same : A.sample A.points = A.points.prod A.points := by
    refine Law.bind_congr_support _ fun y mem => ?_
    obtain ⟨h, rfl⟩ := Law.pr_eq_one_iff.1 one y mem
    rw [points_eq_law one, law_map]
    simp only [← Equiv.Perm.mul_apply, ← map_mul]
    exact law_comp (law_mul_right h) fun g => (A.act h x, A.act g x)
  intro D _
  rw [same, sub_self, abs_zero]
  positivity

/-- If the action keeps a bit of the point, and that bit is fair, then one gate has advantage 1/2. -/
theorem not_pseudorandom_of_kept_bit (i : Fin A.length) (kept : ∀ g x, A.act g x i = x i)
    (fair : A.points.pr (· i = 1) = 1 / 2) (large : 2 < S) : ¬A.Pseudorandom O S := fun hard => by
  have bound := hard _ (Oracle.hasCircuit_of_binary (inSize_beq (.inl ⟨i, ()⟩) (.inr ⟨i, ()⟩)) (by push_cast; linarith))
  have real : ((A.sample A.points).pr fun p : Str A.length × Str A.length =>
      (decide (p.1 i = 1) == decide (p.2 i = 1)) = true) = 1 := by
    simp [sample, kept]
  have ideal : ((A.points.prod A.points).pr fun p : Str A.length × Str A.length =>
      (decide (p.1 i = 1) == decide (p.2 i = 1)) = true) = 1 / 2 := by
    rw [Law.pr_prod, ← A.points.ex_const (1 / 2)]
    refine Law.ex_congr _ fun x => ?_
    by_cases bit : x i = 1
    · simpa [bit] using fair
    · have : A.points.pr (fun y => ¬y i = 1) = 1 / 2 := by rw [Law.pr_not, fair]; norm_num
      simpa [bit] using this
  have half : |(1 : ℝ) - 1 / 2| ≤ 1 / S := (congrArg₂ (|· - ·|) real ideal).ge.trans bound
  rw [le_div_iff₀ (by linarith)] at half
  norm_num at half
  linarith

/-- The group with two elements flips a bit. There is one orbit. -/
@[reducible] def flip : Action (Multiplicative (Str 1)) where
  length := 1
  act := MulAction.toPermHom _ _
  points := unif _
  invariant g := law_bijective (MulAction.bijective g)

theorem pseudorandom_flip (pos : 0 < S) : flip.Pseudorandom O S :=
  pseudorandom_of_one_orbit (x := 0) (Law.pr_eq_one _ fun y => ⟨.ofAdd y, add_zero y⟩) pos

/-- But two samples show the same secret twice, and three gates see it. -/
theorem not_pseudorandomOn_flip (large : 3 ≤ S) : ¬flip.PseudorandomOn O S 2 := fun hard => by
  let test (v : Idx (Fin 2 → Str 1 × Str 1) → Bool) : Bool :=
    (v ⟨0, .inl ⟨0, ()⟩⟩ == v ⟨0, .inr ⟨0, ()⟩⟩) == (v ⟨1, .inl ⟨0, ()⟩⟩ == v ⟨1, .inr ⟨0, ()⟩⟩)
  have circuit : O.HasCircuit S fun v (_ : Unit) => test v :=
    Oracle.hasCircuit_of_binary (InSize.op (· == ·) (inSize_beq _ _) (inSize_beq _ _)) (by exact_mod_cast large)
  have real : (((unif (Multiplicative (Str 1))).bind fun g => (flip.points.map fun x => (x, flip.act g x)).iid (Fin 2)).pr
      fun p => test (bitsOf p) = true) = 1 := by
    refine Law.pr_eq_one_iff.2 fun p mem => ?_
    obtain ⟨g, -, mem⟩ := Law.mem_support_bind.1 mem
    obtain ⟨x, -, first⟩ := Law.mem_support_map.1 (Law.mem_support_pi.1 mem 0)
    obtain ⟨y, -, second⟩ := Law.mem_support_map.1 (Law.mem_support_pi.1 mem 1)
    change ((decide ((p 0).1 0 = 1) == decide ((p 0).2 0 = 1)) == (decide ((p 1).1 0 = 1) == decide ((p 1).2 0 = 1))) = true
    rw [← first, ← second]
    exact (by decide : ∀ a b c : F2,
      ((decide (a = 1) == decide (c + a = 1)) == (decide (b = 1) == decide (c + b = 1))) = true) (x 0) (y 0) (g.toAdd 0)
  have ideal : (((flip.points.prod flip.points).iid (Fin 2)).pr fun p => test (bitsOf p) = true) = 1 / 2 := by
    change ((((unif (Str 1)).prod (unif (Str 1))).iid (Fin 2)).pr fun p => test (bitsOf p) = true) = 1 / 2
    rw [unif_prod_unif, ← unif_fun, pr_unif]
    have : (Finset.univ.filter fun p : Fin 2 → Str 1 × Str 1 => test (bitsOf p) = true).card = 8 := by decide
    rw [this]
    norm_num
  have half : |(1 : ℝ) - 1 / 2| ≤ 1 / S := (congrArg₂ (|· - ·|) real ideal).ge.trans (hard _ circuit)
  rw [le_div_iff₀ (by linarith)] at half
  norm_num at half
  linarith

end Action

/-! ## Easy subgroups -/

section Subgroups
variable {F : Type} [Field F] {n : ℕ}

/-- The permutation matrices form a monomial group. -/
theorem isMonomial_permutations : IsMonomial (permMatrixHom (n := Fin n) (R := F)).toHomUnits.range := by
  refine ⟨Pi.basisFun F (Fin n), ?_⟩
  rintro _ ⟨σ, rfl⟩ i
  refine ⟨σ i, 1, funext fun j => ?_⟩
  simp [permMatrix_mulVec, Pi.single_apply, Equiv.symm_apply_eq]

/-- Block triangular matrices keep the span of the first `k` coordinates. -/
theorem keepsMiddleSubspace_of_block {k : ℕ} (lower : n ≤ 4 * k) (upper : 4 * k ≤ 3 * n) {H : Subgroup (GL (Fin n) F)}
    (block : ∀ h ∈ H, ∀ i j : Fin n, k ≤ i → j < k → h.val i j = 0) : KeepsMiddleSubspace H := by
  have le : k ≤ n := by omega
  let V := Submodule.span F (Set.range fun j : Fin k => Pi.basisFun F (Fin n) (Fin.castLE le j))
  have dimension : Module.finrank F V = k :=
    (finrank_span_eq_card ((Pi.basisFun F (Fin n)).linearIndependent.comp _ (Fin.castLE_injective le))).trans
      (Fintype.card_fin k)
  have mem (v : Fin n → F) (zero : ∀ i : Fin n, k ≤ i → v i = 0) : v ∈ V := by
    rw [← (Pi.basisFun F (Fin n)).sum_repr v]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases low : i < k
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, low⟩, rfl⟩)
    · simp [zero i (not_lt.1 low)]
  refine ⟨V, by omega, by omega, fun h hh v hv => ?_⟩
  refine Submodule.span_induction (fun _ ⟨j, eq⟩ => mem _ fun i high => ?_) (by simp) (fun _ _ _ _ hx hy => ?_)
    (fun _ _ _ hx => ?_) hv
  · simpa [← eq] using block h hh i (Fin.castLE le j) high j.2
  · rw [mulVec_add]
    exact V.add_mem hx hy
  · rw [mulVec_smul]
    exact V.smul_mem _ hx

/-- A transvection along `u`. -/
theorem exists_transvection (f : Module.Dual F (Fin n → F)) {u : Fin n → F} (zero : f u = 0) :
    ∃ h : GL (Fin n) F, ∀ x, h.val *ᵥ x = x + f x • u := by
  let T (c : F) : Matrix (Fin n) (Fin n) F := LinearMap.toMatrix' (LinearMap.id + c • f.smulRight u)
  have apply (c : F) (x : Fin n → F) : T c *ᵥ x = x + (c * f x) • u := by
    simp only [T, LinearMap.toMatrix'_mulVec]
    simp [smul_smul]
  have inverse (c : F) : T c * T (-c) = 1 := ext_iff_mulVec.2 fun x => by simp [← mulVec_mulVec, apply, zero]
  exact ⟨⟨T 1, T (-1), inverse 1, by simpa using inverse (-1)⟩, fun x => by simpa using apply 1 x⟩

/-- The whole group is not easy. -/
theorem not_isEasy_top (three : 3 ≤ n) : ¬IsEasy (⊤ : Subgroup (GL (Fin n) F)) := by
  rintro (solvable | ⟨b, permutes⟩ | ⟨V, lower, upper, keeps⟩)
  · let e (a : Fin 3) : Fin n → F := Pi.single (Fin.castLE three a) 1
    have dual (a b : Fin 3) : e a ⬝ᵥ e b = 0 ↔ a ≠ b := by simp [e, Pi.single_apply, eq_comm]
    refine LinearGroups.HasElementary.not_isSolvable (c := e) (d := e) ⟨dual, fun a b ne => ?_⟩ solvable
    obtain ⟨h, form⟩ := exists_transvection (dotProductBilin F F (e b)) (u := e a) ((dual b a).2 ne.symm)
    exact ⟨h, trivial, ext_iff_mulVec.2 fun x => by simp [form, add_mulVec, vecMulVec_mulVec]⟩
  · let zero : Fin n := ⟨0, by omega⟩
    let one : Fin n := ⟨1, by omega⟩
    have ne : zero ≠ one := by simp [zero, one]
    obtain ⟨h, form⟩ := exists_transvection (b.coord zero) (u := b one) (by simp [ne.symm])
    obtain ⟨j, c, image⟩ := permutes h trivial zero
    have first := congrArg (b.repr · zero) image
    have second := congrArg (b.repr · one) image
    simp only [form, map_add, map_smul, Module.Basis.repr_self, Module.Basis.coord_apply, Finsupp.add_apply,
      Finsupp.smul_apply, Finsupp.single_apply] at first second
    by_cases same : j = zero
    · simp [same, ne] at second
    · simp [same, ne.symm] at first
  · obtain ⟨v, hv, nonzero⟩ := V.exists_mem_ne_zero_of_ne_bot fun bot => by
      rw [bot, finrank_bot] at lower
      omega
    obtain ⟨u, -, hu⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top (a := V).2 fun top => by
      rw [top, finrank_top, Module.finrank_fin_fun] at upper
      omega)
    have apart : v ∉ Submodule.span F {u} := fun mem => by
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 mem
      exact hu ((V.smul_mem_iff (left_ne_zero_of_smul nonzero)).1 hv)
    obtain ⟨f, moves, fixes⟩ := Submodule.exists_dual_map_eq_bot_of_notMem apart inferInstance
    obtain ⟨h, form⟩ := exists_transvection f (u := u)
      (by simpa [fixes] using Submodule.mem_map_of_mem (f := f) (Submodule.mem_span_singleton_self u))
    have := keeps h trivial v hv
    rw [form, V.add_mem_iff_right hv, V.smul_mem_iff moves] at this
    exact hu this

end Subgroups
end OneWayActions
