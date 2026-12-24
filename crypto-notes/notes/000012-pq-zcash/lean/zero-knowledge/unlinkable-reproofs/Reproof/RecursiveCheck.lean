import Reproof.RecursiveRelation
import Reproof.Statements
/-! Check is the compiled verifier together with the test of y, and honest proofs pass it. -/
open Finset Classical Polynomial Module
set_option synthInstance.maxSize 4096
noncomputable section
namespace Reproofs
open Law
variable {F : Type} [Field F]

theorem bin_inj {m i j : ℕ} (hi : i < 2 ^ m) (hj : j < 2 ^ m) (h : bin m i = bin m j) : i = j :=
  Nat.eq_of_testBit_eq fun b => by
    by_cases c : b < m
    · exact congrFun h ⟨b, c⟩
    · have := Nat.pow_le_pow_right (n := 2) (by omega) (not_lt.mp c)
      rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]

theorem prod_bin : ∀ (m i : ℕ) (ξ : F), i < 2 ^ m →
    ∏ j : Fin m, (1 + bits (bin m i) j * (ξ ^ 2 ^ (j : ℕ) - 1)) = ξ ^ i
  | 0, i, ξ, h => by
    obtain rfl : i = 0 := by simpa using h
    simp
  | m + 1, i, ξ, h => by
    have := prod_bin m (i / 2) (ξ ^ 2) (by omega)
    simp only [bits, bin, ← pow_mul, ← pow_succ'] at this
    simp only [Fin.prod_univ_succ, bits, bin, Fin.val_succ, Nat.testBit_succ]
    erw [this]
    conv_rhs => rw [← Nat.div_add_mod i 2]
    rcases Nat.mod_two_eq_zero_or_one i with e | e <;> simp [e, pow_succ']

theorem append_inj {α : Type} {k l} {a a' : Fin k → α} {b b' : Fin l → α}
    (e : Fin.append a b = Fin.append a' b') : a = a' ∧ b = b' :=
  ⟨funext fun i => by simpa using congrFun e (Fin.castAdd _ i),
    funext fun i => by simpa using congrFun e (Fin.natAdd _ i)⟩

theorem poly_degree {m : ℕ} (c : Fin m → F) : (poly c).degree < m :=
  mem_degreeLT.mp (Submodule.sum_mem _ fun i _ => mem_degreeLT.mpr
    ((degree_monomial_le _ _).trans_lt (by exact_mod_cast i.2)))
theorem poly_coeff {m : ℕ} {p : F[X]} (h : p.degree < m) : poly (fun i : Fin m => p.coeff i) = p := by
  rw [poly, Fin.sum_univ_eq_sum_range fun i => monomial i (p.coeff i)]
  by_cases e : p = 0
  · simp [e]
  · exact (as_sum_range' p m ((natDegree_lt_iff_degree_lt e).mpr h)).symm

theorem lag_node (L : Finset F) {Z : Type} [AddCommGroup Z] [Module F Z] (d : L → Z) (q : L) :
    ∑ a, Par.lag L q a • d a = d q := by
  rw [sum_eq_single q]
  · exact (congrArg (· • d q) (Lagrange.eval_basis_self (Set.injOn_id _) q.2)).trans (one_smul _ _)
  · intro a _ h
    rw [Par.lag, show ((q : F)) = id (q : F) from rfl,
      Lagrange.eval_basis_of_ne (fun e => h (Subtype.ext e)) q.2, zero_smul]
  · simp

namespace Par
variable {P : Par F}
theorem blk_inj (ok : P.OK) : Function.Injective P.blk := fun _ _ h =>
  finProdFinEquiv.injective (Fin.ext (bin_inj ((Fin.isLt _).trans_le ok.nb) ((Fin.isLt _).trans_le ok.nb) h))
theorem pnt_inj (ok : P.OK) : Function.Injective P.pnt := fun _ _ h =>
  P.I.equivFin.injective (Fin.ext (bin_inj ((Fin.isLt _).trans_le ok.nl) ((Fin.isLt _).trans_le ok.nl) h))

theorem cell_inj (ok : P.OK) : Function.Injective P.cell := fun q q' h => by
  obtain ⟨a, b⟩ := append_inj h
  obtain ⟨b, c⟩ := append_inj b
  exact Prod.ext (Fin.ext (bin_inj q.1.2 q'.1.2 a)) (Prod.ext (blk_inj ok b) (pnt_inj ok c))

/-- a claim of the first type is the verifier's term in M -/
theorem column_claim (ok : P.OK) (M : P.Mat) (ξ ζ : F) (col : Fin 3 × Fin P.κ → F) :
    ∑ z, P.E (.inl (ξ, fun i => ξ ^ 2 ^ (i : ℕ), col, lag P.I ζ)) (bits z) * P.table M z
      = ∑ p, ((P.inst M).Mhat ξ p).eval ζ * col p := by
  have inj := cell_inj ok
  rw [← sum_of_injOn (s := univ) P.cell inj.injOn (fun _ _ => mem_univ _)
    (f := fun q => ξ ^ ((q.1 : ℕ) + 1) * (col q.2.1 * lag P.I ζ q.2.2) * M q.1 q.2.1 q.2.2)]
  · simp only [Inst.Mhat, Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C, sum_mul,
      Fintype.sum_prod_type (α₂ := (Fin 3 × Fin P.κ) × P.I), Fintype.sum_prod_type (α₂ := P.I)]
    rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_comm, ← sum_coe_sort P.I]
    exact sum_congr rfl fun a _ => sum_congr rfl fun ρ _ => by rw [lag]; ring
  · intro z _ hz
    rw [table, Function.extend_apply' _ _ _ (by simpa using hz)]; simp
  · intro q _
    rw [table, inj.extend_apply]
    congr 1
    have a : (fun i => bits (P.cell q) ((i.castAdd _).natAdd _)) = bits (F := F) (P.blk q.2.1) :=
      funext fun i => by simp [bits, cell]
    have b : (fun i => bits (P.cell q) ((i.natAdd _).natAdd _)) = bits (F := F) (P.pnt q.2.2) :=
      funext fun i => by simp [bits, cell]
    have c : ∀ i, bits (P.cell q) (i.castAdd _) = bits (F := F) (bin _ q.1) i :=
      fun i => by simp [bits, cell]
    simp only [E, a, b, c, mle_bits, (blk_inj ok).extend_apply, (pnt_inj ok).extend_apply,
      prod_bin _ _ ξ q.1.2, pow_succ']

/-- a claim of the second type is the value of the multilinear extension -/
theorem point_claim (μ : (Fin P.n → Bool) → F) (ρ : P.Pt) :
    ∑ z, P.E (.inr ρ) (bits z) * μ z = mle μ ρ := by
  refine sum_congr rfl fun z _ => ?_
  rw [mul_comm, E]
  congr 1
  exact prod_congr rfl fun i _ => by cases h : z i <;> simp [bits, h]
end Par

namespace Build
variable [Finite F] {P : Par F} {H : Hashes P} (B : Build H)

theorem check_iff (β x π ρ y) : B.circuit.Check (β, x, π, ρ, y) ↔
    (β = true → H.Verify B.M (x, ρ, y) π) ∧ y = mle B.circuit.μ ρ := by
  have r : B.child.gates.Rows (B.circuit.child (β, x, π, ρ, y)) := (Gates.rows_iff _ _).mpr rfl
  have o := B.child_out r
  have e : B.circuit.Check (β, x, π, ρ, y) ↔ (H.childFun (B.circuit.child (β, x, π, ρ, y)).1).1 = 0
      ∧ y = mle B.circuit.μ ρ := by
    rw [← o]
    refine ⟨fun h => ⟨h.1.2.2, ?_⟩, fun h => ⟨⟨rfl, r, h.1⟩, ?_⟩⟩
    · have := h.2 none
      simp only [Circuit.TrueClaim, circuit] at this o
      rw [o] at this
      exact this.trans (Par.point_claim _ _)
    · intro a
      simp only [Circuit.TrueClaim, circuit] at o ⊢
      rw [o]
      cases a
      exacts [h.2.trans (Par.point_claim _ _).symm, rfl]
  rw [e]
  refine and_congr_left' ?_
  simp only [circuit, Hashes.childFun, wiresOfTrip, Par.column_claim B.ok, Prod.mk_eq_zero,
    funext_iff, Pi.zero_apply]
  cases β
  · simp [Par.bit]
  simp only [Par.bit, ite_true, one_mul, one_smul, sub_eq_zero, forall_true_left, true_and,
    Hashes.Verify, Inst.Accept, Hashes.chal]
  have q := fun j => lag_node P.L π.2.1 ⟨_, H.query_mem (((x, ρ, y), π.1, π.2.1), π.2.2.1) j⟩
  simp only [q, ← funext_iff]
  constructor
  · rintro ⟨a, b⟩ j
    refine ⟨⟨poly_degree _, poly_degree _, a, ?_⟩, sub_eq_zero.mp (b j).1⟩
    rintro ζ ⟨_, rfl⟩
    exact (b j).2
  · intro h
    exact ⟨(h ⟨0, B.ok.t⟩).1.2.2.1, fun j => ⟨sub_eq_zero.mpr (h j).2, (h j).1.2.2.2 _ ⟨j, rfl⟩⟩⟩

/-- every attempt on a witness of R* gives a proof that the compiled verifier accepts -/
theorem attempt_verifies {st W} (h : B.circuit.Rstar B.last st W) {rc}
    (hrc : ((H.compiler B.M).key.bind fun T =>
      attemptT B.iop (B.circuit.checked (H.compiler B.M)) T st W).w rc ≠ 0) :
    ∃ π, rc.2.2.2 ≠ none ∧ (H.compiler B.M).Out st rc = some π ∧ H.Verify B.M st π := by
  obtain ⟨T, hT, hrc⟩ := supp_bind hrc
  obtain ⟨θ, -, rfl⟩ := supp_map hT
  simp only [attemptT, attemptS, bind_eq, pure_eq] at hrc
  obtain ⟨r, hr, hrc⟩ := supp_bind hrc
  obtain ⟨k, hk, hrc⟩ := supp_bind hrc
  obtain ⟨s, -, hrc⟩ := supp_bind hrc
  obtain rfl := supp_ret hrc
  have k0 : k = 0 := by
    have : (pi fun _ : Fin B.iop.n => (B.circuit.checked (H.compiler B.M)).shift) = ret 0 := pi_ret 0
    rw [this] at hk; exact (supp_ret hk).symm
  subst k0
  have hr := unifOn_supp ((P.inst B.M).coins_ok _) hr
  have acc := (P.inst B.M).complete B.ok.nonempty (B.rel_of_rstar h).1 hr
  have z : ∀ i, (if h : i < B.iop.n then (0 : Fin B.iop.n → P.A) ⟨i, h⟩ else 0) = 0 := fun i => by
    split_ifs <;> rfl
  simp only [z]
  simp only [record, exec, Circuit.checked, Hashes.compiler, iop, IOP.pull, Inst.iop, ite_true,
    digests, salts, columns_keyOf, Option.map_some, add_zero, Nat.zero_ne_add_one, ite_false,
    Option.getD_some, List.headD_cons, List.getD_cons_succ, List.getD_cons_zero, List.tail_cons]
  have key : ∀ ψ₀ o, let d := fun ζ : P.L => H.leaf.eval (ζ, Inst.col r ζ + keyOf θ (s ζ), s ζ)
      let m := ((P.inst B.M).msg r [H.chal st θ d ψ₀]).1
      let ψ : P.Psi := (fun i => m.1.coeff i, fun i => m.2.coeff i)
      let q := (H.chal st θ d ψ).2
      (∀ j, o j = (Inst.col r (q j), s (q j))) → H.Verify B.M st (θ, d, ψ, o) := by
    intro ψ₀ o d m ψ q ho j
    obtain ⟨a, b, c, e⟩ := acc (H.chal st θ d ψ₀) (H.chal st θ d ψ)
    have p : (poly ψ.1, poly ψ.2) = m := Prod.ext (poly_coeff a) (poly_coeff b)
    simp only [ho, p]
    refine ⟨⟨a, b, c, ?_⟩, rfl⟩
    rintro ζ ⟨_, rfl⟩
    have := e (q j) ⟨j, rfl⟩
    rw [show ((P.inst B.M).msg r [H.chal st θ d ψ, H.chal st θ d ψ₀]).2 (q j) = Inst.col r (q j)
      from if_pos ⟨j, rfl⟩] at this
    exact this
  refine ⟨_, Option.some_ne_none _, rfl, key _ _ fun j => Prod.ext (if_pos ⟨j, rfl⟩) ?_⟩
  exact congrArg (Option.getD · 0) (if_pos ⟨_, _, rfl, j, rfl⟩)

/-- Derive on a valid input outputs a proof that passes Check -/
theorem derive_complete {x inp} (h : B.circuit.Valid x inp) {o}
    (ho : (B.circuit.derive B.iop (H.compiler B.M)
      (fun st a => (a, wiresOf (B.last.inp st a) B.last.gs)) x inp).w o ≠ 0) :
    ∃ π, o.1 = some π ∧ B.circuit.Check (true, x, π, o.2) := by
  simp only [Circuit.derive, bind_eq, pure_eq] at ho
  obtain ⟨a, ha, ho⟩ := supp_bind ho
  obtain ⟨π, hπ, ho⟩ := supp_bind ho
  obtain rfl := supp_ret ho
  simp only [Circuit.accLaw, bind_eq, pure_eq] at ha
  obtain ⟨T, -, ha⟩ := supp_bind ha
  obtain ⟨η, -, ha⟩ := supp_bind ha
  obtain ⟨k, -, ha⟩ := supp_bind ha
  obtain ⟨s, -, ha⟩ := supp_bind ha
  obtain rfl := supp_ret ha
  have R := ReproofResults.accumulate_holds_rows B.circuit B.last h η k s T
  obtain ⟨q, hq, rfl⟩ := supp_map hπ
  obtain ⟨rc, hrc, hq⟩ := supp_bind hq
  obtain ⟨π, a, b, c⟩ := B.attempt_verifies R hrc
  have ck := (B.check_iff true x π _ _).mpr ⟨fun _ => c, rfl⟩
  have e : (B.circuit.checked (H.compiler B.M)).result
      (x, (B.circuit.acc x inp η k s T).1, mle B.circuit.μ (B.circuit.acc x inp η k s T).1) rc = some π := by
    rw [Compiler.result, if_neg a]
    exact (congrArg _ b).trans (Option.filter_eq_some_iff.mpr ⟨rfl, decide_eq_true ck⟩)
  rw [e, if_neg (Option.some_ne_none _)] at hq
  obtain rfl := supp_ret hq
  exact ⟨π, rfl, ck⟩

theorem iop_pwi : B.iop.PWI fun _ _ => True := fun _ _ _ v a b c _ =>
  (P.inst B.M).pwi B.ok.nonempty B.ok.disjoint _ _ _ v (B.rel_of_rstar a).1 (B.rel_of_rstar b).1 c trivial

theorem draws : Draws B.iop (H.compiler B.M) (Nat.card P.V : ℝ)⁻¹ :=
  ⟨keyOf_universal, fun s => by simp [Hashes.compiler], Or.inr ⟨fun _ => rfl, fun _ _ ζ _ =>
    (P.inst B.M).leaf_unif B.ok.nonempty B.ok.disjoint B.ok.t _ ζ⟩⟩
end Build
end Reproofs
