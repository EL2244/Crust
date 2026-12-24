import Reproof.RecursiveCheck
import Reproof.RecursiveLarge
/-! The recursive instance: statements.  H is any choice of hashes and application block that are
programs of products, and B any programs of products for the two blocks that fit the IOP. -/
open Finset Classical Module
set_option synthInstance.maxSize 4096
noncomputable section
namespace Reproofs.ReproofResults
open Reproofs Law
variable {F : Type} [Field F]

section compile
variable {U Y γ κ : Type} [AddCommGroup U] [Module F U] [AddCommGroup Y] [Module F Y]
  [FiniteDimensional F U] [FiniteDimensional F Y] [Fintype γ] [Fintype κ] {np : ℕ} {S : Inst F κ}

/-- the witnesses of M hold exactly the satisfying wire vectors -/
theorem matrix_faithful {C : Sys F U Y γ np} {pos} (h : C.Compiles pos S) (x) :
    (∀ w, S.Rel (xhat x S.nM) w → C.Sat x (Sys.wires pos w)) ∧
    ∀ v, C.Sat x v → S.Rel (xhat x S.nM) (C.lay pos v) ∧ Sys.wires pos (C.lay pos v) = v :=
  ⟨fun _ => Sys.sat_of_rel h, fun _ => Sys.rel_of_sat h⟩

/-- for one program: M has a witness with advice u exactly when the assertions hold -/
theorem program_faithful (p : Prog F ((Fin np → F) × U) Y) {pos} (h : p.sys.Compiles pos S) (x u) :
    (∃ w, S.Rel (xhat x S.nM) w ∧ (Sys.wires pos w).1.2 = u) ↔ p.eval (x, u) = 0 := by
  constructor
  · rintro ⟨w, r, rfl⟩
    obtain ⟨rfl, b, c⟩ := Sys.sat_of_rel h r
    rw [← c]; exact congrArg p.out (Prod.ext rfl ((Gates.rows_iff _ _).mp b).symm)
  · intro e
    have := Sys.rel_of_sat h (v := ((x, u), p.gates.run (x, u)))
      ⟨rfl, (Gates.rows_iff _ _).mpr rfl, e⟩
    exact ⟨_, this.1, by rw [this.2]⟩
end compile

variable {P : Par F} {H : Hashes P}

/-- programs for the two blocks exist when the count fits -/
theorem recursive_exists (ok : P.OK) (h : H.Fits) : Nonempty (Build H) := H.build ok h

variable [Finite F] (B : Build H)

/-- (1) μ is the matrix M of the whole circuit, the IOP's relation is R*, and R* is the relation of M -/
theorem recursive_relation :
    B.sys.Compiles B.pos (P.inst B.M) ∧
    (∀ q, B.circuit.μ (P.cell q) = B.M q.1 q.2.1 q.2.2) ∧
    B.iop.R = B.circuit.Rstar B.last ∧
    (∀ st W, B.circuit.Rstar B.last st W →
      (P.inst B.M).Rel (P.xhat st) (B.enc st W) ∧ B.dec (B.enc st W) = W) ∧
    ∀ st w, (P.inst B.M).Rel (P.xhat st) w →
      B.circuit.Rstar B.last st (B.dec w) ∧ B.flat st (B.dec w) = Sys.wires B.pos w :=
  ⟨B.compiles, fun q => (Par.cell_inj B.ok).extend_apply (fun q => B.M q.1 q.2.1 q.2.2) 0 q, rfl, fun _ _ => B.rel_of_rstar,
    fun _ _ h => B.rstar_of_sat (Sys.sat_of_rel B.compiles h)⟩

/-- the round errors of Theorem 14(b), with witnesses of R* extracted -/
theorem recursive_rbr [Nonempty P.L] (Δ : ℕ) (hΔ : 3 * Δ + (P.inst B.M).lam1 ≤ P.L.card) :
    RBR (B.circuit.Rstar B.last) (fun st => (P.inst B.M).Acc (P.xhat st))
      (fun _ tr => B.dec ((P.inst B.M).Ext Δ tr)) fun i => if i = 0 then
      max ((Δ + 1 : ℝ) / (Nat.card F - 1)) (2 ^ P.nr / Nat.card F)
      else (1 - (Δ + 1) / P.L.card) ^ P.t := by
  obtain ⟨Bad, a, b⟩ := sealed_decode_rbr (P.inst B.M) B.ok.nonempty B.ok.t Δ hΔ
  exact ⟨fun st => Bad (P.xhat st), fun st tr mv => by simpa using a _ tr mv, fun st tr c d =>
    ((recursive_relation B).2.2.2.2 st _ (b _ tr c d)).1⟩

/-- (2) Check is the compiled verifier and the test of y; an unused slot tests only y -/
theorem recursive_check (x π ρ y) :
    (B.circuit.Check (true, x, π, ρ, y) ↔ H.Verify B.M (x, ρ, y) π ∧ y = mle B.circuit.μ ρ) ∧
    (B.circuit.Check (false, x, π, ρ, y) ↔ y = mle B.circuit.μ ρ) := by
  simp [B.check_iff]

omit [Finite F] B in
/-- if leaves opened at one point agree, the compiled verifier is Accept and the leaf hashes -/
theorem verify_accept (ht : 1 ≤ P.t) (M st π) (cols : P.L → P.A) :
    let c := H.chal st π.1 π.2.1 π.2.2.1
    (∀ j, (π.2.2.2 j).1 = cols (c.2 j)) → (H.Verify M st π ↔
      (P.inst M).Accept (P.xhat st) c c (poly π.2.2.1.1, poly π.2.2.1.2) cols ∧ ∀ j, π.2.1 (c.2 j)
        = H.leaf.eval (c.2 j, cols (c.2 j) + keyOf π.1 (π.2.2.2 j).2, (π.2.2.2 j).2)) := by
  intro c h
  simp only [Hashes.Verify, h]
  refine ⟨fun v => ⟨⟨poly_degree _, poly_degree _, (v ⟨0, ht⟩).1.2.2.1, ?_⟩, fun j => (v j).2⟩,
    fun v j => ⟨⟨v.1.1, v.1.2.1, v.1.2.2.1, ?_⟩, v.2 j⟩⟩
  · rintro _ ⟨j, rfl⟩; exact (v j).1.2.2.2 _ ⟨j, rfl⟩
  · rintro _ ⟨_, rfl⟩; exact v.1.2.2.2 _ ⟨j, rfl⟩

/-- the null triple -/
def null : Trip F P.X P.Pf P.n := (false, 0, 0, 0, mle B.circuit.μ 0)
/-- Derive, as in circuit_wi_rows -/
abbrev der := B.circuit.derive B.iop (H.compiler B.M)
  fun st a => (a, wiresOf (B.last.inp st a) B.last.gs)
/-- the input with children ch and data w, and the computed wires of Φ -/
def input (x : P.X) (ch : Fin 2 → Trip F P.X P.Pf P.n) (w : Fin P.nw → F) :
    (Fin 2 → Trip F P.X P.Pf P.n) × Build.Dt H :=
  (ch, w, H.app.gates.run (x, fun l => (Par.bit (ch l).1, (ch l).2.1), w))

/-- (3) the null triple passes Check; one attempt on a valid input gives an object that passes Check;
an input is valid when its children pass Check and Φ accepts -/
theorem recursive_complete :
    B.circuit.Check (null B) ∧ (H.compiler B.M).cap = 1 ∧
    (∀ x inp o, B.circuit.Valid x inp → (der B x inp).w o ≠ 0 →
      ∃ π, o.1 = some π ∧ B.circuit.Check (true, x, π, o.2)) ∧
    ∀ x ch w, B.circuit.Valid x (input x ch w) ↔ (∀ l, B.circuit.Check (ch l)) ∧
      H.app.eval (x, fun l => (Par.bit (ch l).1, (ch l).2.1), w) = 0 :=
  ⟨(recursive_check B _ _ _ _).2.mpr rfl, rfl, fun _ _ _ h => B.derive_complete h, fun _ _ _ =>
    and_congr_right' (and_iff_right ((Gates.rows_iff _ _).mpr rfl))⟩

/-- with an application block that adds: fresh inputs, re-proofs and merges of any objects that
pass Check are valid -/
theorem recursive_tree {f} (h : H.Adds f) :
    (∀ w, B.circuit.Valid (f w) (input (f w) ![null B, null B] w)) ∧
    ∀ x₀ o₀ x₁ o₁ w, B.circuit.Check (true, x₀, o₀) → B.circuit.Check (true, x₁, o₁) →
      B.circuit.Valid x₀ (input x₀ ![(true, x₀, o₀), null B] w) ∧
      B.circuit.Valid (x₀ + x₁) (input (x₀ + x₁) ![(true, x₀, o₀), (true, x₁, o₁)] w) := by
  obtain ⟨n, -, -, v⟩ := recursive_complete B
  simp only [v, h _, Fin.forall_fin_two]
  exact ⟨fun w => ⟨⟨n, n⟩, by simp [null, Par.bit]⟩, fun _ _ _ _ _ a b =>
    ⟨⟨⟨a, n⟩, by simp [null, Par.bit]⟩, ⟨a, b⟩, by simp [Par.bit]⟩⟩

/-- so one statement has two valid inputs: fresh data, and a child that Derive made from them -/
theorem recursive_two_inputs {f} (h : H.Adds f) (w) :
    let fresh := input (f w) ![null B, null B] w
    B.circuit.Valid (f w) fresh ∧ ∃ π ρ y, (der B (f w) fresh).w (some π, ρ, y) ≠ 0 ∧
      B.circuit.Valid (f w) (input (f w) ![(true, f w, π, ρ, y), null B] w) := by
  obtain ⟨a, b⟩ := recursive_tree B h
  obtain ⟨⟨_, ρ, y⟩, ho⟩ := (der B (f w) (input (f w) ![null B, null B] w)).exists_w
  obtain ⟨π, rfl, c⟩ := (recursive_complete B).2.2.1 _ _ _ (a w) ho
  exact ⟨a w, π, ρ, y, ho, (b _ _ _ _ w c c).1⟩

/-- (4) Theorem 10 for this circuit, with R = 1 -/
theorem recursive_unlinkable :
    let q : ℝ := Nat.card F
    let ε := q ^ P.σ / q ^ P.e' + P.L.card * (q ^ P.σ / q ^ P.e)
    (∃ Ds : P.X → Law _, ∀ x inp, B.circuit.Valid x inp → KLle (der B x inp) (Ds x) ε) ∧
    ∀ (Adv : Adversary (Request B.circuit.Valid) _) (Q : ℕ),
      adv (game Adv (der B) Q false) (game Adv (der B) Q true) ≤ √(2 * Q * ε) := by
  have := circuit_wi_rows B.circuit (H.compiler B.M) B.last B.iop (fun _ _ _ h => h) ⟨keyOf_universal, .inl rfl⟩
    B.iop_pwi B.draws (attemptsLe_cap _ _) (Nat.cast_nonneg _)
  simp only [Circuit.checked, Hashes.compiler, Nat.cast_one, one_mul, Nat.card_fun, Nat.card_fin,
    Nat.cast_pow, Fintype.card_coe, ← div_eq_mul_inv] at this
  exact ⟨this.1, this.2.1⟩

/-- at t = 281, N = 16 λ, λ = 2^20 and a field of at least 2^192 elements -/
theorem recursive_large (h : P.Large) (hF : 2 ^ 192 ≤ Nat.card F) :
    (∀ (Adv : Adversary (Request B.circuit.Valid) _) (Q : ℕ), Q ≤ 2 ^ 64 →
      adv (game Adv (der B) Q false) (game Adv (der B) Q true) ≤ 1 / 2 ^ 128) ∧
    ∃ _ : Nonempty P.L, ∃ Δ,
      RBR (B.circuit.Rstar B.last) (fun st => (P.inst B.M).Acc (P.xhat st))
        (fun _ tr => B.dec ((P.inst B.M).Ext Δ tr)) fun _ => 1 / 2 ^ 128 := by
  have q : (2 : ℝ) ^ 192 ≤ Nat.card F := by exact_mod_cast hF
  refine ⟨fun Adv Q hQ => ((recursive_unlinkable B).2 Adv Q).trans ?_, ?_⟩
  · have hQ : (Q : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hQ
    rw [h.σ, h.e.1, h.e.2, h.L, Real.sqrt_le_iff]
    generalize (Nat.card F : ℝ) = c at *
    have a : c ^ 2 / c ^ 4 ≤ 1 / (2 ^ 192) ^ 2 := by
      have : 0 < c := lt_of_lt_of_le (by positivity) q
      rw [show c ^ 2 / c ^ 4 = 1 / c ^ 2 by field_simp]
      gcongr
    refine ⟨by positivity, le_trans (b := 2 * 2 ^ 64 * (1 / (2 ^ 192) ^ 2
      + ((16 * 2 ^ 20 : ℕ) : ℝ) * (1 / (2 ^ 192) ^ 2))) (by gcongr) (by norm_num)⟩
  · have : Nonempty P.L := (card_pos.mp (by rw [h.L]; norm_num)).to_subtype
    obtain ⟨Bad, a, b⟩ := recursive_rbr B 4543642
      (by simp only [Inst.lam1, Inst.lam0, h.I, h.L, h.t]; norm_num)
    refine ⟨this, _, Bad, fun st tr mv => (a st tr mv).trans ?_, b⟩
    simp only [h.L, h.t, h.vars.1]
    generalize (Nat.card F : ℝ) = c at q ⊢
    split_ifs
    · refine max_le ?_ ?_
      · rw [div_le_iff₀ (by linarith [show (2 : ℝ) ≤ 2 ^ 192 by norm_num])]; norm_num at q ⊢; linarith
      · rw [div_le_iff₀ (by linarith [show (2 : ℝ) ≤ 2 ^ 192 by norm_num])]; norm_num at q ⊢; linarith
    · rw [show (1 - ((4543642 : ℕ) + 1 : ℝ) / (16 * 2 ^ 20 : ℕ)) = 12233573 / 16777216 by norm_num,
        div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      exact_mod_cast (by decide +kernel : 12233573 ^ 281 * 2 ^ 128 ≤ 1 * 16777216 ^ 281)

omit [Finite F] B in
theorem recursive_large_fits (h : P.Large) (b : H.Budget 75) : H.Fits := H.large_fits h b

/-- A closed case: the field of 3 · 2^201 + 1 elements, with L the 2^24-th roots of unity.  All
hashes within the budget give a circuit.  Any programs of the right size are such hashes, once a
power map takes the outputs of the query hash g into L and Φ adds, with fresh statements f w. -/
theorem recursive_closed (nx nw : ℕ) (hx : nx ≤ 2 ^ 10) (hw : nw ≤ 2 ^ 20) :
    ∃ P : Par (ZMod bigPrime), P.OK ∧ P.Large ∧ 2 ^ 192 ≤ Nat.card (ZMod bigPrime) ∧
      (∀ ζ, ζ ∈ P.L ↔ ζ ^ 2 ^ 24 = 1) ∧ P.nx = nx ∧ P.nw = nw ∧ P.r = 4 ∧
      (∀ H : Hashes P, H.Budget 75 → Nonempty (Build H)) ∧
      ∀ leaf first pad seed (G : ℕ → _)
        (g : Prog (ZMod bigPrime) ((P.St × (Fin P.e → P.A) × (P.L → P.Z)) × P.Psi) (Fin P.t → ZMod bigPrime))
        (f : Prog (ZMod bigPrime) (Fin P.nw → ZMod bigPrime) P.X),
        Prog.Within leaf 75 → Prog.Within first 75 → Prog.Within pad 75 → Prog.Within seed 75 →
        (∀ i ≤ P.n, Prog.Within (G i) 75) → g.Within 74 → f.k ≤ 2 ^ 29 →
        ∃ H : Hashes P, H.Budget 75 ∧ H.Adds f.eval ∧ H.leaf = leaf ∧ H.first = first ∧
          H.pad = pad ∧ H.seed = seed ∧ H.G = G ∧
          ∀ u j, g.eval u j ≠ 0 → H.query.eval u j = g.eval u j ^ (3 * 2 ^ 177) := by
  have c : Fintype.card (ZMod bigPrime) = 2 ^ 24 * (3 * 2 ^ 177) + 1 :=
    (ZMod.card _).trans (by unfold bigPrime; norm_num)
  obtain ⟨P, ok, lg, e1, e2, e3, e4, hL⟩ := large_exists ZMod.natCast_zmod_surjective c (by norm_num)
    nx nw hx hw
  refine ⟨P, ok, lg, by rw [Nat.card_eq_fintype_card, c]; norm_num, hL, e1, e2, e4,
    fun H b => H.build ok (H.large_fits lg b), fun a1 a2 a3 a4 a5 g f b1 b2 b3 b4 b5 hg hf => ?_⟩
  obtain ⟨q, q1, q2⟩ := root_program (N := 2 ^ 24) (m := 3 * 2 ^ 177) (b := 203)
    (by rw [c, Nat.add_sub_cancel]) (by rw [c]; norm_num) g
  obtain ⟨a, c1, c2⟩ := adds_program P (e3.trans e1.symm) f
  refine ⟨⟨a1, a2, q, fun u j => (hL _).mpr (q2 u j).1, a3, a4, a5, a⟩,
    ⟨b1, b2, ?_, b3, b4, b5, by show a.k ≤ _; omega⟩, c2, rfl, rfl, rfl, rfl, rfl,
    fun u j => (q2 u j).2⟩
  simp only [Prog.Within, finrank_prod, finrank_pi_fintype, finrank_self, sum_const, card_univ,
    Fintype.card_fin, Fintype.card_coe, smul_eq_mul, lg.L, lg.σ] at hg ⊢
  have := lg.t
  omega
end Reproofs.ReproofResults

#print axioms Reproofs.ReproofResults.matrix_faithful
#print axioms Reproofs.ReproofResults.program_faithful
#print axioms Reproofs.ReproofResults.recursive_exists
#print axioms Reproofs.ReproofResults.recursive_relation
#print axioms Reproofs.ReproofResults.recursive_rbr
#print axioms Reproofs.ReproofResults.recursive_check
#print axioms Reproofs.ReproofResults.verify_accept
#print axioms Reproofs.ReproofResults.recursive_complete
#print axioms Reproofs.ReproofResults.recursive_tree
#print axioms Reproofs.ReproofResults.recursive_two_inputs
#print axioms Reproofs.ReproofResults.recursive_unlinkable
#print axioms Reproofs.ReproofResults.recursive_large
#print axioms Reproofs.ReproofResults.recursive_large_fits
#print axioms Reproofs.ReproofResults.recursive_closed
