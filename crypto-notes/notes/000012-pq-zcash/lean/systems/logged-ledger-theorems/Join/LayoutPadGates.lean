import Join.FrobeniusParts
/-! The protocol laid out: cells, gates in class form, weights, True → Vals, and the honest filling with pad gates. -/
open Finset Polynomial Classical Module
set_option linter.unusedSectionVars false
namespace LoggedLedger.ApprovalProof
/-- Classes of parts: of e, of f, of v. -/
abbrev Cl (Je J : Type) := Je ⊕ J ⊕ J
/-- Cells are wires (spare cells among them), pad symbols (one a class and pad gate) and symbols of Q. co: coefficients
of the data gates; k: public constants of x, b, c; cc, c0: the claims; qb: the polynomial that a symbol of Q weighs. -/
structure Lay (B L D I S J Je G0 Gp Wc Qc : Type) (m : ℕ) [Field B] [Field L] [Algebra B L] where
  τ : Tw B L J
  je : Je → J
  cell : D × I ≃ Wc ⊕ (Cl Je J × Gp) ⊕ Qc
  p : G0 ⊕ Gp ↪ B
  co : Cl Je J → G0 → Wc → B
  (kx kb kc : G0 ⊕ Gp → B)
  cc : Fin m → J → Wc → L
  c0 : Fin m → L
  qb : Qc → B[X]
  Rs : S → Finset L
namespace Lay
variable {B L D I S J Je G0 Gp Wc Qc : Type} {m : ℕ} [Field B] [Field L] [Algebra B L] [Fintype B] [Fintype L] [Fintype D]
  [Fintype I] [Fintype S] [Fintype J] [Fintype Je] [Fintype G0] [Fintype Gp] [Fintype Wc] [Fintype Qc]
  (Y : Lay B L D I S J Je G0 Gp Wc Qc m)
def tw : Cl Je J → J := Sum.elim Y.je (Sum.elim id id)
def vo : Cl Je J := .inr (.inr Y.τ.o)
def rd (t : D → I → B) (c : Wc ⊕ (Cl Je J × Gp) ⊕ Qc) : B := t (Y.cell.symm c).1 (Y.cell.symm c).2
def wires (t : D → I → B) (a : Wc) : B := Y.rd t (.inl a)
def pads (t : D → I → B) (z : Cl Je J × Gp) : B := Y.rd t (.inr (.inl z))
/-- The piece of class q in a gate. -/
def pc (w : Wc → B) (π : Cl Je J × Gp → B) (q : Cl Je J) : G0 ⊕ Gp → B :=
  Sum.elim (fun g => ∑ a, Y.co q g a * Y.τ.φ (Y.tw q) (w a)) fun g => Y.τ.φ (Y.tw q) (π (q, g))
def gx (w : Wc → B) (π : Cl Je J × Gp → B) (g : G0 ⊕ Gp) : B := Y.kx g + ∑ j, Y.pc w π (.inl j) g
def gb (w : Wc → B) (π : Cl Je J × Gp → B) (g : G0 ⊕ Gp) : B := Y.kb g + ∑ j, Y.pc w π (.inr (.inl j)) g
def gc (w : Wc → B) (π : Cl Je J × Gp → B) (g : G0 ⊕ Gp) : B := Y.kc g + ∑ j, Y.pc w π (.inr (.inr j)) g
def claim (i : Fin m) (w : Wc → B) : L := Y.c0 i + ∑ j, ∑ a, Y.cc i j a * algebraMap B L (Y.τ.φ j (w a))
noncomputable def Z (ρ : L) : L := aeval ρ (Lagrange.nodal univ Y.p)
noncomputable def gates : Gates B L (D → I → B) (Cl Je J × S) S (G0 ⊕ Gp) m where
  p := Y.p
  x t := Y.gx (Y.wires t) (Y.pads t)
  b t := Y.gb (Y.wires t) (Y.pads t)
  c t := Y.gc (Y.wires t) (Y.pads t)
  Q t := ∑ c, C (Y.rd t (.inr (.inr c))) * Y.qb c
  cl i t := Y.claim i (Y.wires t)
  Rs := Y.Rs
  e r y σ := aeval (r σ : L) (itp Y.p Y.kx) + ∑ j, Y.τ.ψ (Y.je j) (y (.inl j, σ))
  f r y σ := aeval (r σ : L) (itp Y.p Y.kb) + ∑ j, Y.τ.ψ j (y (.inr (.inl j), σ))
  v r y σ := aeval (r σ : L) (itp Y.p Y.kc) + Y.Z (r σ) ^ 2 * ∑ i : Fin m, (r σ : L) ^ (i : ℕ) * Y.c0 i +
    ∑ j, Y.τ.ψ j (y (.inr (.inr j), σ))
noncomputable def ex (ρ : L) : Cl Je J → Wc → L :=
  Sum.elim 0 (Sum.elim 0 fun j a => Y.Z ρ ^ 2 * ∑ i : Fin m, ρ ^ (i : ℕ) * Y.cc i j a)
noncomputable def wgt (ρ : L) (q : Cl Je J) : Wc ⊕ (Cl Je J × Gp) ⊕ Qc → L :=
  Sum.elim (fun a => ∑ g, algebraMap B L (Y.co q g a) * lag Y.p (.inl g) ρ + Y.ex ρ q a)
    (Sum.elim (fun z => if z.1 = q then lag Y.p (.inr z.2) ρ else 0) fun c => if q = Y.vo then Y.Z ρ * aeval ρ (Y.qb c) else 0)
/-- The weights of the parts. -/
noncomputable def a (r : ∀ σ, Y.gates.Rs σ) (z : Cl Je J × S) (i : D) (ω : I) : L :=
  (Y.τ.ψ (Y.tw z.1)).symm (Y.wgt (r z.2) z.1 (Y.cell (i, ω)))
noncomputable abbrev inner := Y.gates.inner Y.a
/-- What the wires give to a part. -/
noncomputable def rest (w : Wc → B) (ρ : L) (q : Cl Je J) : L :=
  ∑ g, algebraMap B L (Y.pc w 0 q (.inl g)) * lag Y.p (.inl g) ρ + ∑ a, algebraMap B L (Y.τ.φ (Y.tw q) (w a)) * Y.ex ρ q a

theorem part (r : ∀ σ, Y.gates.Rs σ) (t : D → I → B) (q σ) : Y.τ.ψ (Y.tw q) (∑ i, ∑ ω, t i ω • Y.a r (q, σ) i ω) =
    Y.rest (Y.wires t) (r σ) q + ∑ g, algebraMap B L (Y.τ.φ (Y.tw q) (Y.pads t (q, g))) * lag Y.p (.inr g) (r σ : L) +
      if q = Y.vo then Y.Z (r σ) * aeval (r σ : L) (Y.gates.Q t) else 0 := by
  rw [← Fintype.sum_prod_type', ← Y.cell.symm.sum_comp, map_sum]
  simp only [a, Algebra.smul_def, map_mul, RingEquiv.apply_symm_apply, Tw.comm, Prod.mk.eta, Equiv.apply_symm_apply]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, add_assoc]
  refine congrArg₂ _ ?_ (congrArg₂ _ ?_ ?_)
  · simp only [wgt, rest, pc, Sum.elim_inl, mul_add, sum_add_distrib, map_sum, map_mul, mul_sum, sum_mul]
    rw [sum_comm]
    exact congrArg₂ _ (sum_congr rfl fun g _ => sum_congr rfl fun a _ => by simp only [wires, rd]; ring) rfl
  · rw [Fintype.sum_prod_type, sum_eq_single q (fun q' _ h => by simp [wgt, h]) (by simp)]
    simp [wgt, pads, rd]
  · split_ifs with h
    · subst h
      simp only [wgt, Sum.elim_inr, ite_true, gates, map_sum, map_mul, aeval_C, mul_sum, show Y.tw Y.vo = Y.τ.o from rfl, Tw.φo, rd]
      exact sum_congr rfl fun c _ => by ring
    · simp [wgt, h]
theorem at_sum {K : Type} [Fintype K] (k : G0 ⊕ Gp → B) (u : K → G0 ⊕ Gp → B) (ρ : L) :
    aeval ρ (itp Y.p fun g => k g + ∑ j, u j g) = aeval ρ (itp Y.p k) + ∑ j, (∑ g, algebraMap B L (u j (.inl g)) *
      lag Y.p (.inl g) ρ + ∑ g, algebraMap B L (u j (.inr g)) * lag Y.p (.inr g) ρ) := by
  simp only [itp_sum, map_add, map_sum, add_mul, sum_mul, sum_add_distrib (s := (univ : Finset (G0 ⊕ Gp)))]
  rw [sum_comm]
  simp only [Fintype.sum_sum_type]
/-- True parts give the values of e, f, v. -/
theorem vals (r y t) (h : Y.inner.True r y t) : Y.gates.Vals r y t := fun σ => by
  have P := fun q => (congrArg (Y.τ.ψ (Y.tw q)) (h (q, σ))).trans (Y.part r t q σ)
  refine ⟨.trans ?_ (Y.at_sum _ _ _).symm, .trans ?_ (Y.at_sum _ _ _).symm, ?_⟩
  · exact congrArg _ (sum_congr rfl fun j _ => (P (.inl j)).trans (by simp [rest, ex, vo, pc]))
  · exact congrArg _ (sum_congr rfl fun j _ => (P (.inr (.inl j))).trans (by simp [rest, ex, vo, pc]))
  · have e : Y.gates.at' (Y.gates.c t) (r σ) = _ := Y.at_sum _ _ _
    have s : ∑ j, Y.τ.ψ j (y (.inr (.inr j), σ)) = _ := sum_congr rfl fun j _ => P (.inr (.inr j))
    have c : ∑ j, ∑ a, algebraMap B L (Y.τ.φ j (Y.wires t a)) * (Y.Z (r σ) ^ 2 * ∑ i : Fin m, (r σ : L) ^ (i : ℕ) * Y.cc i j a) =
        Y.Z (r σ) ^ 2 * ∑ i : Fin m, (r σ : L) ^ (i : ℕ) * ∑ j, ∑ a, Y.cc i j a * algebraMap B L (Y.τ.φ j (Y.wires t a)) := by
      simp only [mul_sum]
      rw [sum_comm (s := (univ : Finset (Fin m)))]
      refine sum_congr rfl fun j _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun a _ => by ring
    simp only [rest, ex, vo, tw, pc, Sum.elim_inl, Sum.elim_inr, id, sum_add_distrib, Sum.inr.injEq, sum_ite_eq', mem_univ,
      ite_true, c] at s e
    rw [e]
    show _ + _ + _ = _ + Y.Z _ * _ + Y.Z _ ^ 2 * ∑ i : Fin m, _ * Y.claim i _
    simp only [s, claim, mul_add, sum_add_distrib]
    ring

/-- The relation on the wires: data gates and claims. -/
def Rel (w : Wc → B) : Prop := (∀ g, Y.gx w 0 (.inl g) * Y.gb w 0 (.inl g) = Y.gc w 0 (.inl g)) ∧ ∀ i, Y.claim i w = 0
theorem rel_of_wit {t} (h : Y.inner.Wit t) : Y.Rel (Y.wires t) := ⟨fun g => h.1 (.inl g), h.2⟩
structure OK : Prop where
  deg : ∀ c, (Y.qb c).natDegree < Fintype.card (G0 ⊕ Gp)
  onto : ∀ q : B[X], q.natDegree < Fintype.card (G0 ⊕ Gp) → ∃ u : Qc → B, ∑ c, C (u c) * Y.qb c = q
  ext : 1 < finrank B L
  pads : Fintype.card Gp = finrank B L * Fintype.card S
  apart : ∀ r : ∀ σ, Y.Rs σ, Apart B fun σ => (r σ : L)
variable [Nonempty (G0 ⊕ Gp)]
/-- Soundness of the laid system reads only the degrees of qb. -/
theorem sound (deg : ∀ c, (Y.qb c).natDegree < Fintype.card (G0 ⊕ Gp)) :
    Y.inner.Sound (∏ σ, ((2 * Fintype.card (G0 ⊕ Gp) + m - 1 : ℕ) : ℝ) / #(Y.Rs σ)) :=
  Y.gates.sound Y.a (fun _ => lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ fun c _ =>
    (natDegree_C_mul_le _ _).trans (Nat.le_sub_one_of_lt (deg c))) (Nat.sub_one_lt Fintype.card_ne_zero)) Y.vals
/-- Pads are uniform given that the pad gates hold. -/
def Pads (w : Wc → B) : Set (Cl Je J × Gp → B) :=
  {π | ∀ g, Y.gx w π (.inr g) * Y.gb w π (.inr g) = Y.gc w π (.inr g)}
noncomputable def put (w : Wc → B) (π : Cl Je J × Gp → B) (i : D) (ω : I) : B :=
  Sum.elim w (Sum.elim π (Classical.epsilon fun u : Qc → B => itp Y.p (Y.gx w π) * itp Y.p (Y.gb w π) - itp Y.p (Y.gc w π) =
    Lagrange.nodal univ Y.p * ∑ c, C (u c) * Y.qb c)) (Y.cell (i, ω))
theorem put_w (w π) : Y.wires (Y.put w π) = w := funext fun a => by simp [wires, rd, put]
theorem put_π (w π) : Y.pads (Y.put w π) = π := funext fun a => by simp [pads, rd, put]
noncomputable def tru (r : ∀ σ, Y.gates.Rs σ) (t : D → I → B) (z : Cl Je J × S) : L := ∑ i, ∑ ω, t i ω • Y.a r z i ω
variable {Y} (h : Y.OK) {w : Wc → B} (hw : Y.Rel w)
include h hw
theorem put_test (r) {π} (hπ : π ∈ Y.Pads w) : Y.gates.test r (Y.tru r (Y.put w π)) := fun σ => by
  obtain ⟨q, dq, e⟩ := quot Y.p (Y.gx w π) (Y.gb w π) (Y.gc w π) (Sum.rec hw.1 hπ)
  obtain ⟨u, rfl⟩ := h.onto q dq
  have s := congrArg (aeval (r σ : L)) (Classical.epsilon_spec (p := fun u : Qc → B => itp Y.p (Y.gx w π) *
    itp Y.p (Y.gb w π) - itp Y.p (Y.gc w π) = Lagrange.nodal univ Y.p * ∑ c, C (u c) * Y.qb c) ⟨u, e⟩)
  obtain ⟨a, b, c⟩ := Y.vals r (Y.tru r (Y.put w π)) _ (fun _ => rfl) σ
  rw [a, b, c]
  show aeval _ (itp Y.p (Y.gc _ _)) + aeval _ (Lagrange.nodal univ Y.p) * aeval _ (∑ c, C (Y.rd _ (.inr (.inr c))) * Y.qb c) +
    _ * ∑ i : Fin m, _ * Y.claim i _ = aeval _ (itp Y.p (Y.gx _ _)) * aeval _ (itp Y.p (Y.gb _ _))
  rw [map_sub, map_mul, map_mul] at s
  simp only [put_w, put_π, hw.2, mul_zero, sum_const_zero, add_zero, rd, put, Prod.mk.eta, Equiv.apply_symm_apply, Sum.elim_inr]
  linear_combination -s
theorem put_bij (r : ∀ σ, Y.gates.Rs σ) :
    Set.BijOn (fun π => Y.tru r (Y.put w π)) (Y.Pads w) {y | Y.gates.test r y} := by
  have cau := cauchy Y.p h.ext h.pads (h.apart r)
  have P : ∀ π q σ, q ≠ Y.vo → Y.τ.ψ (Y.tw q) (Y.tru r (Y.put w π) (q, σ)) = Y.rest w (r σ) q +
      ∑ g, algebraMap B L (Y.τ.φ (Y.tw q) (π (q, g))) * lag Y.p (.inr g) (r σ : L) := fun π q σ n => by
    rw [tru, Y.part, put_w, put_π, ite_eq_right n, add_zero]
  have off : ∀ {M : Type} [AddCommGroup M] (f f' : J → M), (∀ j ≠ Y.τ.o, f j = f' j) →
      ∑ j, f j - f Y.τ.o = ∑ j, f' j - f' Y.τ.o := fun f f' e => by
    rw [← sum_erase_eq_sub (mem_univ _), ← sum_erase_eq_sub (mem_univ _)]
    exact sum_congr rfl fun j hj => e j (ne_of_mem_erase hj)
  have nv : ∀ j ≠ Y.τ.o, (Sum.inr (.inr j) : Cl Je J) ≠ Y.vo := fun j n e => n (Sum.inr.inj (Sum.inr.inj e))
  have same : ∀ π π' : Cl Je J × Gp → B, (∀ q ≠ Y.vo, ∀ g, π (q, g) = π' (q, g)) → ∀ g,
      Y.gx w π (.inr g) * Y.gb w π (.inr g) - Y.gc w π (.inr g) + π (Y.vo, g) =
      Y.gx w π' (.inr g) * Y.gb w π' (.inr g) - Y.gc w π' (.inr g) + π' (Y.vo, g) := fun π π' e g => by
    have := off (fun j => Y.τ.φ j (π (.inr (.inr j), g))) (fun j => Y.τ.φ j (π' (.inr (.inr j), g))) fun j n => by
      rw [e _ (nv j n)]
    simp only [Tw.φo] at this
    simp only [gx, gb, gc, pc, tw, vo, Sum.elim_inr, Sum.elim_inl, id, fun j => e (.inl j) Sum.inl_ne_inr,
      fun j => e (.inr (.inl j)) fun z => Sum.inl_ne_inr (Sum.inr.inj z)]
    linear_combination -this
  refine ⟨fun π hπ => put_test h hw r hπ, fun π hπ π' hπ' e => ?_, fun y hy => ?_⟩
  · have o : ∀ q ≠ Y.vo, ∀ g, π (q, g) = π' (q, g) := fun q n g => (Y.τ.φ (Y.tw q)).injective (congrFun
      (cau.1 (a₁ := fun g => Y.τ.φ (Y.tw q) (π (q, g))) (a₂ := fun g => Y.τ.φ (Y.tw q) (π' (q, g))) (funext fun σ =>
        add_left_cancel ((P π q σ n).symm.trans ((congrArg _ (congrFun e (q, σ))).trans (P π' q σ n))))) g)
    refine _root_.funext fun ⟨q, g⟩ => Classical.by_cases (fun n : q = Y.vo => ?_) fun n => o q n g
    have := same π π' o g
    rw [hπ g, hπ' g] at this
    simpa [n] using this
  · choose u hu using fun q => cau.2 fun σ => Y.τ.ψ (Y.tw q) (y (q, σ)) - Y.rest w (r σ) q
    let π0 : Cl Je J × Gp → B := fun z => (Y.τ.φ (Y.tw z.1)).symm (u z.1 z.2)
    let π : Cl Je J × Gp → B := fun z => if z.1 = Y.vo then
      Y.gx w π0 (.inr z.2) * Y.gb w π0 (.inr z.2) - Y.gc w π0 (.inr z.2) + π0 (Y.vo, z.2) else π0 z
    have o : ∀ q ≠ Y.vo, ∀ g, π (q, g) = π0 (q, g) := fun q n g => ite_eq_right n
    have hπ : π ∈ Y.Pads w := fun g => by
      have := same π π0 o g
      have v : π (Y.vo, g) = _ := ite_eq_left rfl
      linear_combination this - v
    have e : ∀ q ≠ Y.vo, ∀ σ, Y.tru r (Y.put w π) (q, σ) = y (q, σ) := fun q n σ => (Y.τ.ψ (Y.tw q)).injective (by
      have := congrFun (hu q) σ
      simp only [P π q σ n, o q n, π0, RingEquiv.apply_symm_apply] at this ⊢
      linear_combination this)
    refine ⟨π, hπ, _root_.funext fun ⟨q, σ⟩ => Classical.by_cases (fun n : q = Y.vo => ?_) fun n => e q n σ⟩
    have t1 := put_test h hw r hπ σ
    have t2 := hy σ
    have := off (fun j => Y.τ.ψ j (Y.tru r (Y.put w π) (.inr (.inr j), σ))) (fun j => Y.τ.ψ j (y (.inr (.inr j), σ)))
      fun j n => by rw [e _ (nv j n)]
    simp only [gates, Tw.ψo, fun j => e (.inl j) Sum.inl_ne_inr,
      fun j => e (.inr (.inl j)) fun z => Sum.inl_ne_inr (Sum.inr.inj z)] at t1 t2 this
    subst n
    show Y.tru r (Y.put w π) (.inr (.inr Y.τ.o), σ) = y (.inr (.inr Y.τ.o), σ)
    linear_combination t1 - t2 - this
/-- The honest filling for wires in the relation. -/
noncomputable def fill : Y.inner.Fill (Cl Je J × Gp → B) :=
  ⟨Y.Pads w, Y.put w, fun r π => Y.tru r (Y.put w π), fun _ _ _ _ => rfl, put_bij h hw⟩
end Lay
end LoggedLedger.ApprovalProof
