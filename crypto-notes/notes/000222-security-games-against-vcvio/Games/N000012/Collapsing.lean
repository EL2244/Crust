import SpongeBoundStatements
import Games.N000012.KitAll
/-! Note 000012 (sponges over a random permutation). Because measurements can be deferred, the collision bound holds for all quantum programs of note 000005. -/
open Sylvanite Sylvanite.Quantum Matrix Finset Classical ENNReal QueryEngine QueryEngine.IdealPermModel Games.N000012.Kit
set_option linter.unusedSectionVars false
attribute [-instance] Fintype.decidablePiFintype
noncomputable section
namespace Games.N000012.Collapsing
variable {M α : Type} [Fintype M] {b : ℕ}

/-- The permutation and its inverse as one function. -/
def both (σ : Equiv.Perm (Bits b)) (x : Bool × Bits b) : Bits b := if x.1 then σ.symm x.2 else σ x.2

/-- The state `v` with a further register at `z`. -/
def beside' {Z : Type} (z : Z) (v : M × Bits b → ℂ) (u : (M × Z) × Bits b) : ℂ := if u.1.2 = z then v (u.1.1, u.2) else 0

/-- A run of unitaries whose further register, read at the end, has the law `val`. -/
def Defers (α : Type) (q : ℕ) (val : Equiv.Perm (Bits b) → (α → Prop) → (M × Bits b → ℂ) → ℝ) : Prop :=
  ∃ (Z : Type) (_ : Fintype Z) (z : Z) (out : Z → α) (P : XRun (M × Z) b), P.q = q ∧
    ∀ σ E v, ∑ u, (if E (out u.1.2) then ‖(P.mat σ q *ᵥ beside' z v) u‖ ^ 2 else 0) = val σ E v

theorem uni {W : Type} [Fintype W] [DecidableEq W] {m : Matrix W W ℂ} : UniM m ↔ mᴴ * m = 1 :=
  ⟨fun h => by convert h.1, fun h => ⟨by convert h, by have : m * mᴴ = 1 := mul_eq_one_comm.1 h; convert this⟩⟩

theorem add_apply {W : Type} [Fintype W] (f : W → Bits b) (v : W × Bits b → ℂ) (u) : (pm (fun a => (a.1, a.2 + f a.1)) *ᵥ v) u = v (u.1, u.2 - f u.1) := by
  rw [mulVec, dotProduct, sum_eq_single (u.1, u.2 - f u.1)]
  · simp [pm]
  · rintro w - ne
    rw [pm, of_apply, if_neg, zero_mul]
    intro e; exact ne (by first | (rw [e]; simp) | (rw [← e]; simp))
  · simp

theorem mat_succ {W : Type} [Fintype W] (P : XRun W b) (σ j s) : P.mat σ (j + 1) *ᵥ s = P.v (j + 1) *ᵥ fun u =>
    (P.mat σ j *ᵥ s) (u.1, u.2 - if P.on j u.1 then both σ (P.inv j u.1, P.ad j u.1) else 0) := by
  rw [XRun.mat, ← mulVec_mulVec, ← mulVec_mulVec]
  exact congrArg _ (funext (add_apply (fun w => if P.on j w then both σ (P.inv j w, P.ad j w) else 0) _))

section
variable {ι Y : Type} [Fintype ι] [Fintype Y] {Z : ι → Type} [∀ i, Fintype (Z i)]

def sort : (M × Σ i, Z i) × Y ≃ Σ i, (M × Z i) × Y :=
  ⟨fun u => ⟨u.1.2.1, (u.1.1, u.1.2.2), u.2⟩, fun u => ((u.2.1.1, ⟨u.1, u.2.1.2⟩), u.2.2), fun _ => rfl, fun _ => rfl⟩

theorem split {β} [AddCommMonoid β] (f : (M × Σ i, Z i) × Y → β) : ∑ u, f u = ∑ i, ∑ x : (M × Z i) × Y, f ((x.1.1, ⟨i, x.1.2⟩), x.2) :=
  (sort.symm.sum_comp f).symm.trans (Fintype.sum_sigma _)

/-- In the part `i` of the further register, `V i` acts. -/
def blocks (V : ∀ i, Matrix ((M × Z i) × Y) ((M × Z i) × Y) ℂ) : Matrix ((M × Σ i, Z i) × Y) ((M × Σ i, Z i) × Y) ℂ := (blockDiagonal' V).submatrix sort sort

theorem blocks_uni {V : ∀ i, Matrix ((M × Z i) × Y) ((M × Z i) × Y) ℂ} (h : ∀ i, UniM (V i)) : UniM (blocks V) := uni.2 (by
  rw [blocks, conjTranspose_submatrix, submatrix_mul_equiv, blockDiagonal'_conjTranspose, ← blockDiagonal'_mul,
    show (fun i => (V i)ᴴ * V i) = 1 from funext fun i => uni.1 (h i), blockDiagonal'_one, submatrix_one_equiv])

theorem blocks_apply (V : ∀ i, Matrix ((M × Z i) × Y) ((M × Z i) × Y) ℂ) (s i) (x : (M × Z i) × Y) :
    (blocks V *ᵥ s) ((x.1.1, ⟨i, x.1.2⟩), x.2) = (V i *ᵥ fun y => s ((y.1.1, ⟨i, y.1.2⟩), y.2)) x := by
  rw [mulVec, dotProduct, split]
  refine (sum_eq_single i (fun j _ ne => sum_eq_zero fun y _ => mul_eq_zero_of_left (blockDiagonal'_apply_ne V x y ne.symm) _) (by simp)).trans ?_
  exact sum_congr rfl fun y _ => congrArg (· * _) (blockDiagonal'_apply_eq V i x y)

/-- A unitary that writes the outcome of an instrument into the further register. -/
theorem exists_writer [DecidableEq (M × Y)] (n) {Z : Fin n → Type} [∀ i, Fintype (Z i)] (K : Fin n → Matrix (M × Y) (M × Y) ℂ) (h : ∑ i, (K i)ᴴ * K i = 1)
    (z : ∀ i, Z i) (z₀ : Σ i, Z i) : ∃ D : Matrix ((M × Σ i, Z i) × Y) ((M × Σ i, Z i) × Y) ℂ, UniM D ∧ ∀ (v : M × Y → ℂ) i (y : (M × Z i) × Y),
      (D *ᵥ fun u => @ite _ (u.1.2 = z₀) (propDecidable _) (v (u.1.1, u.2)) 0) ((y.1.1, ⟨i, y.1.2⟩), y.2) = if y.1.2 = z i then (K i *ᵥ v) (y.1.1, y.2) else 0 := by
  let J : Matrix ((M × Σ i, Z i) × Y) ((M × Σ i, Z i) × Y) ℂ := of fun w u => if w.1.2.2 = z _ then K w.1.2.1 (w.1.1, w.2) (u.1.1, u.2) else 0
  obtain ⟨D, uD, hD⟩ := exists_unitary J {u | u.1.2 = z₀} fun u hu u' hu' => by
    have := congrFun (congrFun h (u.1.1, u.2)) (u'.1.1, u'.2)
    simp only [Matrix.sum_apply, mul_apply, conjTranspose_apply, one_apply, Prod.ext_iff, Fintype.sum_prod_type] at this
    rw [mul_apply, split, one_apply]
    simp only [Fintype.sum_prod_type, J, conjTranspose_apply, of_apply, Prod.ext_iff, show u.1.2 = u'.1.2 from hu.trans hu'.symm, and_true, ← this]
    simp [apply_ite star]
  refine ⟨D, uni.2 uD, fun v i y => ?_⟩
  rw [mulVec, dotProduct, sum_congr rfl (g := fun u => J _ u * @ite _ (u.1.2 = z₀) (propDecidable _) (v (u.1.1, u.2)) 0) fun u _ => by
    by_cases c : u.1.2 = z₀; exacts [by rw [hD u c], by simp [c]]]
  by_cases c : y.1.2 = z i <;> simp [J, c, Fintype.sum_prod_type, mulVec, dotProduct]
end

theorem Defers.act [Nonempty M] {q} (I : Instr (M × Bits b)) {val : Fin I.n → _} (h : ∀ i, Defers α q (val i)) :
    Defers α q fun σ E v => ∑ i, val i σ E (I.K i *ᵥ v) := by
  choose Z fZ z out P hq hP using h
  have : Nonempty (Fin I.n) := by
    by_contra e; have := congrFun (congrFun I.sum (Classical.arbitrary _)) (Classical.arbitrary _)
    rw [not_nonempty_iff] at e; simp at this
  obtain ⟨D, uD, hD⟩ := exists_writer _ I.K I.sum z ⟨Classical.arbitrary _, z _⟩
  let X : XRun (M × Σ i, Z i) b := ⟨q, fun j => blocks (fun i => (P i).v j) * if j = 0 then D else 1,
    fun j => RegisterAdd.mul (blocks_uni fun i => (P i).uv j) (by split; exacts [uD, uni.2 (by simp)]), fun j w => (P w.2.1).ad j (w.1, w.2.2),
    fun j w => (P w.2.1).inv j (w.1, w.2.2), fun j w => (P w.2.1).on j (w.1, w.2.2)⟩
  refine ⟨Σ i, Z i, inferInstance, ⟨Classical.arbitrary _, z _⟩, fun y => out _ y.2, X, rfl, fun σ E v => ?_⟩
  rw [split]
  refine sum_congr rfl fun i _ => .trans (sum_congr rfl fun x _ => ?_) (hP i σ E _)
  suffices ∀ j (x : (M × Z i) × Bits b), (X.mat σ j *ᵥ beside' ⟨Classical.arbitrary _, z _⟩ v) ((x.1.1, ⟨i, x.1.2⟩), x.2) =
    ((P i).mat σ j *ᵥ beside' (z i) (I.K i *ᵥ v)) x by rw [this]
  intro j
  induction j with
  | zero => intro x; simp only [XRun.mat, X, ← mulVec_mulVec, if_true]; rw [blocks_apply]; congr 2; exact funext (hD v i)
  | succ j ih =>
    intro x
    rw [mat_succ, mat_succ, show X.v (j + 1) = blocks fun i => (P i).v (j + 1) from Matrix.mul_one _, blocks_apply]
    congr 2; funext y; exact ih (y.1, y.2 - if (P i).on j y.1 then both σ ((P i).inv j y.1, (P i).ad j y.1) else 0)

/-- Every algorithm with `q` queries is a run of `q` queries. -/
theorem defers [Nonempty M] (d : Alg (Bool × Bits b) (Bits b) M α) {q} (h : (dice d).Cost queries q) :
    Defers α q fun σ E v => mass id (adds (both σ)) E d v := by
  induction d generalizing q with
  | pure a =>
    refine ⟨Unit, inferInstance, (), fun _ => a, ⟨q, fun _ => 1, fun _ => uni.2 (by simp), 0, fun _ _ => false, fun _ _ => false⟩, rfl, fun σ E v => ?_⟩
    have (j : ℕ) : XRun.mat (⟨q, fun _ => 1, fun _ => uni.2 (by simp), 0, fun _ _ => false, fun _ _ => false⟩ : XRun (M × Unit) b) σ j = 1 := by
      induction j with
      | zero => rfl
      | succ j ih => rw [XRun.mat, ih]; ext; simp [pm, one_apply, eq_comm]
    by_cases e : E a <;> simp [this, mass, e, beside', Fintype.sum_prod_type]
  | unif n k ih =>
    convert Defers.act (die n) fun i => ih i (cost_sample.1 h i) using 4 with σ E v
    simp only [mass, die, smul_mulVec, one_mulVec, mass_smul, ← mul_sum, inv_pow]
    rw [Real.sq_sqrt (by positivity), div_eq_inv_mul]; rfl
  | query x k ih =>
    obtain ⟨a, h⟩ := cost_query.1 h
    obtain I | c := x
    · exact Defers.act I fun i => ih i (h i)
    · obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ q from a)
      obtain ⟨Z, fZ, z, out, P, -, hP⟩ := ih () (q := q) (h ())
      let X : XRun (M × Z) b := ⟨q + 1, fun j => j.casesOn 1 P.v, fun j => j.casesOn (uni.2 (by simp)) P.uv, fun j => j.casesOn (fun w => (c w.1).2) P.ad,
        fun j => j.casesOn (fun w => (c w.1).1) P.inv, fun j => j.casesOn (fun _ => true) P.on⟩
      refine ⟨Z, fZ, z, out, X, rfl, fun σ E v => .trans ?_ (hP σ E _)⟩
      suffices ∀ j, X.mat σ (j + 1) *ᵥ beside' z v = P.mat σ j *ᵥ beside' z (adds (both σ) c *ᵥ v) by rw [this]
      intro j
      induction j with
      | zero =>
        rw [mat_succ, show X.mat σ 0 = 1 from rfl, one_mulVec]
        exact congrArg (P.v 0 *ᵥ ·) (funext fun u => by simp [X, beside', adds_apply])
      | succ j ih => rw [mat_succ, mat_succ P, ih]

variable {G : Reg (Bool × Bits b)} {I Dg In : Type} {S : Spg (Bits b) I Dg} {pad : In → List (Bits b)}

/-- The chance that the program, asking a uniform permutation and its inverse, returns two inputs with one digest. -/
def collides (H : Equiv.Perm (Bits b) → In → Dg) (c : Quantum.Prog (fun _ => Bits b) G (Bool × Bits b) (fun _ => Bits b) (In × In)) : ℝ≥0∞ :=
  Ex (PMF.uniformOfFintype (Equiv.Perm (Bits b))) fun σ => Pr ((den Comp.ask c).eval (both σ)) fun o => o.1 ≠ o.2 ∧ H σ o.1 = H σ o.2

/-- A program with `q` queries, where a quantum query counts twice, is matched by a run of the note with `q` queries. -/
theorem collides_le (H : Equiv.Perm (Bits b) → In → Dg) (c : Quantum.Prog (fun _ => Bits b) G (Bool × Bits b) (fun _ => Bits b) (In × In)) {q}
    (hq : c.Cost (weight 2 fun _ => 1) q) : ∃ (W : Type) (_ : Fintype W) (𝒮 : Run W (Bits b)) (i : W → ℂ) (out : W → Fin 2 → In),
      𝒮.q = q ∧ ∑ w, ‖i w‖ ^ 2 = 1 ∧ (collides H c).toReal ≤
        prob (fun σ w => if out w 0 ≠ out w 1 ∧ H σ (out w 0) = H σ (out w 1) then (𝒮.mat σ 𝒮.q *ᵥ i) w else 0) fun _ => True := by
  have r (H) (c : Quantum.Prog (fun _ => Bits b) G (Bool × Bits b) (fun _ => Bits b) (In × In)) (E) : Pr ((den Comp.ask c).eval H) E =
      Ex (c.run (fun x ψ => (step Comp.ask x ψ).eval H) G.init) fun o => if E o.1 then 1 else 0 := by
    change Pr (Comp.eval _ (Comp.bind _ _)) _ = _
    simp only [Pr_eq_Ex, eval_bind, Ex_bind, Function.comp, Comp.eval, Ex_pure, eval_sim]
  obtain ⟨d, hd, le⟩ := exists_fix_seen (PMF.uniformOfFintype (Equiv.Perm (Bits b))) (fun _ => ()) (fun σ x ψ => (step Comp.ask x ψ).eval (both σ))
    (fun _ => G.init) (g := fun σ (o : (In × In) × _) => if o.1.1 ≠ o.1.2 ∧ H σ o.1.1 = H σ o.1.2 then 1 else 0) (fun _ _ => by split <;> simp) fun _ => c
  obtain ⟨Z, _, z, out, P, e, hP⟩ := defers (steps (d ())) (cost_query.1 (algorithm_cost ((hd ()).cost hq)) |>.2 (Fintype.equivFin _ default))
  refine ⟨_, inferInstance, P.run, beside' z (empty G.init.1), fun w => ![(out w.1.2).1, (out w.1.2).2], e, ?_, ?_⟩
  · simpa [beside', empty, Fintype.sum_prod_type, apply_ite] using G.init.2
  · have m (σ) := mass_steps (both σ) (fun o => o.1 ≠ o.2 ∧ H σ o.1 = H σ o.2) (d ()) G.init
    simp only [eval_sim] at m
    refine toReal_le_of_le_ofReal (by unfold prob; positivity) (le_trans (by simp only [collides, r]; convert le) (le_of_eq ?_))
    rw [prob, ofReal_div_of_pos (by positivity), ofReal_sum_of_nonneg fun _ _ => by positivity, Ex, tsum_fintype, div_eq_mul_inv, sum_mul]
    refine sum_congr rfl fun σ _ => ?_
    rw [mul_comm, PMF.uniformOfFintype_apply, Fintype.card_perm, ofReal_natCast]
    congr 1
    refine .trans (by convert (m σ).symm) (congrArg _ ((hP σ _ _).symm.trans (sum_congr rfl fun u _ => ?_)))
    rw [if_pos trivial, show P.run.q = P.q from rfl, P.run_mat, e]
    by_cases w : (out u.1.2).1 ≠ (out u.1.2).2 ∧ H σ (out u.1.2).1 = H σ (out u.1.2).2
    · rw [if_pos w, if_pos (by exact w)]
    · rw [if_neg w, if_neg (by exact w)]; simp

/-- Part (a) of the bound for all quantum programs of note 000005. -/
theorem collision (P : S.Pad pad) {p pc pc' : ℝ} (fl : S.Flat p pc) (hc : pc' = pc ∨ pc' = 0 ∧ S.ℓ ≤ 1 ∧ pc ≤ p)
    (c : Quantum.Prog (fun _ => Bits b) G (Bool × Bits b) (fun _ => Bits b) (In × In)) {q t} (hq : c.Cost (weight 2 fun _ => 1) q)
    (e : t = q + 2 * S.ℓ) (t1 : 1 ≤ t) (ht : 4096 * t ≤ Fintype.card (Bits b)) :
    (collides (S.hash pad) c).toReal ≤ (√(1.34 * (t + 1) ^ 3 * (p + pc')) + nu (Fintype.card (Bits b)) t) ^ 2 := by
  obtain ⟨W, _, 𝒮, i, out, rfl, hi, le⟩ := collides_le (S.hash pad) c hq
  exact le.trans (by convert SpongeResults.sponge_collision P fl hc hi t1 ht out e)

/-- At width 1600 and rate 1088, with 256-bit digests. -/
theorem keccak {G : Reg (Bool × Bits 1600)} {ℓ q} (l1 : 1 ≤ ℓ) (c : Quantum.Prog (fun _ => Bits 1600) G _ (fun _ => Bits 1600) _)
    (hq : c.Cost (weight 2 fun _ => 1) q) (h : q + 2 * ℓ ≤ 2 ^ 80) : (collides (Fips202.digest 1088 ℓ 256) c).toReal ≤ 1 / 2 ^ 15 := by
  obtain ⟨W, _, 𝒮, i, out, rfl, hi, le⟩ := collides_le (Fips202.digest 1088 ℓ 256) c hq
  exact le.trans (by convert SpongeResults.keccak_collision 𝒮 hi l1 out h)

end Games.N000012.Collapsing
