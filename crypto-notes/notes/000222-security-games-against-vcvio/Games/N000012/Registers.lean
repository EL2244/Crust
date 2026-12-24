import HashSignerSecurity.HiddenSetPerQuery
import Games.Layer.Quantum
import Games.Layer.Cost
/-! Note 000012 on hash signers: a quantum program of note 000005 whose coins are fixed is a quantum attacker of the note, with the same chances and counts. -/
open Sylvanite Sylvanite.Quantum ENNReal Matrix Finset Classical HashSigs
open HashSigs.QuantumForgery (Hs prob tot ind orc nq nc)
set_option linter.unusedSectionVars false
noncomputable section
namespace Games.N000012.Registers
variable {Q Y A α : Type} {R : Q → Type} [Fintype Q] [Nonempty Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] {M : Reg Q}
  (ask : Q → Y) (read : ∀ q, A → R q)

instance : Finite (Query R M) := Finite.of_injective (fun j => (j.at', j.σ)) (by rintro ⟨⟩ ⟨⟩ h; simpa using h)

/-- A function that has the answer `a` at the point `x`. -/
def only (x : Option Q) (a : A) : ∀ q, R q := x.elim (Classical.arbitrary _) fun q => Function.update (Classical.arbitrary _) q (read q a)

/-- The register: the point to read, the register of the program, and the query that is under way. -/
def reg (M : Reg Q) : QuantumForgery.Reg Y A where
  X := Option Q
  Z := Option (Query R M) × M.W
  fZ := Fintype.ofFinite _
  pt x := ask (x.getD (Classical.arbitrary _))
  act x a := Equiv.prodShear (.refl _) fun j => j.elim (.refl _) fun j => (j.σ (only read x a)).symm

/-- The point that the query under way reads. -/
def point (j : Option (Query R M)) (w : M.W) : Option Q := j.bind (·.at' w)

/-- The state of the program in the register, and back. -/
def put (j : Option (Query R M)) : (M.W → ℂ) →ₗ[ℂ] (reg ask read M).St where
  toFun v := WithLp.toLp 2 fun i => if i.1 = point j i.2.2 ∧ i.2.1 = j then v i.2.2 else 0
  map_add' _ _ := by ext i; exact (ite_add_ite ..).trans (by simp) |>.symm
  map_smul' _ _ := by ext i; simp
def get (j : Option (Query R M)) : (reg ask read M).St →ₗ[ℂ] M.W → ℂ where
  toFun φ w := φ (point j w, j, w)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem get_put (j : Option (Query R M)) (v) : get ask read j (put ask read j v) = v := funext fun _ => if_pos ⟨rfl, rfl⟩

theorem norm_get (j : Option (Query R M)) (φ) : ∑ w, ‖get ask read j φ w‖ ^ 2 ≤ ‖φ‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact (sum_image (s := univ) (g := fun w : M.W => ((point j w, j, w) : (reg ask read M).X × (reg ask read M).Z))
    (f := fun i => ‖φ i‖ ^ 2) fun _ _ _ _ e => congrArg (·.2.2) e).ge.trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity)

theorem norm_put (j : Option (Query R M)) (v) : ‖put ask read j v‖ ^ 2 = ∑ w, ‖v w‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, ← sum_subset (subset_univ (univ.image fun w : M.W => ((point j w, j, w) : (reg ask read M).X × (reg ask read M).Z))),
    sum_image fun _ _ _ _ e => congrArg (·.2.2) e]
  · exact sum_congr rfl fun w _ => congrArg (‖·‖ ^ 2) (if_pos ⟨rfl, rfl⟩)
  · intro i _ h
    have : put ask read j v i = 0 := if_neg fun e => h (mem_image.2 ⟨i.2.2, mem_univ _, Prod.ext e.1.symm (Prod.ext e.2.symm rfl)⟩)
    simp [this]

/-- An instrument of the program, between two places of its state. -/
def apply (j j' : Option (Query R M)) (I : Instr M.W) (i : Fin I.n) : (reg ask read M).St →ₗ[ℂ] (reg ask read M).St :=
  put ask read j' ∘ₗ (I.K i).mulVecLin ∘ₗ get ask read j

theorem apply_le (j j' : Option (Query R M)) (I : Instr M.W) (φ) : ∑ i, ‖apply ask read j j' I i φ‖ ^ 2 ≤ ‖φ‖ ^ 2 := by
  simp only [apply, LinearMap.comp_apply, norm_put]
  exact (I.sum_sq _).trans_le (norm_get ..)

def idle : Instr M.W := unitary 1 (by simp)

/-- A program whose coins are fixed as an attacker of the note. -/
def attacker : Dice (Op R M ⊕ Y) (SumR OpR fun _ => A) α → QuantumForgery.Prog (reg ask read M) α
  | .pure a => .done a
  | .unif _ k => attacker (k 0)
  | .query (.inl (.act I)) k => .meas _ _ (apply_le ask read none none I) fun i => attacker (k i)
  | .query (.inl (.query j)) k => .meas _ _ (apply_le ask read none (some j) idle) fun _ =>
      .qry (.meas _ _ (apply_le ask read (some j) none idle) fun _ => attacker (k ()))
  | .query (.inr y) k => .ask y fun a => attacker (k a)

/-- The calls of a quantum program when the hash function is `f` and `g` answers the classical calls, which are recorded. -/
def served (f : ∀ q, R q) (g : Y → A) : ∀ x : Op R M ⊕ Y, Ket M.W × Hs Y A → PMF (SumR OpR (fun _ => A) x × Ket M.W × Hs Y A)
  | .inl (.act I), s => (I.born s.1).map fun o => (o.1, o.2, s.2)
  | .inl (.query j), s => PMF.pure ((), s.1.perm (j.σ f), s.2)
  | .inr y, s => PMF.pure (g y, s.1, (y, g y) :: s.2)

theorem orc_put {f : ∀ q, R q} {g : Y → A} (h : ∀ q, read q (g (ask q)) = f q) (j : Query R M) (v) :
    orc g (put ask read (some j) v) = put ask read (some j) fun w => v ((j.σ f).symm w) := by
  have keeps (H w) : j.at' ((j.σ H).symm w) = j.at' w := by rw [← j.keeps H, Equiv.apply_symm_apply]
  ext ⟨x, j', w⟩
  by_cases e : j' = some j
  · subst e
    change (if x = j.at' ((j.σ _).symm w) ∧ some j = some j then v ((j.σ _).symm w) else 0) = if x = j.at' w ∧ some j = some j then _ else 0
    simp only [keeps, and_true]
    split
    · subst x
      rw [(Equiv.symm_apply_eq _).2 ((j.reads _ f _ fun q hq => ?_).trans (Equiv.apply_symm_apply ..)).symm]
      rw [keeps] at hq
      simp [only, reg, hq, h]
    · rfl
  · exact (if_neg fun c => e c.2).trans (if_neg fun c => e c.2).symm

theorem prob_smul {G : QuantumForgery.Reg Y A} (g) (E : α → Hs Y A → Prop) (p : QuantumForgery.Prog G α) (θ) (r : ℝ) (ψ) :
    prob g E p θ ((r : ℂ) • ψ) = r ^ 2 * prob g E p θ ψ := by
  unfold prob
  induction p generalizing θ ψ with
  | done o => simp only [tot, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring
  | meas n K hK nx ih => simp only [tot, map_smul, ih, mul_sum]
  | qry p ih =>
    have : orc (g θ) ((r : ℂ) • ψ) = (r : ℂ) • orc (g θ) ψ := rfl
    simp only [tot, QuantumForgery.mass, this, ih, Pi.zero_apply, zero_mul, sum_const_zero, zero_add]
  | ask q nx ih => simp only [tot, ih, Pi.zero_apply, zero_mul, zero_add]

/-- Each event of the output and the record has the same chance. -/
theorem prob_eq {f : ∀ q, R q} {g : Y → A} (h : ∀ q, read q (g (ask q)) = f q) (E : α → Hs Y A → Prop) {c : Prog R M Y (fun _ => A) α} {d}
    (hd : Fix c d) (ψ : Ket M.W) (θ) : ENNReal.ofReal (prob (fun _ => g) E (attacker ask read d) θ (put ask read none ψ.1)) =
      Ex ((dice d).run (served f g) (ψ, θ)) fun o => if E o.1 o.2.2 then 1 else 0 := by
  induction hd generalizing ψ θ with
  | pure a => by_cases e : E a θ <;> simp [attacker, prob, tot, norm_put, ψ.2, ind, e, dice, Comp.run, Ex_pure]
  | sample p k b d _ ih => exact ih ..
  | query x k k' _ ih =>
    obtain (I | j) | y := x
    · simp only [dice, Comp.run, served, Ex_bind, Ex_map, ← ih]
      refine .trans ?_ (sum_eq_born I ψ (V := fun i v => prob (fun _ => g) E (attacker ask read (k' i)) θ (put ask read none v))
        (fun _ _ => QuantumForgery.prob_nonneg ..) fun _ _ _ => by rw [map_smul, prob_smul])
      simp [attacker, prob, tot, apply, get_put]
    · simp only [dice, Comp.run, served, PMF.pure_bind, ← ih]
      simp [attacker, prob, tot, apply, get_put, idle, unitary, QuantumForgery.mass, orc_put ask read h, Ket.perm]
    · simp only [dice, Comp.run, served, PMF.pure_bind, ← ih]
      simp [attacker, prob, tot]

/-- The counts of quantum queries and of the classical calls `ev` are kept. -/
theorem counts (ev : Y → Prop) {c : Prog R M Y (fun _ => A) α} {d} (hd : Fix c d) {m n} (hm : c.Cost (weight 1 fun _ => 0) m)
    (hn : c.Cost (weight 0 fun y => if ev y then 1 else 0) n) : nq (attacker ask read d) m ∧ nc ev (attacker ask read d) n := by
  induction hd generalizing m n with
  | pure a => exact ⟨trivial, trivial⟩
  | sample p k b d _ ih => exact ih (cost_sample.1 hm b) (cost_sample.1 hn b)
  | query x k k' _ ih =>
    obtain ⟨a, hm⟩ := cost_query.1 hm; obtain ⟨b, hn⟩ := cost_query.1 hn
    have := fun r => ih r (hm r) (hn r)
    obtain (I | j) | y := x
    · exact ⟨fun i => (this i).1, fun i => (this i).2⟩
    · exact ⟨fun _ => ⟨_, (Nat.sub_add_cancel a).symm, fun _ => (this ()).1⟩, fun _ _ => (this ()).2⟩
    · exact ⟨fun r => (this r).1, _, (Nat.sub_add_cancel b).symm, fun r => (this r).2⟩

/-- The record holds no more calls than the program's count allows. -/
theorem record_le (f : ∀ q, R q) (g : Y → A) (w : Y → ℕ) {c : Prog R M Y (fun _ => A) α} {n} (h : c.Cost (weight 0 w) n) (s) :
    ∀ o ∈ (c.run (served f g) s).support, (o.2.2.map fun e => w e.1).sum ≤ n + (s.2.map fun e => w e.1).sum := by
  induction h generalizing s with
  | pure a n => intro o h; obtain rfl := (PMF.mem_support_pure_iff ..).1 h; exact Nat.le_add_left ..
  | sample p k n _ ih => intro o h; obtain ⟨b, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h; exact ih b s o h
  | query x k n _ ih =>
    intro o h; obtain ⟨u, m, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    refine (ih _ _ o h).trans ?_
    obtain (I | j) | y := x
    · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m; simp [weight]
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 m; simp [weight]
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 m; simp [weight]; omega

end Games.N000012.Registers
