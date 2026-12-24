import Vrf.Qrom.Proof.Samples.WitnessRuns
import Quantum.Proof.BaseServe
/-! # Witnesses and controls -/
noncomputable section
namespace Vrf.Qrom.Samples.Witness
open Classical Common Quantum Matrix Finset

abbrev two : Regs := { X := Fin 2, V := ZMod 2, W := Unit, K := 1 }
theorem mass_two : mass (S := two) (fun z => if z.2.1 0 = 0 then ((√2 : ℝ) : ℂ)⁻¹ else 0) = 1 := by
  have (x : Fin 1 → Fin 2) : ∑ y : Fin 1 → ZMod 2, ‖if y 0 = 0 then ((√2 : ℝ) : ℂ)⁻¹ else 0‖ ^ 2 = 1 / 2 := by
    rw [sum_eq_single 0 (fun y _ h => by rw [if_neg fun e => h (funext fun i => by rw [Subsingleton.elim i 0]; exact e)]; simp) (by simp)]
    simp
  simp only [mass, Fintype.sum_prod_type, univ_unique, sum_singleton]
  rw [sum_congr rfl fun x _ => this x]; simp
theorem look_two : ∑ o : Fin 2, (diagonal fun z : two.Basis => if z.2.1 0 = o.val then (1 : ℂ) else 0)ᴴ *
    diagonal (fun z : two.Basis => if z.2.1 0 = o.val then (1 : ℂ) else 0) = 1 := by
  rw [Fin.sum_univ_two]; simp only [diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_add, ← diagonal_one]
  exact congrArg _ (funext fun z => by rcases Wit.bit (z.2.1 0) with h | h <;> simp [h])
theorem lead_follow (x) : Lead (fun _ => true) 1 (follow x) := fun _ => ⟨rfl, one_pos, fun _ => trivial⟩
theorem readers_follow : #(readers (S := two) univ follow) = 1 := congrArg card (if_pos ⟨0, rfl⟩)
theorem together : Together := by
  refine ⟨⟨mass_two, fun _ => ⟨lead_follow, by simp [small], le_rfl, look_two.trans (Wit.one_any _ _), fun _ => ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩,
    ⟨readers_follow.trans_le one_le_two, fun _ => ⟨(congrArg (2 - ·) readers_follow).ge, fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩⟩⟩,
    fun h => absurd ((h.2 0).1.trans_eq (congrArg (1 - ·) readers_follow)) (by decide), by norm_num, ?_, by norm_num, fun g => Lifting.still_fixed g _,
    fun ν => Lifting.tabled_random ν _⟩
  linarith [Real.sqrt_two_lt_three_halves]
theorem around : Around := by
  refine ⟨⟨two, _, fun _ => .layer univ (fun x => .ask x .ret) (.ask 0 .ret)⟩,
    ⟨Unit, fun _ => .ret ((), ()), fun x s => (·, s) <$> follow x, fun a _ => .ret a⟩,
    ⟨mass_two, fun _ => ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, by simp, le_rfl, le_rfl, fun _ => trivial⟩⟩,
    fun x _ => ⟨lead_follow x, rfl⟩, fun _ => trivial, fun _ _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, fun _ _ => trivial, fun h => ?_⟩
  exact absurd (h.2.1.trans_eq (congrArg (1 - card ·) (if_pos ⟨(0 : Fin 2), rfl⟩))) (by decide)
theorem pooled : Pooled :=
  ⟨⟨fun _ _ h => ⟨h, fun _ => trivial⟩, fun _ _ h => ⟨h, fun _ => trivial⟩, fun _ _ _ _ => trivial⟩,
    fun h => by simpa using (h 0 true rfl).1, fun h => by simpa using (h.1 (0 : Fin 2) true rfl).1⟩
theorem inhabited : Inhabited := fun I J G X α RG ⟨a⟩ _ ⟨i⟩ =>
  ⟨⟨two⟩, fun _ => ⟨.ret a⟩, ⟨⟨two, 0, fun _ => .ret a⟩⟩, ⟨.fixed fun _ => Classical.arbitrary _⟩, ⟨.pure a⟩,
    fun _ _ => ⟨⟨Unit, fun _ => .ret (i, ()), fun _ _ => .ret (Classical.arbitrary _, ()), fun a _ => .ret a⟩⟩⟩

theorem fits_reader : Fits reader 0 0 1 := ⟨⟨(sum_eq_single (fun i => i.elim0, fun i => i.elim0, ()) (fun z _ h => absurd
  (Prod.ext (funext fun i => i.elim0) (Prod.ext (funext fun i => i.elim0) rfl)) h) fun h => absurd (mem_univ _) h).trans (by simp [reader]), fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
theorem truth_reader : truth reader (.pure true) = 1 := by
  rw [truth_eq fits_reader, ex_pure]; exact (if_pos rfl).trans fits_reader.1.1
theorem bind_zero {β : Type} {p : PMF β} {f : β → PMF Bool} (h : ∀ b, p b = 0 ∨ f b true = 0) : p.bind f true = 0 := by
  rw [PMF.bind_apply]; exact ENNReal.tsum_eq_zero.2 fun b => mul_eq_zero.2 (h b)
theorem not_ends {n m r : ℕ} (h : ∀ s, ours reader n m r false s true = 0) (η : 2 * √2 * n / (m + 1) < (1 : ℝ)) : ¬Ends reader n m r := fun e => by
  have := (e (.pure true) false).1
  rw [truth_reader, guess_eq, ex_pure, h] at this
  simp at this; linarith
theorem born_none {S : Regs} {k : ℕ} (op : Fin (k + 1) → Matrix S.Basis S.Basis ℂ) (ψ) {o} (h : o ≠ 0) (e : op o *ᵥ ψ = 0) :
    born op ψ o = 0 := by
  unfold born
  dsimp only
  split
  · rw [PMF.ofFintype_apply, e, mass_zero, zero_div, ENNReal.ofReal_zero]
  · exact PMF.pure_apply_of_ne _ _ h
theorem diag_zero {B : Type} {_ : Fintype B} {_ : DecidableEq B} {d ψ : B → ℂ} (h : ∀ z, d z = 0 ∨ ψ z = 0) : diagonal d *ᵥ ψ = 0 :=
  funext fun z => (mulVec_diagonal ..).trans (mul_eq_zero.2 (h z))
theorem needsReads : NeedsReads := ⟨fits_reader.1, fun m r => not_ends (fun s => by
  rw [ours, Env.closed, Lifting.law_fixed]
  simp only [simulator, reader, Attacker.shadow, pool, test, Nat.mul_zero, lt_self_iff_false, dite_false, Tree.shadow, fixed]
  refine bind_zero fun o => ?_
  cases h : outcome (Y := Bool) o with
  | none => exact .inr (by simp [Tree.shadow, fixed])
  | some y =>
    refine .inl (born_none _ _ (fun e => by rw [e, outcome, finSuccEquiv_zero] at h; cases h) (diag_zero fun z => ?_))
    exact or_iff_not_imp_right.2 fun u => if_neg fun a => u (if_neg fun b => by
      rw [h, (((mem_filter.1 b.2).2).1 _).2 ⟨_, rfl⟩] at a; cases a)) (by simp)⟩
theorem no_fresh {X : Type} [Fintype X] {n m r : ℕ} (h : r < n + 2 * n * m) (κ) : κ ∉ fresh X n m r := fun u => by
  obtain ⟨a, b⟩ := (mem_filter.1 u).2
  let e : Fin n ⊕ Fin (2 * n) × Fin m → Place X n m := Sum.map .inr id
  have ne (c) : κ (e c) ≠ none := fun w => by obtain ⟨x, hx⟩ := (a _).1 w; cases c <;> cases hx
  have := Fintype.card_le_of_injective (fun c => (κ (e c)).get (Option.ne_none_iff_isSome.1 (ne c))) fun c c' w =>
    Sum.map_injective.2 ⟨Sum.inr_injective, Function.injective_id⟩
      ((b _ _ ((Option.some_get _).symm.trans ((congrArg some w).trans (Option.some_get _)))).resolve_left (ne c))
  simp at this; omega
theorem twice_zero {S : Regs} (A A' : Matrix S.Basis S.Basis ℂ) : A *ᵥ (A' *ᵥ 0) = 0 := by simp
theorem needsSamples : NeedsSamples := ⟨fits_reader, fun m r hm hr => not_ends (fun s => by
  have z : (simulator reader 1 m r false).start = 0 := funext fun z => if_neg fun u => no_fresh hr _ u.2
  rw [ours, Env.closed, Lifting.law_fixed, Attacker.shadow, z]
  simp only [simulator, reader, pool, test, Nat.mul_one, Nat.ofNat_pos, dite_true, Tree.shadow, fixed]
  refine bind_zero fun _ => .inr (bind_zero fun o => ?_)
  cases h : outcome (Y := Bool) o with
  | none => exact .inr (by simp [Tree.shadow, fixed])
  | some y => exact .inl (born_none _ _ (fun e => by rw [e, outcome, finSuccEquiv_zero] at h; cases h)
      (twice_zero _ _))) (by
    rw [div_lt_one (by positivity), Nat.cast_one]; linarith [Real.sqrt_two_lt_three_halves, show (2 : ℝ) ≤ m by exact_mod_cast hm])⟩
theorem pins : Pins := by
  refine ⟨fun h X Y _ _ B q d n m r u l ν b => ?_, fun p h0 h1 => ⟨coin_true h0 h1, coin_false h0 h1⟩⟩
  have := h _ _ _ _ _ _ B _ _ _ _ _ _ _ u.1 u.2 ν m r b () Env.closed (Prod.fst ⁻¹' {true}) l fun x => x.elim
  have e (p : PMF (Bool × Env.closed.σ)) : Core.mass p (Prod.fst ⁻¹' {true}) = Core.mass (p.map Prod.fst) {true} := by
    rw [Core.mass, Core.mass, PMF.toOuterMeasure_map_apply]
  simp only [e, PMF.map_bind] at this
  exact this
theorem notExact : NotExact := ⟨fits_grover (by norm_num) 1, le_rfl, fun _ => oneQuery.2 _⟩
theorem claim : Claim := ⟨⟨together, around, pooled, inhabited⟩, ⟨pins, needsReads, needsSamples, notExact⟩, ⟨rare, oneQuery, square⟩,
  overlap, faint, decides, four_holds, shallow⟩
end Vrf.Qrom.Samples.Witness
