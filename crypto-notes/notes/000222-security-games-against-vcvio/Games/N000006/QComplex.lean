import Games.N000006.Quantum
/-! Every quantum program of note 000006 is a quantum program of note 000005. A gate that shrinks the state is an instrument whose second
outcome is the abort. -/
open Sylvanite Sylvanite.Quantum Faest Finset Matrix
open scoped MatrixOrder ComplexOrder
namespace Games.N000006
variable {m d : ℕ} {α σ κ Y : Type} {RY : Y → Type}

def re (φ : Fin d → ℂ) : Vec d := fun w => (φ w).re
def im (φ : Fin d → ℂ) : Vec d := fun w => (φ w).im
def cx (U : Fin d → Fin d → ℚ) : Matrix (Fin d) (Fin d) ℂ := fun i j => U i j

theorem nrm_parts (φ : Fin d → ℂ) : nrm (re φ) + nrm (im φ) = ∑ w, ‖φ w‖ ^ 2 := by
  simp [nrm, re, im, ← sum_add_distrib, Complex.sq_norm, Complex.normSq_apply]
theorem re_cx (U) (φ : Fin d → ℂ) : re (cx U *ᵥ φ) = app (fun i w => U i w) (re φ) := by
  funext i; simp [re, cx, app, mulVec, dotProduct, Complex.re_sum]
theorem im_cx (U) (φ : Fin d → ℂ) : im (cx U *ᵥ φ) = app (fun i w => U i w) (im φ) := by
  funext i; simp [im, cx, app, mulVec, dotProduct, Complex.im_sum]

theorem exists_rest {U : Fin d → Fin d → ℚ} (h : ∀ ψ, qnorm (applyGate U ψ) ≤ qnorm ψ) :
    ∃ B : Matrix (Fin d) (Fin d) ℂ, (cx U)ᴴ * cx U + Bᴴ * B = 1 := by
  have sq (φ : Fin d → ℂ) : star φ ⬝ᵥ φ = ((∑ w, ‖φ w‖ ^ 2 : ℝ) : ℂ) := by simp [dotProduct, Complex.conj_mul']
  have : (1 - (cx U)ᴴ * cx U).PosSemidef := .of_dotProduct_mulVec_nonneg (isHermitian_one.sub (isHermitian_conjTranspose_mul_self _)) fun φ => by
    rw [sub_mulVec, one_mulVec, dotProduct_sub, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec, sq, sq, ← Complex.ofReal_sub,
      Complex.zero_le_real, ← nrm_parts, ← nrm_parts, re_cx, im_cx]
    linarith [short_real h (re φ), short_real h (im φ)]
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 this.nonneg
  exact ⟨B, by rw [← star_eq_conjTranspose B, ← hB, add_sub_cancel]⟩

/-- The register with `d + 1` basis states, the first state 0, and superposition queries in `D`. -/
noncomputable abbrev reg (d : ℕ) (D : Finset Query) : Reg Query where
  W := Fin (d + 1)
  D := D
  init := ⟨Pi.single 0 1, by rw [sum_eq_single 0] <;> simp +contextual⟩

/-- All superposition queries lie in `D`. -/
def Addresses {S : Faest.Sig} (D : Finset Query) : QProg S m d α → Prop
  | .pure _ => True
  | .unif _ k | .query _ k | .measure _ k => ∀ i, Addresses D (k i)
  | .gate _ _ k => Addresses D k
  | .qquery x _ _ k => (∀ w, x w ∈ D) ∧ Addresses D k

def proj (b : Fin d → Bool) : Matrix (Fin d) (Fin d) ℂ := diagonal fun w => if b w then 1 else 0

theorem re_proj (b) (φ : Fin d → ℂ) : re (proj b *ᵥ φ) = fun w => if b w then re φ w else 0 := by
  funext w; simp only [re, proj, mulVec_diagonal]; split <;> simp
theorem im_proj (b) (φ : Fin d → ℂ) : im (proj b *ᵥ φ) = fun w => if b w then im φ w else 0 := by
  funext w; simp only [im, proj, mulVec_diagonal]; split <;> simp

/-- A gate with the abort as second outcome. -/
noncomputable def gate (U : Fin d → Fin d → ℚ) (h : ∀ ψ, qnorm (applyGate U ψ) ≤ qnorm ψ) : Instr (Fin d) :=
  ⟨2, ![cx U, (exists_rest h).choose], (Fin.sum_univ_two _).trans (exists_rest h).choose_spec⟩

/-- The measurement of a bit of the basis state. -/
def test (b : Fin d → Bool) : Instr (Fin d) := ⟨2, ![proj b, proj fun w => !b w], (Fin.sum_univ_two _).trans (by
  simp only [proj, cons_val_zero, cons_val_one, diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_add, ← diagonal_one]
  congr; funext w; by_cases h : b w <;> simp [h])⟩

/-- A superposition query. -/
def ask (D : Finset Query) (x : Fin (d + 1) → Query) (put : BitVec m → Fin (d + 1) → Fin (d + 1))
    (h : ∀ y w, x (put y w) = x w ∧ put y (put y w) = w) : Quantum.Query (fun _ => BitVec m) (reg d D) where
  at' w := if x w ∈ D then some (x w) else none
  σ H := Function.Involutive.toPerm (fun w => if x w ∈ D then put (H (x w)) w else w) fun w => by
    by_cases e : x w ∈ D <;> simp [e, (h _ w).1, (h _ w).2]
  dom w q e := by split at e <;> cases e; assumption
  reads H H' w e := by by_cases c : x w ∈ D <;> simp_all [Function.Involutive.toPerm]
  keeps H w := by by_cases e : x w ∈ D <;> simp [e, (h _ w).1, Function.Involutive.toPerm]

/-- The program with complex amplitudes. The output `none` is the abort. -/
noncomputable def complex (D : Finset Query) : QProg ⟨Y, RY⟩ m (d + 1) α → QDice m (reg d D) Y RY (Option α)
  | .pure a => .pure (some a)
  | .unif n k => .unif n fun i => complex D (k i)
  | .query y k => .query (.inr y) fun r => complex D (k r)
  | .gate U h k => .query (.inl (.act (gate U h))) fun i : Fin 2 => if i = 0 then complex D k else .pure none
  | .measure b k => .query (.inl (.act (test b))) fun i : Fin 2 => if i = 0 then complex D (k true) else complex D (k false)
  | .qquery x put h k => .query (.inl (.query (ask D x put h))) fun _ => complex D k

theorem born_toReal {W} [Fintype W] [DecidableEq W] (I : Instr W) (ψ : Ket W) (g : Fin I.n × Ket W → PMF Bool) :
    (((I.born ψ).bind g) true).toReal = ∑ i, (∑ w, ‖(I.K i *ᵥ ψ.1) w‖ ^ 2) * (g (i, Quantum.normalize (I.K i *ᵥ ψ.1) ψ) true).toReal := by
  rw [Instr.born, PMF.bind_map, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun i _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  exact sum_congr rfl fun i _ => by rw [ENNReal.toReal_mul, PMF.ofFintype_apply, ENNReal.toReal_ofReal (by positivity)]; rfl

/-- The weight from a complex state. -/
noncomputable def both (H : Query → BitVec m) (p : QProg (RO m) m d Bool) (φ : Fin d → ℂ) : ℝ := form H p (re φ) (re φ) + form H p (im φ) (im φ)

theorem both_normalize (H) (p : QProg (RO m) m d Bool) (φ : Fin d → ℂ) (ψ : Ket (Fin d)) :
    both H p φ = (∑ w, ‖φ w‖ ^ 2) * both H p (Quantum.normalize φ ψ).1 := by
  have : φ = fun w => (√(∑ w, ‖φ w‖ ^ 2) : ℝ) * (Quantum.normalize φ ψ).1 w := by
    funext j
    unfold Quantum.normalize
    by_cases h : ∑ w, ‖φ w‖ ^ 2 = 0
    · have : φ j = 0 := by simpa using (sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).1 h j (mem_univ j)
      simp [h, this]
    · erw [dif_neg h]
      exact (mul_div_cancel₀ _ (by rwa [Complex.ofReal_ne_zero, Real.sqrt_ne_zero (by positivity)])).symm
  conv_lhs => rw [this]
  unfold both re im
  simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul, form_smul]
  rw [Real.sq_sqrt (by positivity), mul_add]

theorem mean_add' (H) (p : Prog (RO m) κ) (f g : κ → ℝ) : mean H p (fun b => f b + g b) = mean H p f + mean H p g := by
  induction p <;> simp_all [mean, sum_add_distrib, add_div]

theorem mean_addresses (H) {D} (p : Prog (RO m) κ) (f : κ → QProg (RO m) m d α) (hp : Addresses D ((QProg.ofProg p).bind f)) {F G : κ → ℝ}
    (h : ∀ b, Addresses D (f b) → F b = G b) : mean H p F = mean H p G := by
  induction p with
  | pure a => exact h a hp
  | unif n k ih => exact congrArg (· / (n + 1 : ℝ)) (sum_congr rfl fun i _ => ih i (hp i))
  | query q k ih => exact ih _ (hp _)

theorem Addresses.mono {S : Faest.Sig} {D D'} (h : D ⊆ D') {p : QProg S m d α} (hp : Addresses D p) : Addresses D' p := by
  induction p with
  | pure a => trivial
  | unif _ k ih | query _ k ih | measure _ k ih => exact fun i => ih i (hp i)
  | gate _ _ k ih => exact ih hp
  | qquery x _ _ k ih => exact ⟨fun w => h (hp.1 w), ih hp.2⟩

/-- A game addresses finitely many inputs. -/
theorem exists_addresses (p : QProg (RO m) m d α) : ∃ D, Addresses D p := by
  induction p with
  | pure a => exact ⟨∅, trivial⟩
  | unif _ k ih | query _ k ih | measure _ k ih =>
    choose D hD using ih
    exact ⟨univ.biUnion D, fun i => (hD i).mono (subset_biUnion_of_mem D (mem_univ i))⟩
  | gate _ _ k ih => exact ih
  | qquery x _ _ k ih =>
    obtain ⟨D, hD⟩ := ih
    exact ⟨univ.image x ∪ D, fun w => mem_union_left _ (mem_image_of_mem x (mem_univ w)), hD.mono subset_union_right⟩

variable (hash : Query → Comp Y RY (BitVec m))

theorem both_play (h : ∀ y : Y, σ → Prog (RO m) (RY y × σ)) (J : α × σ → Prog (RO m) Bool)
    (hro : ∀ q s, (hash q).sim (fun y s => dice (h y s)) s = .query q fun r => .pure (r, s)) (H) {D} (p : QProg ⟨Y, RY⟩ m (d + 1) α)
    (ψ : Ket (Fin (d + 1))) (s) (hp : Addresses D (close h J p s)) : both H (close h J p s) ψ.1 =
      ((play hash h (fun r => r.1.elim (.pure false) fun a => J (a, r.2)) (complex D p) ψ s).eval H true).toReal := by
  induction p generalizing ψ s with
  | pure a =>
    rw [both, show close h J (.pure a) s = .ofProg (J (a, s)) from rfl, form_classical, form_classical, ← add_mul, nrm_parts, ψ.2, one_mul]; rfl
  | unif n k ih =>
    refine .trans ?_ (unif_toReal n _).symm
    refine .trans ?_ (congrArg (· / (n + 1 : ℝ)) (sum_congr rfl fun i _ => ih i ψ s (hp i)))
    simp only [both, sum_add_distrib, add_div]; rfl
  | query y k ih =>
    have := mean_addresses H (h y s) (fun o => close h J (k o.1) o.2) (qbind_assoc .. ▸ hp) fun o => ih o.1 ψ o.2
    rw [← mean_eval, ← eval_bind] at this
    simp only [both, mean_add', ← form_ofProg] at this
    simpa only [both, close, complex, QProg.simulate, qbind_assoc, play, dice, Comp.sim, step, Functor.map, Comp.ask, Comp.bind, Function.comp,
      bind_assoc] using this
  | gate U hU k ih =>
    refine .trans ?_ (born_toReal _ ψ _).symm
    erw [Fin.sum_univ_two, ← ih _ s hp, ← both_normalize]
    rw [show ((gate U hU).K (0 : Fin 2)) = cx U from rfl, both, both, re_cx, im_cx]
    exact (add_zero _).symm.trans (congrArg _ (mul_eq_zero_of_right _ (show (PMF.pure false true).toReal = 0 by simp)).symm)
  | measure b k ih =>
    refine .trans ?_ (born_toReal _ ψ _).symm
    erw [Fin.sum_univ_two, ← ih true _ s (hp true), ← ih false _ s (hp false), ← both_normalize, ← both_normalize]
    rw [show ((test b).K (0 : Fin 2)) = proj b from rfl, show ((test b).K (1 : Fin 2)) = proj fun w => !b w from rfl]
    simp only [both, re_proj, im_proj, Bool.not_eq_true', ← Bool.not_eq_true, ite_not]
    exact add_add_add_comm ..
  | qquery x put hk k ih =>
    rw [complex, play_query]
    obtain ⟨H', e, e'⟩ := ((sim_readAll hash h hro (reg d D).D.toList s).choose_spec _).2 H
    rw [e', ← ih _ s hp.2]
    unfold both
    congr 1 <;> refine congrArg₂ (form H (close h J k s)) ?_ ?_ <;> funext w <;>
      simp [re, im, ask, Ket.perm, hp.1 w, e _ (mem_toList.2 (hp.1 w)), Function.Involutive.toPerm]

/-- In every game of the note's form, the program of note 000005 wins exactly as often. An abort loses. -/
theorem complex_eq (gen : Prog (RO m) κ) (h : κ → ∀ y : Y, σ → Prog (RO m) (RY y × σ)) (J : κ → α × σ → Prog (RO m) Bool)
    (hro : ∀ k q s, (hash q).sim (fun y s => dice (h k y s)) s = .query q fun r => .pure (r, s))
    (D) (p : κ → QProg ⟨Y, RY⟩ m (d + 1) α) (s : σ)
    (hp : Addresses D ((QProg.ofProg gen).bind fun k => close (h k) (J k) (p k) s)) :
    probQROM ((QProg.ofProg gen).bind fun k => close (h k) (J k) (p k) s) =
      (rom (unif _) ((dice gen).bind fun k => ((den hash (dice (complex D (p k)))).sim (fun y s => dice (h k y s)) s).bind
        fun r => dice (r.1.elim (.pure false) fun a => J k (a, r.2))) true).toReal := by
  classical
  have e (k) : (((den hash (dice (complex D (p k)))).sim (fun y s => dice (h k y s)) s).bind
      fun r => dice (r.1.elim (.pure false) fun a => J k (a, r.2))) =
      play hash (h k) (fun r => r.1.elim (.pure false) fun a => J k (a, r.2)) (complex D (p k)) (reg d D).init s := by
    simp only [den, play, Functor.map, sim_bind, bind_assoc, Function.comp, Comp.bind, Comp.sim]
  obtain ⟨S, hS⟩ := within_dice (I := Unit) gen fun k =>
    (within_play hash (h k) (fun r => r.1.elim (.pure false) fun a => J k (a, r.2)) (hro k) (complex D (p k)) s).imp fun _ h _ => h (reg d D).init
  obtain ⟨T, hT⟩ := within_dice (I := Unit) (((QProg.ofProg gen).bind fun k => close (h k) (J k) (p k) s).weight (qinit _))
    (f := fun b _ => .pure b) fun _ => ⟨∅, fun _ => trivial⟩
  simp only [bind_pure, e] at hT ⊢
  rw [probQROM_eq _ ((hT ()).mono (subset_union_right (s₁ := S))), rom_within ((hS ()).mono subset_union_left), PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun i _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), sum_div]
  refine sum_congr rfl fun g _ => ?_
  rw [ENNReal.toReal_mul, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, inv_mul_eq_div, form_ofProg, eval_bind, mean_eval]
  refine congrArg (· / _) (mean_addresses _ gen _ hp fun k hk => ?_)
  have zero : im (reg d D).init.1 = fun w => 0 * (0 : Vec (d + 1)) w := by funext w; simp [im, reg, Pi.single_apply, apply_ite]
  rw [← both_play hash _ _ (hro k) _ _ _ _ hk, both, zero, form_smul]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, add_zero]
  congr <;> funext w <;> simp [re, reg, cast, qinit, Pi.single_apply, apply_ite]

/-- It keeps a budget that counts all superposition queries or none. -/
theorem complex_cost (D) (w : Y → Bool) (a : Bool) (p : QProg ⟨Y, RY⟩ m (d + 1) α) (n) (h : p.AtMost w (fun _ => a) n) :
    (dice (complex D p)).Cost (weight a.toNat fun y => (w y).toNat) n := by
  induction p generalizing n with
  | pure a => exact .pure _ _
  | unif _ k ih => exact .sample _ _ _ fun i => ih i n (h i)
  | gate U _ k ih => exact cost_query.2 ⟨zero_le, fun i => by beta_reduce; split; exacts [ih n h, .pure _ _]⟩
  | measure b k ih => exact cost_query.2 ⟨zero_le, fun i => by beta_reduce; split; exacts [ih _ n (h _), ih _ n (h _)]⟩
  | query y k ih =>
    refine cost_query.2 ?_
    cases e : w y <;> simp only [QProg.AtMost, e, weight, if_true, Bool.false_eq_true, if_false] at h ⊢
    exacts [⟨zero_le, fun r => ih r _ (h r)⟩, ⟨h.1, fun r => ih r _ (h.2 r)⟩]
  | qquery x put _ k ih =>
    refine cost_query.2 ?_
    cases a <;> simp [QProg.AtMost, weight, List.finRange_succ] at h ⊢
    exacts [ih _ h, ⟨h.1, ih _ h.2⟩]

end Games.N000006
