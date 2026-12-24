import Quantum.Statement.Model
import Sylvanite.Spec.Quantum
import Games.N000001.Prog
import Games.Layer.Monad
/-! Each quantum program of note 000005 is a quantum adversary of note 000001 with the same law. A query of note 000005 may permute the register
by any function of the answer; it becomes two additive queries, which compute and uncompute that permutation. -/
open Sylvanite Sylvanite.Quantum Matrix Classical
namespace Games.N000001
variable {Q Y α σ : Type} {R : Q → Type} {RY : Y → Type} {M : Reg Q}

/-- One slot: its input is the register of note 000005, and its answer names a permutation of the basis. -/
noncomputable abbrev regs (M : Reg Q) : _root_.Quantum.Regs :=
  haveI : NeZero (Fintype.card (Equiv.Perm M.W)) := ⟨Fintype.card_ne_zero⟩
  { X := M.W, V := ZMod (Fintype.card (Equiv.Perm M.W)), W := Unit, K := 1 }

noncomputable def code : Equiv.Perm M.W ≃ (regs M).V :=
  haveI : NeZero (Fintype.card (Equiv.Perm M.W)) := ⟨Fintype.card_ne_zero⟩
  Fintype.equivOfCardEq (ZMod.card _).symm

/-- A vector on the register, with the answer `v w` beside the basis state `w`. -/
noncomputable def beside (v : M.W → (regs M).V) (ψ : M.W → ℂ) : (regs M).Basis → ℂ := fun z => if z.2.1 0 = v (z.1 0) then ψ (z.1 0) else 0

/-- An operator on the register alone. -/
noncomputable def wide (K : Matrix M.W M.W ℂ) : Matrix (regs M).Basis (regs M).Basis ℂ :=
  .of fun z z' => if z.2 = z'.2 then K (z.1 0) (z'.1 0) else 0

/-- Applies the permutation that the answer names. -/
noncomputable def turn : Equiv.Perm (regs M).Basis where
  toFun z := (fun _ => (code.symm (z.2.1 0)).symm (z.1 0), z.2)
  invFun z := (fun _ => code.symm (z.2.1 0) (z.1 0), z.2)
  left_inv z := Prod.ext (funext fun i => by simp [Subsingleton.elim i 0]) rfl
  right_inv z := Prod.ext (funext fun i => by simp [Subsingleton.elim i 0]) rfl

theorem Instr.pos (I : Instr M.W) : I.n - 1 + 1 = I.n := by
  have := (I.sum_sq M.init.1).trans M.init.2
  rcases I with ⟨_ | n, K, _⟩
  · simp at this
  · rfl

/-! ### Vectors -/
theorem sum_basis {β} [AddCommMonoid β] (f : (regs M).Basis → β) : ∑ z, f z = ∑ w, ∑ v, f (fun _ => w, fun _ => v, ()) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun z => (z.1 0, z.2.1 0), fun x => (fun _ => x.1, fun _ => x.2, ()),
    fun z => by ext i <;> simp [Subsingleton.elim i 0], fun _ => rfl⟩ _ _ fun z =>
      congrArg f (Prod.ext (funext fun _ => congrArg z.1 (Subsingleton.elim ..)) (Prod.ext (funext fun _ => congrArg z.2.1 (Subsingleton.elim ..)) rfl))

theorem mass_beside (v) (ψ : M.W → ℂ) : _root_.Quantum.mass (beside v ψ) = ∑ w, ‖ψ w‖ ^ 2 := by
  simp [_root_.Quantum.mass, sum_basis, beside, apply_ite]

theorem wide_beside (K) (ψ : M.W → ℂ) : wide K *ᵥ beside 0 ψ = beside 0 (K *ᵥ ψ) := by
  ext ⟨w, v, ⟨⟩⟩
  have e (u) : (v = fun _ => u) ↔ v 0 = u := ⟨fun h => h ▸ rfl, fun h => funext fun i => Subsingleton.elim i 0 ▸ h⟩
  simp [mulVec, dotProduct, sum_basis, wide, beside, e]

theorem wide_sum [DecidableEq (regs M).Basis] (I : Instr M.W) : ∑ i, (wide (I.K i))ᴴ * wide (I.K i) = 1 := by
  ext ⟨w, v, ⟨⟩⟩ ⟨w', v', ⟨⟩⟩
  have e (v : Fin 1 → (regs M).V) (u) : ((fun _ => u) = v) ↔ u = v 0 := ⟨fun h => h ▸ rfl, fun h => funext fun i => Subsingleton.elim i 0 ▸ h⟩
  have := congrFun₂ I.sum (w 0) (w' 0)
  simp only [Matrix.sum_apply, mul_apply, conjTranspose_apply, one_apply] at this
  have f {β} (a b : Fin 1 → β) : a = b ↔ a 0 = b 0 := ⟨fun h => h ▸ rfl, fun h => funext fun i => Subsingleton.elim i 0 ▸ h⟩
  have g : ((w, v, ()) : (regs M).Basis) = (w', v', ()) ↔ w 0 = w' 0 ∧ v 0 = v' 0 := by rw [Prod.mk.injEq, Prod.mk.injEq, f, f v]; simp
  simp only [Matrix.sum_apply, mul_apply, sum_basis, wide, one_apply, g, conjTranspose_apply, of_apply, Prod.mk.injEq, and_true, e]
  by_cases h : v 0 = v' 0
  · simp only [h, and_true, ← this]; simp [apply_ite]
  · simp [apply_ite, h, Ne.symm h]

/-! ### Programs -/
variable [DecidableEq Q] [∀ q, Nonempty (R q)] (hash : ∀ q, Common.Prog Y RY (R q))

/-- The permutation of a query in the basis state `w`, from the answers `H`. -/
noncomputable def numbered (q : Query R M) (H : ∀ x, R x) (w : M.W) : (regs M).V :=
  code (q.σ ((q.at' w).elim (fun _ => Classical.arbitrary _) fun x => Function.update (fun _ => Classical.arbitrary _) x (H x)))

/-- The routine that finds it with one call. -/
noncomputable def reads (q : Query R M) (sign : (regs M).V → (regs M).V) (w : M.W) : Common.Prog Y RY (regs M).V :=
  (q.at' w).elim (.ret (sign (code (q.σ fun _ => Classical.arbitrary _)))) fun x =>
    (fun r => sign (code (q.σ (Function.update (fun _ => Classical.arbitrary _) x r)))) <$> hash x

noncomputable def tree : Quantum.Prog R M Y RY α → _root_.Quantum.Tree (regs M) Y RY α
  | .pure a => .ret a
  | .sample p k => .draw p fun b => tree (k b)
  | .query (.inr y) k => .ask y fun r => tree (k r)
  | .query (.inl (.act I)) k => .act _ (fun o => wide (I.K (o.cast (Instr.pos I)))) fun o => tree (k (o.cast (Instr.pos I)))
  | .query (.inl (.query q)) k => .layer {0} (reads hash q id) <| .act 0 (fun _ => turn.permMatrix ℂ) fun _ =>
      .layer {0} (reads hash q Neg.neg) (tree (k ()))

theorem queried (q : Query R M) (H) (ψ : M.W → ℂ) : _root_.Quantum.shift {0} (fun w => -numbered q H w)
    (turn.permMatrix ℂ *ᵥ _root_.Quantum.shift {0} (numbered q H) (beside 0 ψ)) = beside 0 fun w => ψ ((q.σ H).symm w) := by
  have same (w w') (h : q.at' w = q.at' w') : numbered q H w = numbered q H w' := by simp only [numbered, h]
  have acts (w) : code.symm (numbered q H w) w = q.σ H w := by
    rw [numbered, Equiv.symm_apply_apply]
    exact q.reads _ _ _ fun x h => by simp [h]
  ext ⟨w, v, ⟨⟩⟩
  simp only [_root_.Quantum.shift, permMatrix_mulVec, Function.comp, turn, Equiv.coe_fn_mk, beside, Finset.mem_singleton, if_true, Pi.zero_apply,
    sub_neg_eq_add]
  by_cases h : v 0 = 0
  · have k : q.at' ((q.σ H).symm (w 0)) = q.at' (w 0) := by rw [← q.keeps H, Equiv.apply_symm_apply]
    have : (code.symm (numbered q H (w 0))).symm (w 0) = (q.σ H).symm (w 0) := by
      rw [Equiv.symm_apply_eq, ← same _ _ k, acts, Equiv.apply_symm_apply]
    simp [h, this, same _ _ k]
  · rw [if_neg h, if_neg]
    intro e
    set u := (code.symm (v 0 + numbered q H (w 0))).symm (w 0)
    have e' := sub_eq_zero.1 e
    have : q.σ H u = w 0 := by rw [← acts, ← e']; exact Equiv.apply_symm_apply ..
    rw [← same u (w 0) (by rw [← this, q.keeps])] at e'
    exact h (by simpa using e')

omit [DecidableEq Q] [∀ q, Nonempty (R q)] in
theorem run_each {β} {h : ∀ y, σ → PMF (RY y × σ)} {s} (n) (f : Fin n → Common.Prog Y RY β) (v : Fin n → β)
    (e : ∀ i, (up (f i)).run h s = PMF.pure (v i, s)) : (up (Common.each n f)).run h s = PMF.pure (v, s) := by
  induction n with
  | zero => exact congrArg (fun v => PMF.pure (v, s)) (Subsingleton.elim ..)
  | succ n ih => simp [Common.each, up_bind, up_map, run_bind, e, ih _ (fun i => v i.succ) fun i => e i.succ, Comp.run, Fin.cons_self_tail,
      show (fun i : Fin n => v i.succ) = Fin.tail v from rfl]

section
variable {hash} {h : ∀ y, σ → PMF (RY y × σ)} {H : σ → ∀ q, R q} (still : ∀ s, ∀ q ∈ M.D, (up (hash q)).run h s = PMF.pure (H s q, s))
include still

theorem run_every (q : Query R M) (sign) (s) :
    (up (_root_.Quantum.every (S := regs M) (reads hash q sign))).run h s = PMF.pure (fun w => sign (numbered q (H s) w), s) := by
  rw [_root_.Quantum.every, up_map, run_bind, run_each _ _ (fun n => sign (numbered q (H s) ((Fintype.equivFin _).symm n))) fun n => ?_]
  · simp [Comp.run]
  · rw [reads, numbered]
    cases e : q.at' _ with
    | none => rfl
    | some x => simp [up_map, run_bind, still s x (q.dom _ _ e), Comp.run]

theorem run_readAll (l : List Q) (hl : ∀ q ∈ l, q ∈ M.D) (s) :
    ∃ G, (readAll (fun q => up (hash q)) l).run h s = PMF.pure (G, s) ∧ ∀ q ∈ l, G q = H s q := by
  induction l with
  | nil => exact ⟨_, rfl, nofun⟩
  | cons x l ih =>
    obtain ⟨G, e, hG⟩ := ih fun q m => hl q (List.mem_cons_of_mem _ m)
    refine ⟨Function.update G x (H s x), ?_, fun q m => ?_⟩
    · simp [readAll, bind, pure, run_bind, still s x (hl x (List.mem_cons_self ..)), e, Comp.run]
    · by_cases c : q = x
      · subst c; simp
      · rw [Function.update_of_ne c, hG q ((List.mem_cons.1 m).resolve_left c)]

theorem shadow_eq (c : Quantum.Prog R M Y RY α) (ψ : Ket M.W) (a : ℂ) (ha : a ≠ 0) (s) :
    (up ((tree hash c).shadow (beside 0 (a • ψ.1)))).run h s = ((c.sim (step fun q => up (hash q)) ψ).run h s).map fun o => (o.1.1, o.2) := by
  induction c generalizing ψ a s with
  | pure x => simp [tree, _root_.Quantum.Tree.shadow, up, Comp.sim, Comp.run, PMF.pure_map]
  | sample p k ih => simp [tree, _root_.Quantum.Tree.shadow, up, Comp.sim, Comp.run, PMF.map_bind, ih _ ψ a ha]
  | query x k ih =>
    rcases x with (I | q) | y
    · have scaled (φ : M.W → ℂ) : ∑ w, ‖(a • φ) w‖ ^ 2 = ‖a‖ ^ 2 * ∑ w, ‖φ w‖ ^ 2 := by simp [mul_pow, Finset.mul_sum]
      have w (i) : _root_.Quantum.mass (wide (I.K i) *ᵥ beside 0 (a • ψ.1)) / _root_.Quantum.mass (beside 0 (a • ψ.1)) = ∑ w, ‖(I.K i *ᵥ ψ.1) w‖ ^ 2 := by
        rw [wide_beside, mass_beside, mass_beside, mulVec_smul, scaled, scaled, ψ.2, mul_one, mul_div_cancel_left₀ _ (by simpa)]
      have one : ∑ o : Fin (I.n - 1 + 1), ENNReal.ofReal (∑ w, ‖(I.K (o.cast (Instr.pos I)) *ᵥ ψ.1) w‖ ^ 2) = 1 := by
        refine ((finCongr (Instr.pos I)).sum_comp fun i => ENNReal.ofReal (∑ w, ‖(I.K i *ᵥ ψ.1) w‖ ^ 2)).trans ?_
        rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity, I.sum_sq, ψ.2, ENNReal.ofReal_one]
      simp only [tree, _root_.Quantum.Tree.shadow, up, Comp.sim, step, Comp.coin, Comp.bind, Comp.run, PMF.map_bind, _root_.Quantum.born, w, dif_pos one,
        Instr.born, PMF.bind_map]
      ext z
      simp only [PMF.bind_apply, tsum_fintype, PMF.ofFintype_apply, Function.comp]
      refine Fintype.sum_equiv (finCongr (Instr.pos I)) _ _ fun o => ?_
      by_cases e : ∑ w, ‖(I.K (o.cast (Instr.pos I)) *ᵥ ψ.1) w‖ ^ 2 = 0
      · simp [e]
      · have pos : (√(∑ w, ‖(I.K (o.cast (Instr.pos I)) *ᵥ ψ.1) w‖ ^ 2) : ℝ) ≠ 0 := by rwa [Ne, Real.sqrt_eq_zero (by positivity)]
        rw [finCongr_apply, ← ih _ _ (a * (√(∑ w, ‖(I.K (o.cast (Instr.pos I)) *ᵥ ψ.1) w‖ ^ 2) : ℝ)) (mul_ne_zero ha (by exact_mod_cast pos)),
          wide_beside, mulVec_smul, Quantum.normalize]
        erw [dif_neg e]
        congr 6; funext w
        have : ((√(∑ w, ‖(I.K (o.cast (Instr.pos I)) *ᵥ ψ.1) w‖ ^ 2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast pos
        simp only [Pi.smul_apply, smul_eq_mul]; field_simp
    · obtain ⟨G, e, hG⟩ := run_readAll still M.D.toList (fun _ => Finset.mem_toList.1) s
      have σG : q.σ G = q.σ (H s) := Equiv.ext fun w => q.reads _ _ _ fun x hx => hG x (Finset.mem_toList.2 (q.dom _ _ hx))
      have keep (φ : (regs M).Basis → ℂ) : _root_.Quantum.born (m := 0) (fun _ : Fin 1 => turn.permMatrix ℂ) φ = PMF.pure 0 := by
        ext o; rw [Fin.fin_one_eq_zero o, PMF.pure_apply_self]
        simpa using (_root_.Quantum.born (m := 0) (fun _ : Fin 1 => turn.permMatrix ℂ) φ).tsum_coe
      simp only [tree, _root_.Quantum.Tree.shadow, up_bind, up, run_bind, run_every still, PMF.pure_bind, Comp.run, keep, id, Comp.sim, step,
        Functor.map, e, Function.comp, σG]
      erw [queried]
      exact ih () (ψ.perm _) a ha s
    · simp [tree, _root_.Quantum.Tree.shadow, up, Comp.sim, step, Comp.ask, Functor.map, Comp.bind, Comp.run, PMF.map_bind, ih _ ψ a ha]
end

/-- The adversary of note 000001 that plays the programs `c i`. -/
noncomputable def attacker {I : Type} (c : I → Quantum.Prog R M Y RY α) : _root_.Quantum.Attacker I Y RY α :=
  ⟨regs M, beside 0 M.init.1, fun i => tree hash (c i)⟩

/-- It has the same law under each host that answers the hash from its state, with no draw and no change of state. -/
theorem attacker_law {I : Type} (c : I → Quantum.Prog R M Y RY α) (i) (h : ∀ y, σ → PMF (RY y × σ)) (H : σ → ∀ q, R q)
    (still : ∀ s, ∀ q ∈ M.D, (up (hash q)).run h s = PMF.pure (H s q, s)) (s) :
    Common.lawWith h ((attacker hash c).shadow i) s = (den (fun q => up (hash q)) (c i)).run h s := by
  have := shadow_eq still (c i) M.init 1 one_ne_zero s
  rw [one_smul] at this
  rw [lawWith_eq]; refine this.trans ?_
  simp [den, Functor.map, run_bind, Comp.run, ← PMF.bind_pure_comp, Function.comp_def]

/-- With `n` queries in superposition and `m` classical calls of oracles, it makes `2 n` and `m`. -/
theorem attacker_caps {I : Type} (c : I → Quantum.Prog R M Y RY α) (o : Y → Bool) (one : ∀ q, Common.Law.Plain o (hash q) 1) (n m)
    (hn : ∀ i, (c i).Cost (weight 1 fun _ => 0) n) (hm : ∀ i, (c i).Cost (weight 0 fun y => (o y).toNat) m) :
    (attacker hash c).Caps o 1 (2 * n) (2 * n) m := by
  refine ⟨(mass_beside ..).trans M.init.2, fun i => ?_⟩
  have plain {β γ} (f : β → γ) (p : Common.Prog Y RY β) (j) (h : Common.Law.Plain o p j) : Common.Law.Plain o (f <$> p) j := by
    induction p generalizing j with
    | ret => trivial
    | draw => exact h
    | ask x k ih => exact ⟨h.1, h.2.1, fun r => ih r _ (h.2.2 r)⟩
  have ok (q : Query R M) (sign w) : Common.Law.Plain o (reads hash q sign w) 1 := by
    rw [reads]; cases q.at' w
    exacts [trivial, plain _ _ _ (one _)]
  specialize hn i; specialize hm i
  change (tree hash (c i)).Caps ..
  generalize c i = c at *
  induction c generalizing n m with
  | pure => trivial
  | sample p k ih => exact fun b _ => ih b _ _ (cost_sample.1 hm b) (cost_sample.1 hn b)
  | query x k ih =>
    obtain ⟨a, hn⟩ := cost_query.1 hn; obtain ⟨b, hm⟩ := cost_query.1 hm
    rcases x with (I | q) | y
    · exact ⟨((finCongr (Instr.pos I)).sum_comp fun i => (wide (I.K i))ᴴ * wide (I.K i)).trans (@wide_sum _ _ (_) I), fun _ => ih _ _ _ (hm _) (hn _)⟩
    · simp only [weight] at a hn hm
      refine ⟨ok q _, by simp; omega, by omega, ?_, fun _ => ⟨ok q _, by simp; omega, by omega, ?_⟩⟩
      · convert (show ((turn (M := M)).permMatrix ℂ)ᴴ * turn.permMatrix ℂ = 1 by simp [← permMatrix_mul]) using 1
        exacts [Fin.sum_univ_one _, by congr!]
      · convert ih () _ _ (hm ()) (hn ()) using 1 <;> (try rw [Finset.card_singleton]) <;> omega
    · exact ⟨b, fun r => ih r _ _ (hm r) (hn r)⟩

end Games.N000001
