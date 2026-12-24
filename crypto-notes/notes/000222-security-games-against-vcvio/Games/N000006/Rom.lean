import Games.Layer.Cost
import Games.Dice
import Games.Layer.Subst
/-! Note 000006: probabilities and the lazy random oracle. -/
open Sylvanite Faest ENNReal
namespace Games.N000006
variable {α β σ : Type} {S : Faest.Sig}

/-- The law of a program without oracles. -/
noncomputable def law (p : Prog Sig.empty α) : PMF α := (dice p).eval fun e => nomatch e

theorem law_pure (a : α) : law (.pure a) = PMF.pure a := rfl
theorem law_unif (n) (k : Fin (n + 1) → Prog Sig.empty α) :
    law (.unif n k) = (PMF.uniformOfFintype (Fin (n + 1))).bind fun i => law (k i) := rfl

theorem law_bind (p : Prog Sig.empty α) (f : α → Prog Sig.empty β) : law (p.bind f) = (law p).bind fun a => law (f a) := by
  induction p with
  | pure a => simp [Prog.bind, law_pure]
  | unif n k ih => simp [Prog.bind, law_unif, ih]
  | query q => exact nomatch q

/-- `prob` is the mass of `true`. -/
theorem prob_eq (p : Prog Sig.empty Bool) : (p.prob : ℝ) = (law p true).toReal := (dice_prob p).symm

/-- `simulate` with a handler without oracles is `run`. -/
theorem law_simulate (h : (q : S.Q) → σ → Prog Sig.empty (S.R q × σ)) (p : Prog S α) (s : σ) :
    law (p.simulate h s) = (dice p).run (fun q s => law (h q s)) s := by
  induction p generalizing s <;> simp_all [Prog.simulate, dice, Comp.run, law_pure, law_unif, law_bind]

theorem uniform_map {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] (f : A → B) (hf : Function.Bijective f) :
    (PMF.uniformOfFintype A).map f = PMF.uniformOfFintype B := by
  classical
  ext b
  obtain ⟨a, rfl⟩ := hf.2 b
  rw [PMF.map_apply, tsum_eq_single a fun a' h => if_neg fun e => h (hf.1 e).symm]
  simp [Fintype.card_of_bijective hf]

instance (m : ℕ) : Fintype (BitVec m) := Fintype.ofEquiv _ BitVec.equivFin.symm.toEquiv

theorem bits_uniform (m : ℕ) :
    (PMF.uniformOfFintype (Fin (2 ^ m - 1 + 1))).map (fun i => BitVec.ofNat m i.val) = PMF.uniformOfFintype (BitVec m) := by
  have h : 2 ^ m - 1 + 1 = 2 ^ m := Nat.sub_add_cancel Nat.one_le_two_pow
  refine uniform_map _ ⟨fun i j e => Fin.ext ?_, fun b => ⟨⟨b.toNat, by rw [h]; exact b.isLt⟩, by simp⟩⟩
  have := congrArg BitVec.toNat e
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (i.2.trans_eq h), Nat.mod_eq_of_lt (j.2.trans_eq h)] at this

/-- `bits m` is uniform. -/
theorem law_bits (m : ℕ) : law (Prog.bits m) = PMF.uniformOfFintype (BitVec m) := bits_uniform m

theorem same_bits (m : ℕ) : Same (dice (S := S) (Prog.bits m)) (Comp.coin (PMF.uniformOfFintype (BitVec m))) := fun _ h s => by
  simp only [Prog.bits, dice, Comp.coin, Comp.run, ← bits_uniform, PMF.bind_map]; rfl

/-- A list of pairs as a table of note 000005. -/
def table {Q A : Type} (c : List (Q × A)) : Log Q fun _ => A := c.map fun p => ⟨p.1, p.2⟩

theorem get_table {Q A : Type} [DecidableEq Q] (c : List (Q × A)) (q : Q) : (table c).get q = c.lookup q := by
  induction c with
  | nil => rfl
  | cons p c ih =>
    by_cases e : q = p.1
    · subst e; simp [table, Log.get, List.lookup]
    · rw [List.lookup, beq_eq_false_iff_ne.2 e, ← ih]; exact List.dlookup_cons_ne (table c) ⟨p.1, p.2⟩ e

theorem lazyRO_eq {m} (q : Query) (c : Cache m) :
    (law (lazyRO q c)).map (Prod.map id table) = ro (unif fun _ => BitVec m) q (table c) := by
  rw [lazyRO, ro, get_table]
  cases c.lookup q with
  | some a => simp [law_pure, PMF.pure_map]
  | none => simp only [law_bind, law_bits, law_pure, PMF.map_bind, PMF.pure_map]; rfl

/-- `lazyRO` is the random oracle of note 000005 with uniform answers. -/
theorem law_lazy {m} (p : Prog (RO m) α) :
    (law (p.simulate lazyRO [])).map Prod.fst = rom (unif fun _ => BitVec m) (dice p) := by
  rw [rom, law_simulate, ← show table ([] : Cache m) = [] from rfl, ← run_map table _ _ lazyRO_eq, PMF.map_comp]; rfl

/-- `probROM` is the mass of `true` under that oracle. -/
theorem probROM_eq {m} (p : Prog (RO m) Bool) : (probROM p : ℝ) = (rom (unif fun _ => BitVec m) (dice p) true).toReal := by
  rw [probROM, prob_eq, law_bind, ← law_lazy]; rfl

/-- `expect` is the expectation. -/
theorem expect_eq (p : Prog Sig.empty α) (f : α → ℚ) (hf : ∀ a, 0 ≤ f a) :
    ENNReal.ofReal (p.expect f) = Ex (law p) fun a => ENNReal.ofReal (f a) := by
  classical
  have nn : ∀ p : Prog Sig.empty α, 0 ≤ p.expect f := fun p => by
    induction p with
    | pure a => exact hf a
    | unif n k ih => rw [Prog.expect, sumFin_eq]; exact div_nonneg (Finset.sum_nonneg fun i _ => ih i) (by positivity)
    | query q => exact nomatch q
  induction p with
  | pure a => rw [law_pure, Ex, tsum_eq_single a] <;> simp +contextual [PMF.pure_apply, Prog.expect]
  | query q => exact nomatch q
  | unif n k ih =>
    simp only [law_unif, Ex, PMF.bind_apply, ← ENNReal.tsum_mul_right, mul_assoc] at ih ⊢
    rw [ENNReal.tsum_comm]
    simp only [ENNReal.tsum_mul_left, ← ih, tsum_fintype, PMF.uniformOfFintype_apply, Prog.expect, sumFin_eq, ← Finset.mul_sum]
    push_cast
    rw [ENNReal.ofReal_div_of_pos (by positivity), ofReal_sum_of_nonneg fun i _ => by exact_mod_cast nn _, div_eq_mul_inv, mul_comm]
    congr 2
    rw [← Nat.cast_succ, ofReal_natCast]; simp

/-- `probWith`-style evaluation: queries answered by a function. -/
theorem law_fixed (F : ∀ q, S.R q) (p : Prog S α) : law (p.lift (S' := Sig.empty) fun q => .pure (F q)) = (dice p).eval F := by
  rw [law, dice_lift]; exact eval_subst _ _ _ (fun _ => rfl) _

/-- Renaming the queries keeps the budgets. -/
theorem atMost_lift {S' : Faest.Sig} (g : S.Q → S'.Q) (G : ∀ q : S.Q, Prog S' (S.R q)) (c : ∀ q, S'.R (g q) ≃ S.R q)
    (hG : ∀ q, G q = .query (g q) fun r => .pure (c q r)) (w : S'.Q → Bool) (f : α → β) (p : Prog S α) (n : ℕ) :
    ((p.lift G).bind fun a => .pure (f a)).AtMost w n ↔ p.AtMost (fun q => w (g q)) n := by
  induction p generalizing n with
  | pure a => rfl
  | unif m k ih => exact forall_congr' fun i => ih i n
  | query q k ih =>
    simp only [Prog.lift, hG, Prog.bind, Prog.AtMost, ih]
    rw [(c q).forall_congr_right (q := fun r => (k r).AtMost _ (n - 1)), (c q).forall_congr_right (q := fun r => (k r).AtMost _ n)]

theorem lift_ask (p : Prog S α) : p.lift Prog.ask = p := by
  induction p <;> simp_all [Prog.lift, Prog.ask, Prog.bind]

/-- A program whose result is not used can be left out. -/
def Quiet (p : Prog S α) : Prop := ∀ {γ} (c : Comp S.Q S.R γ), Same ((dice p).bind fun _ => c) c
theorem Quiet.pure (a : α) : Quiet (S := S) (.pure a) := fun _ => .refl _
theorem Quiet.bits (n) : Quiet (S := S) (Prog.bits n) := fun _ _ _ _ => by simp [Prog.bits, dice, Comp.bind, Comp.run]
theorem Quiet.bind {p : Prog S α} {f : α → Prog S β} (h : Quiet p) (hf : ∀ a, Quiet (f a)) : Quiet (p.bind f) := fun c => by
  rw [dice_bind, bind_assoc]; exact (Same.bind (.refl _) fun a => hf a c).trans (h c)
theorem Quiet.vec {p : Prog S α} (h : Quiet p) : ∀ n, Quiet (p.vec n)
  | 0 => Quiet.pure _
  | n + 1 => Quiet.bind (Quiet.vec h n) fun _ => Quiet.bind h fun _ => Quiet.pure _

end Games.N000006
