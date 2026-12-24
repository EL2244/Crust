import Join.SealClosing
import Join.SealThinType
/-! The block proof at its own sizes: the entries for 2^9 and 2^21 sites, verifiers built to every entry over fields of 2^32 and 2^128
elements, and a toy plan on Keccak-p[1600, 12] whose rows one table meets and another breaks. -/
open Finset Module Classical
open scoped NNReal
set_option linter.deprecated false
namespace LoggedLedger.Witness
open Seal BlockRowFolds
abbrev B32 := GaloisField 2 32
abbrev K128 := FiniteField.Extension B32 2 4
noncomputable instance : Fintype B32 := Fintype.ofFinite _
noncomputable instance : Fintype K128 := Fintype.ofFinite _
instance : CharP K128 2 := charP_of_injective_algebraMap (algebraMap B32 K128).injective 2
theorem card32 : Fintype.card B32 = 2 ^ 32 := Nat.card_eq_fintype_card.symm.trans (GaloisField.card 2 32 (by omega))
theorem card128 : Fintype.card K128 = 2 ^ 128 := by
  rw [Module.card_eq_pow_finrank (K := B32), card32, FiniteField.finrank_extension B32 2 4, ← pow_mul]

/-- The entry for 512 sites has no inner level, the entry for 2^21 sites has two, and both meet their conditions. -/
theorem entries_hold : (∃ x ∈ ents, x.J = 512 ∧ x.ins = [] ∧ x.Holds) ∧ ∃ x ∈ ents, x.J = 2 ^ 21 ∧ x.ins.length = 2 ∧ x.Holds := by
  have a : ∃ x ∈ ents, x.J = 512 ∧ x.ins.length = 0 := by decide +kernel
  have b : ∃ x ∈ ents, x.J = 2 ^ 21 ∧ x.ins.length = 2 := by decide +kernel
  exact ⟨a.imp fun x h => ⟨h.1, h.2.1, List.length_eq_zero_iff.1 h.2.2, ents_hold x h.1⟩, b.imp fun x h => ⟨h.1, h.2.1, h.2.2, ents_hold x h.1⟩⟩

/-- Every listed entry has a verifier built to its sizes. It meets all hypotheses of built_one, so its first oracle names at most one table,
and it accepts after a true claim on any table that fits the lowest level. -/
theorem built_entries : ∀ x ∈ ents, ∃ (Y : Type) (_ : Fintype Y) (S : (ℕ → ℝ≥0) → Stage K128 Y × IStage ℕ (List K128) K128 Y)
    (κ : Fin x.lv0.w × Fin x.lv0.k ↪ Y), Seal.Built B32 x.top x.ins Y S ∧ Fintype.card B32 = 2 ^ 32 ∧ (x.top.last x.adv).Holds ∧
    (∀ ε j cl, IAll (fun o => ∀ U φ φ', o.2 U φ → o.2 U φ' → φ = φ') ((S ε).2 j cl)) ∧
    ∀ ε, Shuts (S ε).2 fun φ => ∀ y ∉ Set.range κ, φ y = 0 := fun x hx => by
  have h := ents_hold x hx
  obtain ⟨Y, i, S, κ, b, c⟩ := built_shuts card32 card128 rfl h.last h.shape.2.2.1.2.2 _ h.shape.2.2.2 h.inner
  exact ⟨Y, i, S, κ, b, card32, h.last, built_one b card32 h.last, c⟩
/-- The same at the entry for 2^21 sites, with two inner levels. -/
theorem built_largest : ∃ x ∈ ents, x.J = 2 ^ 21 ∧ x.ins.length = 2 ∧
    ∃ (Y : Type) (S : (ℕ → ℝ≥0) → Stage K128 Y × IStage ℕ (List K128) K128 Y), Seal.Built B32 x.top x.ins Y S :=
  entries_hold.2.imp fun x h => ⟨h.1, h.2.1, h.2.2.1, (built_entries x h.1).imp fun _ ⟨_, S, _, b, _⟩ => ⟨S, b⟩⟩
open PolyMultLevels in
/-- If a prover reaches g at all coins and G fails only on bad sets of chance below 1, some run ends in both. -/
theorem some_run {O : Type} {g G} (p : Iop ℕ (List K128) O) : ∀ Us b bs, Closes ⊤ g p Us b → IGr 133 p bs → (∀ x ∈ bs, x < 133) →
    (p.toProto Us).RBR G → ¬ (p.toProto Us).All fun o => ¬ (g o.1 o.2 ∧ G o) := by
  induction p with
  | done o => exact fun _ _ _ c _ _ r n => n ⟨c.2, r⟩
  | send _ _ ih => exact fun _ _ _ ⟨m, c⟩ i l r n => ih m _ _ _ c (i m) l (r m) (n m)
  | commit _ ih => exact fun _ _ _ ⟨_, U, _, c⟩ i l r n => ih _ _ _ c i l (r U) (n U)
  | read j x _ ih =>
    rintro Us _ _ ⟨-, U, e, c⟩ i l r n
    simp only [Iop.toProto, e, Option.getD_some] at r n
    exact ih _ _ _ _ c (i _) l r n
  | coin ε C _ ih =>
    rintro Us _ _ ⟨⟨_, -⟩, c⟩ ⟨b, bs, rfl, le, i⟩ l ⟨bad, pr, r⟩ n
    have lt : ε < 1 := le.trans_lt ((div_lt_one (by positivity)).2 (pow_lt_pow_right₀ one_lt_two (l b List.mem_cons_self)))
    obtain ⟨x, hx⟩ : ∃ x, ¬ bad x := not_forall.1 fun a => (pr.trans_lt (NNReal.coe_lt_coe.2 lt)).ne (by simp [PolyMultLevels.Pr, a])
    exact ih x _ _ _ (c x) (i x) (fun y h => l y (List.mem_cons_of_mem _ h)) (r x hx) (n x)
/-- The table is named in fact: for each table φ that fits the lowest level and each form, after the claim on φ some run
accepts, and its first oracle names a table with the claimed value. -/
theorem built_names : ∀ x ∈ ents, ∃ (Y : Type) (_ : Fintype Y) (S : (ℕ → ℝ≥0) → Stage K128 Y × IStage ℕ (List K128) K128 Y)
    (κ : Fin x.lv0.w × Fin x.lv0.k ↪ Y) (ε : ℕ → ℝ≥0), Seal.Built B32 x.top x.ins Y S ∧ 0 < x.lv0.w * x.lv0.k ∧
    ∀ (φ : Y → K128) (f : Dual K128 (Y → K128)), (∀ y ∉ Set.range κ, φ y = 0) → ¬ (((S ε).2 0 (.done (True, f, f φ))).toProto []).All
      fun o => ¬ (o.1.1 ∧ ∃ U, [U] <+: o.2 ∧ ∃ ψ, o.1.2 U ψ ∧ f ψ = f φ) := fun x hx => by
  have h := ents_hold x hx
  have small : ∀ x ∈ ents, 0 < x.lv0.w * x.lv0.k ∧ ∀ b ∈ x.lv0.gf :: bits x.top x.ins, b < 133 := by decide +kernel
  obtain ⟨Y, i, S, κ, b, -, -, -, c⟩ := built_entries x hx
  obtain ⟨ε, t, k⟩ := b.sound card32 card128 h.last ⟨h.shape.2.2.1.1, h.shape.2.2.1.2.1⟩ h.inner
  refine ⟨Y, i, S, κ, ε, b, (small x hx).1, fun φ f z n => some_run _ [] _ _ (c ε [] (.done (True, f, f φ)) φ z fun U => ⟨rfl, rfl, trivial, rfl⟩)
    (k 0 _ [] rfl) (small x hx).2 ((b.impl ε).rbr [] (.done (True, f, f φ)) (.done (True, f, f φ)) (fun _ => rfl) _
      (BlockRowProofs.tower_sound t _ (fun ψ => f ψ = f φ) fun _ e _ => e)) ?_⟩
  exact n.mono fun o a ⟨y, U, p, q⟩ => a ⟨y, U, p, q y⟩

open FlatLedger.Gate in
/-- Keccak-p[1600, 12] as a round function on five bits a row. -/
noncomputable def keccakRounds : Kp KI :=
  ⟨(Kec.flip.trans (AddEquiv.trans ⟨kL, lin_add kOff⟩ Kec.flip.symm)).toLinearEquiv fun a x => ZMod.map_smul _ a x,
    fun i => Kec.flip.symm (rcs 3 i)⟩
open FlatLedger.Gate in
theorem keccakRounds_perm (v) : Kec.flip (keccakRounds.perm 3 v) = perm 3 (Kec.flip v) := by
  have : ∀ n, run kL (rcs 3) (Kec.flip v) n = Kec.flip (keccakRounds.st v n) := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [run, ih]; rfl
  exact ((perm_eq_run (by omega) _).trans (this _)).symm
section
variable {K Y : Type} [Field K] [Fintype K] [Algebra F2 K] [Fintype Y] [DecidableEq Y] (y : Y) {n : ℕ} (e : Fin n ≃ Fin 5 × Y) (p : Kp Y)
/-- A toy program of one call, batched. A record is an output. Row 0 is the product of two input bits, at depth 1; the other rows compare the output. -/
noncomputable def preimage : Prg K (Fin 5 × Y ⊕ Fin 5 × Y) (Fin 5 × Y → F2) where
  bat := true; C := 1; s := 1; nr := n + 1; le := le_rfl
  Wi := Option (Fin 5 × Y ⊕ Fin 5 × Y)
  Cv := Unit
  row ρ io := Fin.cases (io 0 (.inr (0, y)) * io 0 (.inr (1, y))) fun j => io 0 (.inl (e j)) - up K ρ (e j)
  circ _ _ := ⟨(·.elim 1 0), 0, 0, 0, fun _ => some (.inr (0, y)), 1, fun w _ w' => if w = none ∧ w' = some (.inr (1, y)) then 1 else 0,
    fun _ _ h => absurd rfl h, fun _ _ _ h => by obtain ⟨⟨rfl, rfl⟩, -⟩ := ite_ne_right_iff.1 h; exact ⟨rfl, one_pos, one_pos⟩⟩
  cd := 1
  cd_eq _ _ := rfl
  top _ _ := by rintro (_ | _) <;> simp
  view _ := LinearMap.pi fun w => w.elim 0 fun n => LinearMap.proj n ∘ₗ LinearMap.proj (0 : Fin 1)
  pub _ ρ w := w.elim 0 (Sum.elim (-up K ρ) 0)
  φ o _ := o 0 • LinearMap.proj none + ∑ j : Fin n, o j.succ • LinearMap.proj (some (.inl (e j)))
  weigh o ρ io x h := by
    have a : ∀ n, x (some (.inr n)) = io 0 (.inr n) := fun n => (h _).trans (by simp [Circ.rhs])
    have b : ∀ n, x (some (.inl n)) = io 0 (.inl n) - up K ρ n := fun n => (h _).trans (by simp [Circ.rhs, sub_eq_add_neg])
    have c : x none = io 0 (.inr (0, y)) * io 0 (.inr (1, y)) := (h _).trans (by simp [Circ.rhs, a])
    simp [b, c, Fin.sum_univ_succ]
/-- Two inputs, and the list of their outputs. -/
def inp (i : ℕ) : Fin 5 × Y → F2 := if i = 0 then 0 else Pi.single (0, y) 1
noncomputable def outs : List (Unit × List (Fin 5 × Y → F2)) := [((), [p.perm 3 (inp y 0), p.perm 3 (inp y 1)])]
/-- The rows say that sites 0 and 1 hold the two inputs. -/
theorem preimage_rows [CharP K 2] (f : GroupPlan.Fits (fun _ => preimage (K := K) y e) (outs y p)) (l em w) :
    (GroupPlan.plan f l default p (.refl K) em).Rows w ↔ ∀ i < 2, p.In 3 (w (cube l i)) = inp y i := by
  have inj : Function.Injective (p.perm 3) := by
    have c : Function.Injective fun a => chi (p.L a) := Function.LeftInverse.injective p.Bk_chi
    have : ∀ n, Function.Injective (p.st · n) := fun n => by
      induction n with
      | zero => exact fun _ _ => id
      | succ n ih => exact fun a b e => ih (c (add_right_cancel e))
    exact this _
  rw [GroupPlan.plan_rows]
  refine Fin.forall_fin_one.trans (forall₂_congr fun i lt => ?_)
  have s : ∀ m, GroupPlan.site l (default : GroupPlan.Ord (fun _ => preimage (K := K) y e) (outs y p)) (0 : Fin 1) i m = cube l i := fun m => by
    obtain rfl := Fin.fin_one_eq_zero m
    exact congrArg (cube l) ((congrArg₂ _ (sum_eq_zero fun b h => absurd (mem_filter.1 h).2 (by
      rw [Fin.fin_one_eq_zero b]; exact lt_irrefl _)) (Nat.mul_one i)).trans (zero_add i))
  have r : GroupPlan.rc (outs y p) (0 : Fin 1) i = p.perm 3 (inp y i) := by
    have lt : i < 2 := lt
    interval_cases i <;> rfl
  simp only [s, r]
  generalize p.In 3 (w (cube l i)) = v
  refine ⟨fun h => inj (funext fun n => (algebraMap F2 K).injective (sub_eq_zero.1 ?_)), fun h => funext (Fin.cases ?_ fun j => ?_)⟩
  · obtain ⟨j, rfl⟩ := e.surjective n
    exact congrFun h j.succ
  · subst h
    show algebraMap F2 K (inp y i (0, y)) * algebraMap F2 K (inp y i (1, y)) = 0
    rw [show inp y i (1, y) = 0 by unfold inp; split_ifs <;> simp, map_zero, mul_zero]
  · subst h
    exact sub_self _
end
abbrev Bits := Fin 5 × FlatLedger.Gate.KI
noncomputable def place : Fin 1600 ≃ Bits := Fintype.equivOfCardEq (by simp)
theorem outs_fit : GroupPlan.Fits (fun _ => preimage (K := K128) 0 place) (outs 0 keccakRounds) := by
  refine ⟨fun a => ?_, (Fin.sum_univ_one _).trans_le (show 2 * 1 ≤ _ by norm_num)⟩
  obtain rfl := Fin.fin_one_eq_zero a
  show Nat.clog 2 1601 + Nat.clog 2 1 + Nat.clog 2 2 ≤ 32
  decide +kernel
noncomputable def keccakStages : Stages K128 keccakRounds :=
  .of (Function.Embedding.nonempty_of_card_le (by simp)).some _ _ (fun _ => rfl) fun _ => rfl
/-- The plan for two records of 1,601 rows on 2^9 sites. -/
noncomputable def keccakPlan : Plan K128 K128 Bits 9 := GroupPlan.plan outs_fit 9 default keccakRounds (.refl _) keccakStages
/-- Its program at the challenges c: one batched unit, indexed by one bit, with five depths. -/
noncomputable def keccakProg (c : keccakPlan.σ ⊕ Fin keccakPlan.L → K128) : Seal.Prog K128 (Bits ⊕ Bits) 9 := keccakPlan.prog c
theorem keccakProg_shape (c) : (keccakProg c).us.length = 1 ∧ (∀ u, (keccakProg c).n u = 1) ∧ (keccakProg c).ds.length = 5 :=
  ⟨(length_toList _).trans (Fintype.card_sigma.trans ((Fin.sum_univ_one _).trans (Fintype.card_fin 1))), fun ⟨a, _⟩ => by
    obtain rfl := Fin.fin_one_eq_zero a
    exact Nat.clog_eq_one le_rfl le_rfl, rfl⟩
theorem keccakPlan_rows (w) : keccakPlan.Rows w ↔ ∀ i < 2, keccakRounds.In 3 (w (cube 9 i)) = inp 0 i :=
  preimage_rows 0 place keccakRounds outs_fit 9 keccakStages w
/-- Both halves of steps_rbr apply: one table meets the rows and the honest messages leave a true claim, and another breaks them
and leaves a false one. -/
theorem keccakPlan_steps : (∃ w, keccakPlan.Rows w ∧ keccakPlan.steps.Complete fun o => o.2 = Plan.left w o.1) ∧
    ∃ w, ¬ keccakPlan.Rows w ∧ keccakPlan.steps.RBR fun o => o.2 ≠ Plan.left w o.1 := by
  have a : keccakPlan.Rows fun c => (keccakRounds.In 3).symm (inp 0 (c 0).toNat) := (keccakPlan_rows _).2 fun i lt => by
    rw [Equiv.apply_symm_apply, show (cube 9 i 0).toNat = i by interval_cases i <;> rfl]
  have b : ¬ keccakPlan.Rows fun _ => (keccakRounds.In 3).symm 1 := fun h => by
    have := congrFun ((keccakPlan_rows _).1 h 0 two_pos) (0, 0)
    rw [Equiv.apply_symm_apply] at this
    exact one_ne_zero this
  exact ⟨⟨_, a, (keccakPlan.steps_rbr _).2 a⟩, _, b, (keccakPlan.steps_rbr _).1 b⟩
/-- At some challenges the program's value is 0 on one table and not on another. -/
theorem keccakProg_val : ∃ c io io', (keccakProg c).val io = 0 ∧ (keccakProg c).val io' ≠ 0 := by
  obtain ⟨⟨w, a, -⟩, w', b, -⟩ := keccakPlan_steps
  have s := keccakPlan.mix.small (keccakPlan.row fun c => keccakPlan.io (w' c)) (by simpa [Plan.Rows] using b)
  obtain ⟨c, n⟩ : ∃ c, ¬ keccakPlan.mix.val (keccakPlan.row fun c => keccakPlan.io (w' c)) c = 0 := not_forall.1 fun e => by
    have d : (keccakPlan.D : ℝ) / Fintype.card K128 < 1 := by rw [card128, show keccakPlan.D = 32 from rfl]; norm_num
    exact (s.trans_lt d).ne (by simp [PolyMultLevels.Pr, e])
  exact ⟨c, fun c => keccakPlan.io (w c), _, (keccakPlan.start _ c).trans (by simp [Mix.val, mle, a _ _]), (keccakPlan.start _ c).trans_ne n⟩
end LoggedLedger.Witness
#print axioms LoggedLedger.Witness.entries_hold
#print axioms LoggedLedger.Witness.built_entries
#print axioms LoggedLedger.Witness.built_names
#print axioms LoggedLedger.Witness.keccakProg_shape
#print axioms LoggedLedger.Witness.keccakPlan_steps
#print axioms LoggedLedger.Witness.keccakProg_val
