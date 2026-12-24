import Vrf.Vole.Proof.CompleteLaw
import Vrf.Vole.Proof.CompleteTrees
/-! # Completeness of the hashed forms -/
noncomputable section
namespace Vrf.Vole
open Classical Common Gadget
open scoped ENNReal

/-! ## Programs that make no marked call -/
section Quiet
variable {Z α β ι : Type} {V : Z → Type} {o : Z → Bool}
theorem quiet_bind {p : Prog Z V α} {f : α → Prog Z V β} (hp : p.Calls o 0) (hf : ∀ a, (f a).Calls o 0) : (p >>= f).Calls o 0 :=
  hp.bind hf
theorem quiet_all [Fintype ι] {f : ι → Prog Z V α} (h : ∀ i, (f i).Calls o 0) : (all f).Calls o 0 := calls_all h
theorem quiet_allD {β : ι → Type} [Fintype ι] {f : (i : ι) → Prog Z V (β i)} (h : ∀ i, (f i).Calls o 0) : (allD f).Calls o 0 :=
  calls_allD h
theorem quiet_growTree {H : Type} {T : (n : ℕ) → Idx n → Bits H → Prog Z V (Bits H)} (hT : ∀ n p s, (T n p s).Calls o 0) (a δ) :
    ∀ n, (growTree T a δ n).Calls o 0
  | 0 => trivial
  | n + 1 => quiet_bind (quiet_growTree hT a δ n) fun _ => quiet_bind (quiet_all fun _ => .ite trivial (hT ..)) fun _ => trivial
theorem Tr.quiet_grow {P Seed : Type} {X : P → Seed → Prog Z V (Seed × Seed)} (hX : ∀ p s, (X p s).Calls o 0) :
    ∀ (t : Tr P ι) s, (t.grow X s).Calls o 0
  | .leaf _, _ => trivial
  | .node _ l r, _ => quiet_bind (hX ..) fun _ => quiet_bind (quiet_grow hX l _) fun _ => quiet_bind (quiet_grow hX r _) fun _ => trivial
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {Salt F : Type}
structure Chain.Quiet (C : Chain R V Salt F) (o : Z → Bool) : Prop where
  (first : ∀ s σ f m, (C.first s σ f m).Calls o 0) (one : ∀ h, (C.one h).Calls o 0)
  (second : ∀ h α β m, (C.second h α β m).Calls o 0) (ask : ∀ k h, (C.ask k h).Calls o 0) (next : ∀ k h m, (C.next k h m).Calls o 0)
  (chi : ∀ h, (C.chi h).Calls o 0) (third : ∀ h a a0, (C.third h a a0).Calls o 0)
theorem Chain.Quiet.rounds {C : Chain R V Salt F} (hC : C.Quiet o) (k : ℕ) (a : Fin k → List R.Ch → R.Msg) (h l) :
    (C.rounds k a h l).Calls o 0 := by
  induction k generalizing h l with
  | zero => trivial
  | succ k ih => exact quiet_bind (hC.ask ..) fun _ => quiet_bind (hC.next ..) fun _ => ih ..
theorem Chain.Quiet.talk {C : Chain R V Salt F} (hC : C.Quiet o) (s σ f m0 say u v) : (C.talk s σ f m0 say u v).Calls o 0 :=
  quiet_bind (hC.first ..) fun _ => quiet_bind (hC.one _) fun _ => quiet_bind (hC.second ..) fun _ =>
  quiet_bind (hC.rounds ..) fun _ => quiet_bind (hC.chi _) fun _ => quiet_bind (hC.third ..) fun _ => trivial
end Quiet

variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)}
/-- The digest and the counter that a point of the proof of work belongs to. -/
def Pt.trial : Pt R X → Option (X.D × Fin X.counters) | .grind h i | .delta h i => some (h, i) | _ => none
def Pt.digest (z : Pt R X) : Option X.D := z.trial.map Prod.fst
variable (R) in
/-- The counter i is not valid at h. -/
def miss (short : S.Chal → Prop) (h : X.D) (i : Fin X.counters) : Run X R Prop :=
  (fun y => ∀ c ∈ y, c = 0 ∨ ¬ short c) <$> lastCall h i
theorem noDraw_lastCall (h : X.D) (i) : NoDraw (lastCall (R := R) h i) :=
  noDraw_bind (noDraw_call _) fun _ => noDraw_ite (noDraw_map _ (noDraw_call _)) trivial
theorem calls_miss {o : Pt R X → Bool} {short h i} (h1 : o (.grind h i) = false) (h2 : o (.delta h i) = false) :
    (miss R short h i).Calls o 0 :=
  (quiet_bind (.call_zero h1 _) fun _ => .ite (Prog.Calls.call_zero h2 _).map (.pure _ _)).map
theorem mean_unif_ind {α : Type} [Fintype α] [Nonempty α] (P : α → Prop) :
    mean (unif α) (fun a => ind (P a)) = .ofReal (Nat.card {a // P a} / Nat.card α) := by
  rw [mean_unif, ENNReal.ofReal_div_of_pos (by exact_mod_cast Nat.card_pos), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  simp [ind, Fintype.card_subtype]
theorem card_below (n d : ℕ) : Nat.card {a : Fin d // a.val < n} = min n d := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Fin.card_filter_val_lt, min_comm]
theorem mean_invalid (short : S.Chal → Prop) :
    mean (unif (Fin X.den × S.Chal)) (fun y => ind (¬ (y.1.val < X.num ∧ y.2 ≠ 0 ∧ short y.2))) =
    .ofReal (1 - (min X.num X.den : ℕ) / X.den * (Nat.card {c : S.Chal // c ≠ 0 ∧ short c} / Nat.card S.Chal)) := by
  have := mean_ind_add_not (unif (Fin X.den × S.Chal)) fun y => y.1.val < X.num ∧ y.2 ≠ 0 ∧ short y.2
  rw [mean_unif_prod] at this
  simp only [ind_and (_ < _), mean_mul, mean_mul_const] at this
  rw [mean_unif_ind, mean_unif_ind, card_below, Nat.card_eq_fintype_card (α := Fin _), Fintype.card_fin] at this
  rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.eq_sub_of_add_eq' ENNReal.one_ne_top ((add_comm _ _).trans this)
theorem invalid_nonneg (short : S.Chal → Prop) :
    (0 : ℝ) ≤ 1 - (min X.num X.den : ℕ) / X.den * (Nat.card {c : S.Chal // c ≠ 0 ∧ short c} / Nat.card S.Chal) :=
  sub_nonneg.2 (mul_le_one₀ (div_le_one_of_le₀ (by exact_mod_cast min_le_right _ _) (by positivity))
    (by positivity) (div_le_one_of_le₀ (by exact_mod_cast Finite.card_subtype_le _) (by positivity)))
theorem odds_miss (short : S.Chal → Prop) (h : X.D) (i) : odds Pt.law (miss R short h i) (fun _ => none) =
    .ofReal (1 - (min X.num X.den : ℕ) / X.den * (Nat.card {c : S.Chal // c ≠ 0 ∧ short c} / Nat.card S.Chal)) := by
  have e : odds Pt.law (miss R short h i) (fun _ => none) = mean (unif (Fin X.den)) fun a => mean (unif S.Chal) fun c =>
      ind (¬ (a.val < X.num ∧ c ≠ 0 ∧ short c)) := by
    rw [odds, miss, mean_lawWith_map, lastCall, at', mean_lawWith_call_seq, ro_none _ rfl, mean_map]
    refine mean_congr _ fun a _ => ?_
    split
    · next ha =>
      rw [mean_lawWith_map, at', lawWith_call, ro_none _ (by simp), mean_map]
      exact mean_congr _ fun c _ => ind_congr (by simp only [ha, Option.mem_def, Option.some.injEq, forall_eq', true_and]; tauto)
    · next ha => simp [ha, lawWith]
  rw [e, ← mean_invalid, mean_unif_prod]

theorem Space.Chain.Known.facts {C : X.Chain R} (h : C.Known) : C.Plain ∧ C.Quiet (·.digest.isSome) ∧
    ∃ (d : C.D → X.D) (n : X.counters = C.counters), ∀ h i, C.last h (i.cast n) = lastCall (d h) i := by
  rcases h with rfl | ⟨e, rfl⟩
  · exact ⟨⟨fun _ _ _ _ => noDraw_call _, fun _ => noDraw_call _, fun _ _ _ _ => noDraw_call _, fun _ _ => noDraw_call _,
      fun _ _ _ => noDraw_call _, fun _ => noDraw_call _, fun _ _ _ => noDraw_call _, fun _ _ => noDraw_lastCall _ _⟩,
      ⟨fun _ _ _ _ => .call_zero rfl _, fun _ => .call_zero rfl _, fun _ _ _ _ => .call_zero rfl _, fun _ _ => .call_zero rfl _,
      fun _ _ _ => .call_zero rfl _, fun _ => .call_zero rfl _, fun _ _ _ => .call_zero rfl _⟩, id, rfl, fun _ _ => rfl⟩
  · exact ⟨⟨fun _ _ _ _ => trivial, fun _ => noDraw_call _, fun _ _ _ _ => trivial, fun _ _ => noDraw_call _,
      fun _ _ _ => trivial, fun _ => noDraw_call _, fun _ _ _ => trivial, fun _ _ => noDraw_lastCall _ _⟩,
      ⟨fun _ _ _ _ => trivial, fun _ => .call_zero rfl _, fun _ _ _ _ => trivial, fun _ _ => .call_zero rfl _,
      fun _ _ _ => trivial, fun _ => .call_zero rfl _, fun _ _ _ => trivial⟩, e, rfl, fun _ _ => rfl⟩

variable {T : Trees S (Pt.Ans (R := R) (X := X)) X.Salt} {e} {C : X.Chain R} {sa co}
theorem hashed_plain (hC : C.Plain) : (hashed T e C sa co).Plain :=
  ⟨hC, fun _ _ => by cases sa <;> first | exact noDraw_call _ | trivial, fun _ _ _ _ => noDraw_call _, fun _ _ _ _ => noDraw_call _⟩
theorem hashed_quiet (qT : ∀ σ a δ, (T.grow σ a δ).Calls (·.digest.isSome) 0) (hQ : C.Quiet (·.digest.isSome)) {St W K : Type}
    (U : Outer R St W K) (s w) : ((hashed T e C sa co).before U s w).Calls (·.digest.isSome) 0 :=
  .sample_bind fun _ => quiet_bind (by cases co <;> first | trivial | exact .sample _ _) fun _ =>
  quiet_bind (by cases sa <;> first | exact .call_zero rfl _ | trivial) fun _ =>
  quiet_bind (.map (by cases co <;> first | exact .call_zero rfl _ | exact .sample _ _)) fun _ =>
  quiet_bind (quiet_bind (quiet_bind (qT _ _ _) fun _ => quiet_bind (quiet_allD fun _ => .call_zero rfl _) fun _ =>
    quiet_bind (quiet_all fun _ => .call_zero rfl _) fun _ => quiet_bind (quiet_all fun _ => .call_zero rfl _) fun _ => trivial)
    fun _ => quiet_bind (hQ.talk _ _ _ _ _ _ _) fun _ => trivial) fun _ => trivial
theorem hashed_complete {short} (hT : T.Correct short) (qT : ∀ σ a δ, (T.grow σ a δ).Calls (·.digest.isSome) 0) (hC : C.Known)
    (hS : S.Exact) (hR : R.Graded (S.dm + 1)) {St W K : Type} {U : Outer R St W K} (hU : U.Honest) (hK : U.Carries) (F once t) :
    ((hashed T e C sa co).system F U once t).Complete Pt.law fun q => (min (q + 1) (Fintype.card X.D) : ℕ) *
      (1 - (min X.num X.den : ℕ) / X.den * (Nat.card {c : S.Chal // c ≠ 0 ∧ short c} / Nat.card S.Chal)) ^ X.counters := by
  intro G RG E B q hB
  obtain ⟨hP, hQ, d, n, hd⟩ := hC.facts
  have hO : (hashed T e C sa co).Plain := hashed_plain hP
  set p : ℝ := 1 - (min X.num X.den : ℕ) / X.den * (Nat.card {c : S.Chal // c ≠ 0 ∧ short c} / Nat.card S.Chal) with hp
  have p0 : 0 ≤ p := invalid_nonneg short
  let bad := fun h => allOf (miss R (X := X) short h) (List.finRange _)
  have loc : ∀ h, (bad h).Calls (fun z => z.digest ≠ some h) 0 := fun h =>
    calls_allOf fun i _ => calls_miss (by simp [Pt.digest, Pt.trial]) (by simp [Pt.digest, Pt.trial])
  have rare : ∀ h, odds Pt.law (bad h) (fun _ => none) ≤ .ofReal p ^ X.counters := fun h => by
    rw [odds_allOf _ (fun z => z.trial.map Prod.snd) (fun i => calls_miss (by simp [Pt.trial]) (by simp [Pt.trial]))
      (List.nodup_finRange _)]
    simp only [odds_miss, ← hp]
    simp
  have quiet := hashed_quiet (e := e) (sa := sa) (co := co) qT hQ U
  refine Env.pr_le_ofReal _ (by positivity) ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_pow p0]
  exact Ops.complete_rom hT hO (accepted _ _ _ _ _ _ hS hR hT hO) hU hK Pt.law loc rare
    (fun h => noDraw_allOf (fun i => noDraw_map _ (noDraw_lastCall _ _)) _) d
    (fun g h st => (val_allOf ..).2 fun i _ => by rw [miss, val_map]; exact hd h i ▸ st (i.cast n)) (fun s w => (quiet s w).law) F once t E hB

variable (G : Gadget) (Head Tail Pad Seed Com : Type) [Fintype Head] [Fintype Tail] [Fintype Pad] [Fintype Seed] [Fintype Com]
  [Inhabited Seed] [Inhabited Com] (dm ln : ℕ)
theorem leanComplete : LeanComplete G Head Tail Pad Com dm ln := fun _ _ _ _ _ _ _ _ _ F once t hS hR hC hU hK =>
  hashed_complete (leanCorrect _ _ _ _ _ _ _ _ _ _ _ fun _ _ _ _ _ => by split <;> first | exact noDraw_call _ | trivial)
    (fun _ _ _ => quiet_allD fun _ => quiet_growTree (fun _ _ _ => by split <;> first | exact .call_zero rfl _ | trivial) ..)
    hC hS hR hU hK F once t
theorem wholeComplete : WholeComplete G Tail Pad Seed Com dm ln := fun _ _ _ _ _ _ _ _ _ _ _ _ F once t hS hR hC hU hK =>
  hashed_complete (wholeCorrect _ _ _ _ _ _ _ _ _ _ _ _ _ _ fun _ _ _ => noDraw_call _)
    (fun _ _ _ => quiet_bind (Tr.quiet_grow (fun _ _ => .call_zero rfl _) ..) fun _ =>
      quiet_bind (Tr.quiet_grow (fun _ _ => .call_zero rfl _) ..) fun _ => trivial) hC hS hR hU hK F once t
end Vrf.Vole
