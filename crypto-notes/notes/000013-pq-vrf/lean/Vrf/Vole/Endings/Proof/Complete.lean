import Vrf.Vole.Proof.EndingSearch
import Vrf.Vole.Proof.CompleteFigures
/-! # Honest proofs for each ending -/
noncomputable section
namespace Vrf.Vole.Ending
open Classical Common Gadget Shape
open scoped ENNReal
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)} (ζ : Ending X)
section Any
variable {Z : Type} {V : Z → Type} {O : Ops R Z V} {g : (z : Z) → V z} {short : S.Chal → Prop}
theorem prove_draft (x w) : ζ.prove O x w = (do
    let sent ← O.nonce; let σ ← O.salt x.1 sent; let k ← O.coins x.1 σ w
    let y ← O.draft x w sent σ k
    Option.map y.2 <$> ζ.search O y.1 (O.T.reveal σ k.1 (w ∘ .inl)) (List.finRange _)) := by
  obtain ⟨s, m0, tell⟩ := x
  simp only [ζ.prove_eq, Ops.upto, Ops.draft, Ops.commit, Chain.talk, bind_assoc, pure_bind]
  rfl
variable (hT : O.T.Correct short) (hO : O.Plain) (hS : S.Exact) (hR : R.Graded (S.dm + 1)) (wide : ∀ c, ζ.takes c → S.Wide c)
include hT hO
theorem noDraw_verify (s π) : NoDraw (ζ.verify O s π) := by
  rw [ζ.verify_eq]
  refine noDraw_bind (hO.salt ..) fun σ => noDraw_bind (Ops.noDraw_recover hT hO ..) fun y => ?_
  split
  · exact noDraw_bind (Chain.noDraw_replay hO.chain ..) fun _ => noDraw_map _ (hO.chain.last ..)
  · trivial
theorem mem_prove {x w π} (h : some π ∈ (fixed g (ζ.prove O x w)).support) :
    ∃ sent k y, val g (ζ.search O (val g (O.draft x w sent (val g (O.salt x.1 sent)) k)).1
      (O.T.reveal (val g (O.salt x.1 sent)) k.1 (w ∘ .inl)) (List.finRange _)) = some y ∧
      (val g (O.draft x w sent (val g (O.salt x.1 sent)) k)).2 y = π := by
  rw [ζ.prove_draft] at h
  obtain ⟨sent, -, h⟩ := (mem_fixed_bind g).1 h
  rw [fixed_bind_val g (hO.salt ..)] at h
  obtain ⟨k, -, h⟩ := (mem_fixed_bind g).1 h
  rw [mem_fixed_val g (noDraw_bind (Ops.noDraw_draft hT hO ..) fun _ => noDraw_map _
    (ζ.noDraw_search hO.chain.last (hT.reveal _ _ _) _)), val_bind, val_map] at h
  exact ⟨sent, k, Option.map_eq_some_iff.1 h.symm⟩
include hS hR wide
/-- On all tables, each proof that the prover can return for a witness is accepted. -/
theorem accepts {x w π} (hw : R.Holds x w) (h : some π ∈ (fixed g (ζ.prove O x w)).support) :
    fixed g (ζ.verify O x.1 π) = .pure true := by
  obtain ⟨sent, k, y, hy, rfl⟩ := ζ.mem_prove hT hO h
  rw [fixed_eq_val g (ζ.noDraw_verify hT hO ..)]
  refine congrArg _ ?_
  obtain ⟨hl, h0, ho⟩ := (ζ.val_search _).1 y hy
  simp only [Ops.draft, val_bind, val_pure] at hl ⊢
  have hc : ∀ s σ f m0 say u v c i, ((val g (O.C.talk s σ f m0 say u v)).2 c i).c = c ∧
      ((val g (O.C.talk s σ f m0 say u v)).2 c i).ctr = i := fun _ _ _ _ _ _ _ _ _ => by simp [Chain.talk]
  rw [ζ.verify_eq, val_bind, val_bind, Ops.val_recover g hT hS w _ k _ (by simpa only [hc] using ho) rfl fun i => by simp only [hc]]
  have hu : ∀ σ, (val g (O.commit w σ k)).2.2.1.1 = up w (val g (O.commit w σ k)).2.1 := fun σ => by simp [Ops.commit, slopes]
  simp only [val_bind, val_map, hc, decide_eq_true_eq]
  rw [O.C.replay_talk' g hR (fun j => hu _ ▸ (hw _).1 j) (fun l e j => hu _ ▸ (hw _).2 l e j) (wide _ h0)]
  exact ⟨h0, hl⟩
theorem searches {St W K : Type} {U : Outer R St W K} (hU : U.Honest) (hC : U.Carries) (F once t) :
    O.Searches U (ζ.system O F U once t) fun g h => ∀ i, ∀ c ∈ val g (O.C.last h i), ¬ (ζ.takes c ∧ short c) where
  accepts g s w π hw h := by
    obtain ⟨y, hy, h⟩ := (mem_fixed_bind g).1 h
    have hy' : y ∈ (U.wit s w).support := by simpa [sample, fixed] using hy
    obtain ⟨a, c, hm⟩ : ∃ u c, π.later.m1 = y.2.2 u [c] := by
      obtain ⟨sent, k, y, -, rfl⟩ := ζ.mem_prove hT hO h
      simp only [Ops.draft, Chain.talk, val_bind, val_pure]
      exact ⟨_, _, rfl⟩
    show fixed g (if U.fits s π.later.m1 then ζ.verify O (U.st s) π else pure false) = _
    rw [if_pos (hm ▸ hC.1 s w y hy' a c)]
    exact ζ.accepts hT hO hS hR wide (hU s w hw y hy') h
  split := ⟨fun y h => ζ.search O h (O.T.reveal y.1 y.2.1 y.2.2) (List.finRange _),
    fun s w => by simp only [system, Ops.before, prove_draft, bind_assoc, pure_bind], fun y _ =>
    ⟨ζ.noDraw_search hO.chain.last (hT.reveal _ _ _) _, fun g e i c hc ⟨a, b⟩ => by
      have := (hT.some g y.1 y.2.1 y.2.2 c).2 b
      rw [(ζ.val_search _).2 e i (List.mem_finRange i) c hc a] at this; cases this⟩⟩
end Any

theorem portion_le_one {α : Type} [Fintype α] (E : α → Prop) : portion E ≤ 1 :=
  div_le_one_of_le₀ (by rw [← Nat.card_eq_fintype_card]; exact_mod_cast Finite.card_subtype_le _) (by positivity)
theorem mean_not {α : Type} [Fintype α] [Nonempty α] (E : α → Prop) :
    mean (unif α) (fun y => ind (¬ E y)) = .ofReal (1 - portion E) := by
  have := mean_ind_add_not (unif α) E
  rw [mean_unif_ind, Nat.card_eq_fintype_card (α := α)] at this
  rw [ENNReal.ofReal_sub _ (by unfold portion; positivity), ENNReal.ofReal_one]
  exact ENNReal.eq_sub_of_add_eq' ENNReal.one_ne_top ((add_comm _ _).trans this)
variable (R) in
/-- The counter i is not valid at h. -/
def miss (short : S.Chal → Prop) (h : X.D) (i : Fin X.counters) : Run X R Prop :=
  (fun y => ∀ c ∈ y, ¬ (ζ.takes c ∧ short c)) <$> (ζ.chain R).last h i
theorem odds_miss (short : S.Chal → Prop) (h : X.D) (i) :
    odds Pt.law (ζ.miss R short h i) (fun _ => none) = .ofReal (1 - portion (ζ.Valid short)) := by
  rw [← mean_not, mean_unif_prod, odds, miss, mean_lawWith_map]
  cases ζ
  case one k e | joint k e | least k e =>
    refine (mean_lawWith_map ..).trans ?_
    rw [at', lawWith_call, ro_none _ rfl, mean_map]
    refine mean_congr _ fun a _ => .symm ((mean_congr _ fun c _ => ind_congr ?_).trans (mean_const (unif S.Chal) _))
    by_cases ha : a.val < X.num <;> simp [Valid, ha, chal]
  all_goals
    refine (mean_lawWith_call_seq ..).trans ?_
    rw [ro_none _ rfl, mean_map]
    refine mean_congr _ fun a _ => ?_
    dsimp only
    split
    · next ha =>
      rw [mean_lawWith_map, at', lawWith_call, ro_none _ (by simp), mean_map]
      exact mean_congr _ fun c _ => ind_congr (by simp [Valid, ha, chal])
    · next ha => simp [ha, lawWith, Valid]
variable {T : Trees S (Pt.Ans (R := R) (X := X)) X.Salt} {e sa co}
theorem complete_on {C : X.Chain R} (hP : C.Plain) (hQ : C.Quiet (·.digest.isSome)) (d : C.D → X.D) (n : X.counters = C.counters)
    (hd : ∀ h i, C.last h (i.cast n) = (ζ.chain R).last (d h) i)
    {short} (hT : T.Correct short) (qT : ∀ σ a δ, (T.grow σ a δ).Calls (·.digest.isSome) 0) (ok : ζ.Ok R)
    (hS : S.Exact) (hR : R.Graded (S.dm + 1)) {St W K : Type} {U : Outer R St W K} (hU : U.Honest) (hK : U.Carries) (F once t) :
    (ζ.system (hashed T e C sa co) F U once t).Complete Pt.law fun q =>
      (min (q + 1) (Fintype.card X.D) : ℕ) * (1 - portion (ζ.Valid short)) ^ X.counters := by
  intro G RG E B q hB
  have p0 := sub_nonneg.2 (portion_le_one (ζ.Valid short))
  have calls {o : Pt R X → Bool} {h i} (a : o (.grind h i) = false) (b : o (.delta h i) = false) : (ζ.miss R short h i).Calls o 0 :=
    (ζ.quiet_last a b).map
  refine Env.pr_le_ofReal _ (by positivity) ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_pow p0]
  refine (ζ.searches (O := hashed T e C sa co) hT (hashed_plain hP) hS hR (ζ.wide ok hS.inj) hU hK F once t).complete_rom
    Pt.law (own := Pt.digest) (bad := fun h => allOf (ζ.miss R short h) (List.finRange _))
    (fun h => calls_allOf fun i _ => calls (by simp [Pt.digest, Pt.trial]) (by simp [Pt.digest, Pt.trial])) (fun h => ?_)
    (fun h => noDraw_allOf (fun i => noDraw_map _ (ζ.noDraw_last _ _)) _) d
    (fun g h st => (val_allOf ..).2 fun i _ => (val_map ..).mpr (hd h i ▸ st (i.cast n))) (fun s w => (hashed_quiet qT hQ U s w).law) E hB
  rw [odds_allOf _ (fun z => z.trial.map Prod.snd) (fun i => calls (by simp [Pt.trial]) (by simp [Pt.trial])) (List.nodup_finRange _)]
  simp [odds_miss]
theorem complete {short} (hT : T.Correct short) (qT : ∀ σ a δ, (T.grow σ a δ).Calls (·.digest.isSome) 0) (ok : ζ.Ok R)
    (hS : S.Exact) (hR : R.Graded (S.dm + 1)) {St W K : Type} {U : Outer R St W K} (hU : U.Honest) (hK : U.Carries) (F once t) :
    (ζ.system (hashed T e (ζ.chain R) sa co) F U once t).Complete Pt.law fun q =>
      (min (q + 1) (Fintype.card X.D) : ℕ) * (1 - portion (ζ.Valid short)) ^ X.counters :=
  ζ.complete_on ζ.plain_chain ⟨fun _ _ _ _ => .call_zero rfl _, fun _ => .call_zero rfl _, fun _ _ _ _ => .call_zero rfl _,
    fun _ _ => .call_zero rfl _, fun _ _ _ => .call_zero rfl _, fun _ => ζ.quiet_chi rfl, fun _ _ _ => ζ.quiet_third rfl⟩
    id rfl (fun _ _ => rfl) hT qT ok hS hR hU hK F once t
theorem stuck (short op pa) : (ζ.faker (T := T) (e := e) (sa := sa) (co := co) short op pa).stuck =
    (1 - portion (ζ.Valid short)) ^ X.counters := by
  rw [← ENNReal.toReal_ofReal (sub_nonneg.2 (portion_le_one _)), ← ENNReal.toReal_pow, ← mean_not, ← mean_each_all, ← unif_pi, mean_ind]
  have (p : Fin X.counters → Fin X.den × S.Chal) : (ζ.faker (T := T) (e := e) (sa := sa) (co := co) short op pa).found p = none ↔ ∀ i, ¬ ζ.Valid short (p i) := by
    refine (congrArg (· = none) (ζ.found_eq short op pa p)).to_iff.trans ?_
    simp only [Option.map_eq_none_iff, List.find?_eq_none, List.mem_finRange, forall_const, decide_eq_true_eq]
  exact congrArg (fun E : Set (Fin X.counters → Fin X.den × S.Chal) => ((unif _).toOuterMeasure E).toReal) (Set.ext this)
theorem valid (short : S.Chal → Prop) (h : X.num ≤ X.den) :
    portion (ζ.Valid short) = X.num / X.den * portion fun c => ζ.takes c ∧ short c := by
  have d : (0 : ℝ) < X.den := by exact_mod_cast NeZero.pos _
  have c : (0 : ℝ) < Fintype.card S.Chal := by exact_mod_cast Fintype.card_pos
  suffices Nat.card {y // ζ.Valid short y} = X.num * Nat.card {c // ζ.takes c ∧ short c} by
    rw [portion, portion, this, Fintype.card_prod, Fintype.card_fin]; push_cast; field_simp
  have cut (k) (e : Fin X.num ≃ Fin k × S.Chal) (E : S.Chal → Prop) : Nat.card {y : Fin X.den × S.Chal //
      y.1.val < X.num ∧ E ((one k e).chal y)} = X.num * Nat.card {c // E c} := by
    have n : X.num = k * Fintype.card S.Chal := by simpa using Fintype.card_congr e
    refine .trans (Nat.card_congr (β := (Fin k × {c // E c}) × S.Chal) ?_)
      (by rw [Nat.card_prod, Nat.card_prod, Nat.card_fin, mul_right_comm, Nat.card_eq_fintype_card (α := S.Chal), ← n])
    exact ⟨fun y => (((e ⟨y.1.1, y.2.1⟩).1, ⟨(e ⟨y.1.1, y.2.1⟩).2, by simpa [chal, y.2.1] using y.2.2⟩), y.1.2),
      fun y => ⟨((e.symm (y.1.1, y.1.2)).castLE h, y.2), (e.symm _).2, by simpa [chal] using y.1.2.2⟩,
      fun y => by simp, fun y => by simp⟩
  cases ζ
  case one k e => exact cut k e fun c => True ∧ short c
  case joint k e | least k e => exact cut k e fun c => c ≠ 0 ∧ short c
  all_goals
    rw [← min_eq_left h, ← card_below, ← Nat.card_prod]
    exact Nat.card_congr (Equiv.subtypeProdEquivProd (p := fun a : Fin X.den => a.val < X.num) (q := fun c => c ≠ 0 ∧ short c))
end Vrf.Vole.Ending
