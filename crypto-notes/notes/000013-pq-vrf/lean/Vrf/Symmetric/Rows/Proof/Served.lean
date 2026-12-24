import Vrf.Symmetric.Rows.Statement.QuantumServed
import Vrf.Symmetric.Ruled.Proof.Ascon
import Vrf.Vole.Endings.Running
import Vrf.Symmetric.Rows.Proof.EndingRows
/-! # Correctness of the schemes of the quantum theorems -/
noncomputable section
namespace Vrf.Symmetric.Rows
open Classical Vrf.Core Vole Qrom Effort Fintype AsconVrf
open Common hiding beside right
/-- The prover with the key κ for its coins. -/
def keyedProver (L : LeanForm) (Ch : L.X.Chain L.R) (κ : L.z.Key) (x : L.R.St × L.R.Say) (w : Bits L.S.Wit) :
    Run L.X L.R (Option (Proof (leanOps L.G L.z Ch L.sa L.co))) :=
  Option.map (fun π => ⟨π.sent, π.fix, π.garbled, π.opening, π.hidden, π.later⟩) <$> (leanOps L.G L.z Ch L.sa (L.co.rekey κ)).prove x w
variable {G W K : Type} {RG : G → Type} {L : LeanForm} {C : L.X.Chain L.R} (dg : C.D → L.z.D) (n₀ : C.counters = L.z.counters)
theorem none_bad {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)} {T : Trees S (Pt.Ans (R := R) (X := X)) X.Salt} {e} {C : X.Chain R} {sa co}
    (hT : T.Correct fun _ => True) (hC : C.Plain) {d : C.D → X.D} {bad : X.D → Run X R Prop} (nb : ∀ h, NoDraw (bad h))
    (hb : ∀ g h, (∀ i, ∀ c ∈ val g (C.last h i), c = 0 ∨ ¬ True) → val g (bad (d h))) (a : R.Say) (M once k t s w) :
    mean (fixed t (((Vole.hashed T e C sa co).system M (.fixed R a) once k).prove s w)) (fun π => ind (π = none)) ≤
      mean (fixed t ((d ·.2.1) <$> (Vole.hashed T e C sa co).before (.fixed R a) s w >>= bad)) ind := by
  rw [Ops.system_prove, bind_map_left, Math.fixed_seq, Math.fixed_seq, mean_bind, mean_bind]
  refine mean_mono _ fun y _ => ?_
  erw [fixed_eq_val _ (noDraw_map _ (Ops.noDraw_search (hashed_plain hC) (hT.reveal _ _ _) _))]
  rw [fixed_eq_val _ (nb _), mean_pure, mean_pure, val_map]
  exact ind_mono fun u => hb _ _ fun i =>
    Ops.stuck_of_none (O := Vole.hashed T e C sa co) hT (Option.map_eq_none_iff.1 u) _ (List.mem_finRange _)
include dg n₀ in
theorem keyed_aims (hG : L.G.Exact) (gr : L.R.Graded (L.dm + 1)) (hP : C.Plain) (hQ : C.Quiet (·.digest.isSome)) {d : C.D → L.X.D}
    {bad : L.X.D → Run L.X L.R Prop} (nb : ∀ h, NoDraw (bad h))
    (hb : ∀ g h, (∀ i, ∀ c ∈ val g (C.last h i), c = 0 ∨ ¬ True) → val g (bad (d h))) (small : ∀ co, (leanOps L.G L.z C L.sa co).Small)
    (F : Frame RG (Pt.Ans (S := L.S) (R := L.R) (X := L.X)) W K) {rel} (Γ : Nizk.System rel _ (Proof (leanOps L.G L.z C L.sa L.co)) K)
    (st : F.St → L.R.St) (say : F.St → W → L.R.Say) (wit : W → Bits L.S.Wit)
    (hv : ∀ s π, Γ.verify s π = (leanOps L.G L.z C L.sa L.co).verify (st s) π) (gen₀ : Law.Calls Sum.isRight F.keygen 0)
    (read₀ : ∀ pk, Law.Calls Sum.isRight (F.read pk) 0)
    (ho : ∀ g, ∀ y ∈ (fixed g F.keygen).support, ∀ x, let v := val g (F.ownerSt y.1 y.2 x); L.R.Holds (st v.1, say v.1 v.2) (wit v.2)) :
    ∃ aim valid, F.Aims (SK := F.Key × L.z.Key) Γ (do let y ← F.keygen; let κ ← sample (unif L.z.Key); pure (y.1, y.2, κ)) Prod.fst
      (fun k s w => keyedProver L C k.2 (st s, say s w) (wit w)) valid (·.digest.isSome) aim bad (np L.S L.R L.z) := by
  have hT (co) : (leanOps L.G L.z C L.sa co).T.Correct fun _ => True :=
    Vole.leanCorrect _ _ _ _ _ _ _ _ _ _ _ fun _ _ _ _ _ => by split; exacts [noDraw_call _, trivial]
  let U (co a) := (leanOps L.G L.z C L.sa co).system (leanFaker L.G L.z C dg n₀ L.sa co) (.fixed (S := L.S) L.R a) False 0
  have acc (co a) := fixed_accepts (O := leanOps L.G L.z C L.sa co) (hT _) (hashed_plain hP) hG gr a (leanFaker L.G L.z C dg n₀ L.sa co) False 0
  have pr (t κ s a w) : fixed t (keyedProver L C κ (s, a) w) = (fixed t ((U (L.co.rekey κ) a).prove s w)).map
      (Option.map fun π => ⟨π.sent, π.fix, π.garbled, π.opening, π.hidden, π.later⟩) := (Math.fixed_map ..).trans (congrArg _
    ((Prog.Same.sample_pure (w, a) fun y => (leanOps L.G L.z C L.sa (L.co.rekey κ)).prove (s, y.2) y.1).fixed_eq t).symm)
  refine ⟨fun k s w => (d ·.2.1) <$> (leanOps L.G L.z C L.sa (L.co.rekey k.2)).before (.fixed (S := L.S) L.R (say s w)) (st s) (wit w),
    fun y => L.R.Holds (st y.1, say y.1 y.2) (wit y.2), fun s π => hv s π ▸ Ops.noDraw_verify (hT _) (hashed_plain hP) ..,
    lawCalls_bind (a := 0) (b := 0) gen₀ fun _ => fun _ _ => trivial, read₀, fun g y hy x => ?_, fun t k y π h m => ?_, fun t k y => ?_,
    fun k s w => lawCalls_map _ (hashed_quiet (fun _ _ _ => quiet_allD fun _ => quiet_growTree
      (fun _ _ _ => by dsimp only; split <;> first | exact .call_zero rfl _ | trivial) ..) hQ _ _ _).law, fun k s w => ?_⟩
  · obtain ⟨a, ha, h⟩ := (mem_fixed_bind g).1 hy
    obtain ⟨κ, -, h⟩ := (mem_fixed_bind g).1 h
    obtain rfl := (PMF.mem_support_pure_iff ..).1 h
    exact ho g a ha x
  · rw [pr] at m
    obtain ⟨π', m', e⟩ := (PMF.mem_support_map_iff ..).1 m
    obtain ⟨π', rfl, rfl⟩ := Option.map_eq_some_iff.1 e
    rw [hv]; exact (congrArg (val t) (if_pos trivial)).symm.trans ((acc _ _).2 t _ _ π' h m')
  · rw [pr, mean_map]
    exact (mean_mono _ fun _ _ => ind_mono Option.map_eq_none_iff.1).trans (none_bad (hT L.co) hP nb hb _ ..)
  · have : Law.Calls Qrom.all (keyedProver L C k.2 (st s, say s w) (wit w)) (np L.S L.R L.z) :=
      lawCalls_map _ (lawCalls_mono ((small _).prove ..).law (n₀ ▸ le_np ..))
    exact via_self (keyedProver L C k.2 (st s, say s w) (wit w)) ▸ Nizk.calls_via_one (fun _ => Hop.calls_one _) this
theorem known_missed (hC : C.Known) : ∃ d : C.D → L.X.D, ∀ g h, (∀ i, ∀ c ∈ val g (C.last h i), c = 0 ∨ ¬ True) →
    val g (missed (S := L.S) (X := L.X) L.R (d h)) := by
  obtain ⟨d, n, hd⟩ := hC.facts.2.2
  exact ⟨d, fun g h u => (val_allOf ..).2 fun i _ => by rw [miss, val_map]; exact hd _ i ▸ u _⟩
theorem rare_ending {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)} (ζ : Ending X) : Rare Pt.law Pt.digest
    (fun h => allOf (ζ.miss R (fun _ => True) h) (List.finRange _)) ((1 - portion (ζ.Valid fun _ => True)) ^ X.counters) := by
  have p0 := sub_nonneg.2 (Ending.portion_le_one (ζ.Valid fun _ => True))
  have calls {o : Pt R X → Bool} {h i} (a : o (.grind h i) = false) (b : o (.delta h i) = false) : (ζ.miss R (fun _ => True) h i).Calls o 0 :=
    (ζ.quiet_last a b).map
  refine ⟨(rare_missed (R := R)).fin, fun h => calls_allOf fun i _ => calls (by simp [Pt.digest, Pt.trial]) (by simp [Pt.digest, Pt.trial]),
    fun h => noDraw_allOf (fun i => noDraw_map _ (ζ.noDraw_last _ _)) _, pow_nonneg p0 _, fun h => ?_⟩
  rw [odds_allOf _ (fun z => z.trial.map Prod.snd) (fun i => calls (by simp [Pt.trial]) (by simp [Pt.trial])) (List.nodup_finRange _),
    ENNReal.ofReal_pow p0]
  simp [Ending.odds_miss]
theorem small_ended (μ : Ending L.X) (e co) : (leanOps L.G L.z (μ.running (S := L.S) L.R e) L.sa co).Small :=
  Ending.small_running (S := L.S) (R := L.R) μ e (LeanForm.small { L with co })
theorem endedCorrect : EndedCorrect := fun G RG _ E t R Γ C d c z co sa μ e y₀ hE hx ho hG nz => by
  have nt (c) (k : μ.takes c) : c ≠ 0 := by cases μ <;> first | exact k | exact (nz rfl).elim
  intro L D
  let _ (x) : Fintype (Pt.Ans (S := L.S) (R := L.R) (X := L.X) x) := inferInstance
  have : ∀ x, Nonempty (Pt.Ans (S := L.S) (R := L.R) (X := L.X) x) := fun x => ⟨(Pt.law (S := L.S) x).support_nonempty.some⟩
  have r := rare_ending (S := L.S) (R := L.R) (X := L.X) μ
  obtain ⟨_, _, a⟩ := keyed_aims (L := L) (C := μ.running (S := L.S) L.R e) e rfl hG (C.graded hx.graded) (μ.plain_running e) (μ.quiet_running e)
    (d := e) r.plain (fun g h u => (val_allOf ..).2 fun i _ => (val_map ..).mpr fun c m k => (u i c m).elim (nt _ k.1) fun n => n trivial)
    (small_ended μ e) (R.frame _) D.Γ id (fun _ _ => ((), fun _ _ => ())) id
    (fun _ _ => if_pos trivial) (calls_left_right _) (fun _ => calls_left_right _)
    fun g y hy x => (R.frame _).rel_owned _ ((R.framed _ Γ _ _ 4 C hx ho _).2.2 L.ops L.faker False 0).1 g hy x
  rw [rom_eq, show D.M.stuck = _ from (endRunStuck.1 L μ e).trans (endStuck.1 L μ)]
  exact a.served hE _ r rfl
theorem toldCorrect : ToldCorrect := fun G RG _ E t R Γ C d c z co sa y₀ hE hx ho hG => by
  intro L W
  let _ (x) : Fintype (Pt.Ans (S := L.S) (R := L.R) (X := L.X) x) := inferInstance
  have : ∀ x, Nonempty (Pt.Ans (S := L.S) (R := L.R) (X := L.X) x) := fun x => ⟨(Pt.law (S := L.S) x).support_nonempty.some⟩
  have a (H : L.X.Chain L.R) dg n₀ (k : H.Known) (sm : ∀ co, (leanOps L.G L.z H L.sa co).Small) :=
    keyed_aims (L := L) dg n₀ hG (C.graded hx.graded) k.facts.1 k.facts.2.1 rare_missed.plain (known_missed k).choose_spec sm (R.frame _)
    (R.told Γ C d c z co sa H dg n₀ y₀).Γ id (fun _ _ => ((), fun _ _ => ())) id (fun _ _ => if_pos trivial) (calls_left_right _)
    (fun _ => calls_left_right _) fun g y hy x => (R.frame _).rel_owned _ ((R.framed _ Γ _ _ 4 C hx ho _).2.2 L.ops L.faker False 0).1 g hy x
  rw [show W = beside (beside E (.random Pt.law)) (.random fun _ => unif Cipher.Dg) from congrArg (beside · _) (rom_eq ..)]
  refine ⟨fun e => ?_, ?_⟩
  · obtain ⟨_, _, a⟩ := a _ e rfl (.inr ⟨e, rfl⟩) fun co => small_run (R.form Γ C d c z co sa) e
    exact a.served hE _ rare_missed rfl
  · obtain ⟨_, _, a⟩ := a _ id rfl (.inl rfl) fun co => (R.form Γ C d c z co sa).small
    exact ⟨a.served hE _ rare_missed rfl, a.correct hE _ rare_missed⟩
end Vrf.Symmetric.Rows
