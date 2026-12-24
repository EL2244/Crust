import Vrf.Symmetric.Ruled.Proof.Gaps
import Vrf.Symmetric.AnyKey.Proof.Ascon
import Vrf.Symmetric.Quantum.Proof.Ascon
/-! # The Ascon VRF under the rules for quantum queries is unique and correct -/
noncomputable section
namespace Vrf.Symmetric
open Classical Vrf.Core Vole Qrom Fintype Effort
open Common hiding beside right
section Hashed
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)}
/-- All counters fail at h. -/
def missed (R : Rel S.K S.Wit S.Pad) (h : X.D) : Run X R Prop := allOf (miss R (X := X) (fun _ => True) h) (List.finRange _)
theorem rare_missed : Rare Pt.law Pt.digest (missed (X := X) R)
    ((1 - (min X.num X.den : ℕ) / X.den * (Nat.card {c : S.Chal // c ≠ 0 ∧ True} / Nat.card S.Chal)) ^ X.counters) := by
  have p0 := invalid_nonneg (X := X) fun _ => True
  refine ⟨fun h => (((Set.finite_range (Pt.grind h)).union (Set.finite_range (Pt.delta h))).subset fun z hz => ?_).to_subtype, fun h => calls_allOf fun i _ =>
    calls_miss (by simp [Pt.digest, Pt.trial]) (by simp [Pt.digest, Pt.trial]), fun h => noDraw_allOf (fun i => noDraw_map _ (noDraw_lastCall _ _)) _,
    pow_nonneg p0 _, fun h => ?_⟩
  · cases z <;> cases hz
    exacts [.inl ⟨_, rfl⟩, .inr ⟨_, rfl⟩]
  · rw [missed, odds_allOf _ (fun z => z.trial.map Prod.snd) (fun i => calls_miss (by simp [Pt.trial]) (by simp [Pt.trial])) (List.nodup_finRange _),
      ENNReal.ofReal_pow p0]
    simp only [odds_miss, List.map_const', List.prod_replicate, List.length_finRange, le_rfl]
variable {T : Trees S (Pt.Ans (R := R) (X := X)) X.Salt} {e} {C : X.Chain R} {sa co} (hT : T.Correct fun _ => True) (hC : C.Plain)
  {d : C.D → X.D} {n : X.counters = C.counters} (hd : ∀ h i, C.last h (i.cast n) = lastCall (d h) i) (a : R.Say)
include hT hC hd in
theorem none_le (M once k t s w) : mean (fixed t (((hashed T e C sa co).system M (.fixed R a) once k).prove s w)) (fun π => ind (π = none)) ≤
    mean (fixed t ((d ·.2.1) <$> (hashed T e C sa co).before (.fixed R a) s w >>= missed R)) ind := by
  rw [Ops.system_prove, bind_map_left, Math.fixed_seq, Math.fixed_seq, mean_bind, mean_bind]
  refine mean_mono _ fun y _ => ?_
  erw [fixed_eq_val _ (noDraw_map _ (Ops.noDraw_search (hashed_plain hC) (hT.reveal _ _ _) _))]
  rw [ fixed_eq_val _ (rare_missed.plain _), mean_pure, mean_pure, val_map]
  refine ind_mono fun u => (val_allOf ..).2 fun i _ => ?_
  rw [miss, val_map]
  exact hd _ i ▸ Ops.stuck_of_none (O := hashed T e C sa co) hT (Option.map_eq_none_iff.1 u) _ (List.mem_finRange _)
end Hashed

theorem Frame.anyKey_owned {G Z W P K SK Y : Type} {RG : G → Type} {V : Z → Type} {F : Frame RG V W K} {rel rel' : F.St → W → Prop}
    {Γ : Nizk.System rel V P K} (Γ' : Nizk.System rel' V P K) {gen key prove} (h : Γ.verify = Γ'.verify) {E μ b}
    (a : AnyKey (F.scheme Γ' Y).toVerifier E (F.truth.hashed Y) μ b) :
    AnyKey ((F.owned Γ SK gen key prove).hashed Y).toVerifier E (F.truth.hashed Y) μ b := by
  cases Γ; cases Γ'; cases h; exact a
namespace AsconVrf
theorem ruledCases : RuledCases := fun _ _ _ _ _ => ⟨rfl, fun _ => rfl⟩
section
variable {In : Type} {G : Gadget} {c b : ℕ} {s : Sizes} {co : Coins s.Key s.Sent} {sa : Salting (St In) s.Sent s.Salt}
  (hP : (form In G c s co sa).toForm.Page b) (hG : (form In G c s co sa).toForm.Ground b) (hy : ∃ y ∈ Count.sets, (form In G c s co sa).Shaped y)
include hP hG hy
theorem digests_anyKey (hs : s.binds ∨ sa.Room (2 ^ 256)) : let F := form In G c s co sa
    AnyKey ((hashFrame In _).scheme (F.system (.fixed (S := F.S) F.R ((), fun _ _ => ()))) Cipher.Dg).toVerifier (withOuter In (hashWorld In G c s))
      ((hashFrame In _).truth.hashed _) (unif Cipher.Dg) (hashedErr (nv F.S F.R) true) := by
  intro F
  obtain ⟨flat, gr, bo, -⟩ := constraints In G.K
  have sound := lean_sound F hP hG hy (card_fin _) gr flat bo ((), fun _ _ => ()) (tabled_keys (In := In) direct) hs
  refine anyKey_hashed In _ (framed In _ _ _ _ direct (·.elim) (·.elim) (fun _ => trivial) (fun _ => trivial) G (Bits (Fin c)) _).1
    (fun _ _ => brief_verify F.small ..) (fun e => ?_) (fun e B u => sound e _ (told_free _ u)) (s := leanErr (nv F.S F.R)) fun e m => le_of_eq ?_
  · cases e
    exacts [boundTwo_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)), add_nonneg (div_nonneg (work_nonneg _) (pow_nonneg zero_le_two _))
      (chainBound_nonneg (work_nonneg _) (pow_nonneg zero_le_two _))]
  · cases e <;> simp only [hashedErr, leanErr, add, Effort.work, add_mul, one_mul, add_assoc, Nat.cast_add]
theorem running_anyKey (e M once) : let F := form In G c s co sa
    AnyKey ((hashFrame In _).scheme ((F.running e).system M (.fixed (S := F.S) F.R ((), fun _ _ => ())) once 0) Cipher.Dg).toVerifier
      (withOuter In (hashWorld In G c s)) ((hashFrame In _).truth.hashed _) (unif Cipher.Dg) (hashedErr (nv F.S F.R) false) := by
  intro F
  obtain ⟨flat, gr, bo, -⟩ := constraints In G.K
  refine anyKey_hashed In _ (framed In _ _ _ _ direct (·.elim) (·.elim) (fun _ => trivial) (fun _ => trivial) G (Bits (Fin c)) _).1
    (fun _ _ => brief_verify (small_run F e) ..) (s := fun e => e.work (2 * nv F.S F.R) / 2 ^ 128)
    (fun _ => div_nonneg (work_nonneg _) (by positivity)) (fun e' B u => running_sound F hP hG hy (card_fin _) gr flat bo _
      (tabled_keys direct) e _ _ _ e' _ (told_free _ u)) fun e m => le_of_eq ?_
  cases e <;> simp only [hashedErr, add, Effort.work, add_mul, add_assoc, Nat.cast_add]
end
theorem ruledAnyKey : RuledAnyKey := fun In G c b s co sa hP hG hy =>
  ⟨fun hs => ⟨Frame.anyKey_owned _ (by rfl) (digests_anyKey hP hG hy hs), Frame.anyKey_owned _ (by rfl) (digests_anyKey hP hG hy hs)⟩, fun e =>
    have := running_anyKey hP hG hy e (leanFaker G s (running (S := (form In G c s co sa).S) _ _ e) e rfl sa co) False
    ⟨Frame.anyKey_owned _ (by rfl) this, Frame.anyKey_owned _ (by rfl) this⟩⟩
section
variable {In : Type} {G : Gadget} {c : ℕ} {z : Sizes} {co : Coins z.Key z.Sent} {sa : Salting (St In) z.Sent z.Salt}
  {C : (form In G c z co sa).X.Chain (rel In G.K)} {dg : C.D → z.D} {n₀ : C.counters = z.counters} (hG : G.Exact) (hC : C.Known)
  (small : ∀ co, (leanOps G z C sa co).Small) {d : C.D → z.D} {n : z.counters = C.counters}
  (hd : ∀ h i, C.last h (i.cast n) = lastCall (X := (form In G c z co sa).X) (d h) i)
abbrev say : (rel In G.K).Say := ((), fun _ _ => ())
/-- The proof with the coins co', under the relation that allows every offset. -/
abbrev under (co' : Coins z.Key z.Sent) :=
  (leanOps G z C sa co').system (leanFaker G z C dg n₀ sa co') (.fixed (S := (form In G c z co sa).S) _ say) False 0
include hG hC small hd in
theorem aims {rel'} (Γ : Nizk.System rel' (Hashes In G c z co sa) (Proof (leanOps G z C sa co)) (Bits (Fin 128))) {SK : Type} {gen key prove}
    (coins : SK → Coins z.Key z.Sent) (hv : ∀ s π, Γ.verify s π = (leanOps G z C sa co).verify s π) (gen₀ : Law.Calls Sum.isRight gen 0)
    (keys : ∀ g, ∀ y ∈ (fixed g gen).support, (y.1, key y.2) ∈ (fixed g (hashFrame In _).keygen).support)
    (pr : ∀ t k s w, fixed t (prove k s w) = (fixed t ((under (dg := dg) (n₀ := n₀) (coins k)).prove s w)).map
      (Option.map fun π => ⟨π.sent, π.fix, π.garbled, π.opening, π.hidden, π.later⟩))
    (calls : ∀ k s w, Law.Calls Qrom.all (prove k s w) (np (form In G c z co sa).S (rel In G.K) z)) :
    (hashFrame In (Hashes In G c z co sa)).Aims Γ gen key prove (fun y => (rel In G.K).Holds (y.1, say) y.2) (·.digest.isSome)
      (fun k s w => (d ·.2.1) <$> (leanOps G z C sa (coins k)).before (.fixed (S := (form In G c z co sa).S) _ say) s w) (missed (X := (form In G c z co sa).X) (rel In G.K))
      (np (form In G c z co sa).S (rel In G.K) z) := by
  have gr := (constraints In G.K).2.1
  have hT (co) : (leanOps G z C sa co).T.Correct fun _ => True :=
    leanCorrect _ _ _ _ _ _ _ _ _ _ _ fun _ _ _ _ _ => by split; exacts [noDraw_call _, trivial]
  have acc (co') := fixed_accepts (O := leanOps G z C sa co') (hT _) (hashed_plain hC.facts.1) hG gr say (leanFaker G z C dg n₀ sa co') False 0
  refine ⟨fun s π => hv s π ▸ Ops.noDraw_verify (hT _) (hashed_plain hC.facts.1) .., gen₀, fun pk => calls_left_right (read₀ In pk),
    fun g y hy x => (hashFrame In _).rel_owned (under (dg := dg) (n₀ := n₀) co) ((framed In _ _ _ _ direct _ _ _ _ G (Bits (Fin c)) _).2.2 _ _ _ _).1 g (keys g y hy) x,
    fun t k y π h m => ?_, fun t k y => ?_, fun k s w => lawCalls_map _ (hashed_quiet (fun _ _ _ => quiet_allD fun _ => quiet_growTree
      (fun _ _ _ => by dsimp only; split <;> first | exact .call_zero rfl _ | trivial) ..) hC.facts.2.1 _ s w).law, fun k s w => ?_⟩
  · erw [pr] at m
    obtain ⟨π', m', e⟩ := (PMF.mem_support_map_iff ..).1 m
    obtain ⟨π', rfl, rfl⟩ := Option.map_eq_some_iff.1 e
    erw [hv]; exact (congrArg (val t) (if_pos trivial)).symm.trans ((acc _).2 t _ _ π' h m')
  · erw [pr, mean_map]
    exact (mean_mono _ fun _ _ => ind_mono Option.map_eq_none_iff.1).trans (none_le (hT co) hC.facts.1 hd say ..)
  · exact via_self (prove k s w) ▸ Nizk.calls_via_one (fun _ => Hop.calls_one _) (calls k s w)
include hG hC small in
theorem both_aims : ∃ aim aim' valid, let D := withKey In G c z co sa C dg n₀; let D' := noKey In G c z co sa C dg n₀
    let w := np (form In G c z co sa).S (rel In G.K) z
    D.F.Aims D.Γ D.gen D.key D.prove valid (·.digest.isSome) aim (missed (X := (form In G c z co sa).X) (rel In G.K)) w ∧
    D'.F.Aims D'.Γ D'.gen D'.key D'.prove valid (·.digest.isSome) aim' (missed (X := (form In G c z co sa).X) (rel In G.K)) w := by
  obtain ⟨d, n, hd⟩ := hC.facts.2.2
  have free := ((forms In G c z co sa C dg n₀).1).apart.1
  have calls (co s w) : Law.Calls Qrom.all ((leanOps G z C sa co).prove (s, say) w) (np (form In G c z co sa).S (rel In G.K) z) :=
    lawCalls_mono ((small co).prove ..).law (n ▸ le_np ..)
  refine ⟨_, _, _, aims (dg := dg) (n₀ := n₀) hG hC small hd _ (fun k => co.rekey k.2) (fun _ _ => if_pos trivial)
    (lawCalls_bind (a := 0) (b := 0) free fun _ => fun _ _ => trivial) (fun g y hy => ?_) (fun t k s w => ?_) fun k s w => lawCalls_map _ (calls ..),
    aims (dg := dg) (n₀ := n₀) hG hC small hd _ (fun _ => co) (fun _ _ => if_pos trivial) free (fun _ _ => id) (fun t k s w => ?_) fun k s w => fun _ m => ?_⟩
  · obtain ⟨a, ha, h⟩ := (mem_fixed_bind g).1 hy
    obtain ⟨κ, -, h⟩ := (mem_fixed_bind g).1 h
    obtain rfl := (PMF.mem_support_pure_iff ..).1 h
    exact ha
  · exact (Math.fixed_map ..).trans (congrArg _ ((Prog.Same.sample_pure (w, say) fun y => (leanOps G z C sa (co.rekey k.2)).prove (s, y.2) y.1).fixed_eq t).symm)
  · exact (PMF.map_id _).symm.trans (congrArg (PMF.map · _) Option.map_id.symm)
  · obtain rfl := (PMF.mem_support_pure_iff ..).1 m
    exact calls ..
end
theorem ruledCorrect : RuledCorrect := fun In G c z co sa hG => by
  intro L E b
  have hE := tabled_keys (In := In) direct
  have e : E = beside (beside (.random (law direct In)) (.random Pt.law)) (.random fun _ => unif Cipher.Dg) := congrArg (beside · _) (rom_eq ..)
  have : ∀ g, Nonempty (Ans direct In g) := fun g => ⟨(law direct In g).support_nonempty.some⟩
  let _ (x) : Fintype (Hashes In G c z co sa x) := inferInstanceAs (Fintype (Pt.Ans x))
  rw [e]
  refine ⟨?_, fun s => ?_⟩
  · obtain ⟨_, _, _, a, a'⟩ := both_aims (co := co) (dg := id) (n₀ := rfl) hG (.inl rfl) fun co => (form In G c z co sa).small
    exact ⟨⟨a.served hE _ rare_missed rfl, a.correct hE _ rare_missed⟩, a'.served hE _ rare_missed rfl, a'.correct hE _ rare_missed⟩
  · obtain ⟨_, _, _, a, a'⟩ := both_aims (co := co) (dg := s) (n₀ := rfl) hG (.inr ⟨s, rfl⟩) fun co => small_run (form In G c z co sa) s
    exact ⟨a.served hE _ rare_missed rfl, a'.served hE _ rare_missed rfl⟩
end AsconVrf
end Vrf.Symmetric
