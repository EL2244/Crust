import Vrf.Vole.Statement.Complete
import Vrf.Vole.Proof.CompleteAlg
/-! # Honest proofs are accepted -/
noncomputable section
namespace Vrf.Vole
open Classical Common Finset Gadget Shape
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {Z Salt F : Type} {V : Z → Type} (g : (z : Z) → V z)

/-! ## The further rounds -/
namespace Chain
variable (C : Chain R V Salt F)
theorem rounds_drop (k : ℕ) (a : Fin k → List R.Ch → R.Msg) (h l) :
    (val g (C.rounds k a h l)).2.length = k + l.length ∧ (val g (C.rounds k a h l)).2.drop k = l := by
  induction k generalizing h l with
  | zero => simp [rounds]
  | succ k ih =>
    simp only [rounds, val_bind]
    obtain ⟨e, e'⟩ := ih (fun r => a r.succ) _ (_ :: l)
    exact ⟨by rw [e, List.length_cons]; omega, by rw [← List.tail_drop, e', List.tail_cons]⟩
theorem rounds_said (k : ℕ) (say : List R.Ch → R.Msg) (h l) (hl : l = R.said say (l.map Prod.fst)) :
    (val g (C.rounds k (fun _ => say) h l)).2 = R.said say ((val g (C.rounds k (fun _ => say) h l)).2.map Prod.fst) := by
  induction k generalizing h l with
  | zero => exact hl
  | succ k ih => simp only [rounds, val_bind]; exact ih _ _ (by rw [List.map_cons, Rel.said, ← hl])
/-- The verifier, who reads the messages from the proof, meets the prover's challenges. -/
theorem rounds_replay (k : ℕ) (say : List R.Ch → R.Msg) (h l) (m : Fin k → R.Msg)
    (hm : ∀ r, m r = say (((val g (C.rounds k (fun _ => say) h l)).2.map Prod.fst).drop (k - 1 - r))) :
    val g (C.rounds k (fun r _ => m r) h l) = val g (C.rounds k (fun _ => say) h l) := by
  induction k generalizing h l with
  | zero => rfl
  | succ k ih =>
    simp only [rounds, val_bind] at hm ⊢
    have : m 0 = say (val g (C.ask k h) :: l.map Prod.fst) := by
      rw [hm, ← List.map_drop, Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero, (C.rounds_drop g ..).2, List.map_cons]
    rw [this]
    exact ih _ _ _ fun r => by rw [hm, Fin.val_succ]; congr 2; omega
/-- The prover from the first message to the last digest, with the messages that a challenge and a counter complete. -/
def talk (s : R.St) (σ : Salt) (f : F) (m0 : R.M0) (say : List R.Ch → R.Msg) (u v : S.Tags) :
    Prog Z V (C.D × (S.Chal → Fin C.counters → C.Later)) := do
  let h ← C.first s σ f m0
  let M ← C.one h
  let α := R.lines M.1 u fun k => along (R.quad s m0 k) u.1 v.1 1
  let h ← C.second h α (R.lines M.1 v fun k => along (R.quad s m0 k) u.1 v.1 2) (say [M.2])
  let l ← C.rounds R.more (fun _ => say) h [(M.2, say [M.2])]
  let χ ← C.chi l.1
  let A := Rel.coeffA (R.batch s m0 l.2 χ) u v
  let h ← C.third l.1 (fun k => A (k + 1)) (A 0)
  pure (h, fun c i => ⟨m0, α, say [M.2], fun r => say ((l.2.map Prod.fst).drop (R.more - 1 - r)), fun k => A (k + 1), c, i⟩)
theorem replay_talk' (hR : R.Graded (S.dm + 1)) {s σ f m0 say} {u v : S.Tags} (hq : ∀ k, R.quad s m0 k u.1 = 0)
    (hh : ∀ l : List R.Ch, l.length = R.more + 1 → ∀ k, R.high s m0 (R.said say l) k u.1 = 0) {c} (hc : S.Wide c) (i) :
    val g (C.replay s σ f (v + S.lift c • u) ((val g (C.talk s σ f m0 say u v)).2 c i)) = (val g (C.talk s σ f m0 say u v)).1 := by
  simp only [replay, talk, val_bind, val_pure]
  rw [beta_honest' R (hR.quad s m0) _ u v hq hc.two]
  generalize val g (C.one _) = M
  generalize val g (C.second ..) = h
  rw [C.rounds_replay g _ say _ _ _ fun _ => rfl]
  have e := C.rounds_said g R.more say h [(M.2, say [M.2])] rfl
  have e' := (C.rounds_drop g R.more (fun _ => say) h [(M.2, say [M.2])]).1
  generalize val g (C.rounds ..) = l at *
  rw [const_honest' (φ := R.batch s m0 l.2 _) (lineDeg_sum (hR.high s m0 l.2) _) u v _ hc.high]
  rw [e]; simp [Rel.batch, hh (l.2.map Prod.fst) (by simpa using e')]
theorem replay_talk (hR : R.Graded (S.dm + 1)) {s σ f m0 say} {u v : S.Tags} (hq : ∀ k, R.quad s m0 k u.1 = 0)
    (hh : ∀ l : List R.Ch, l.length = R.more + 1 → ∀ k, R.high s m0 (R.said say l) k u.1 = 0) {c} (hc : S.lift c ≠ 0) (i) :
    val g (C.replay s σ f (v + S.lift c • u) ((val g (C.talk s σ f m0 say u v)).2 c i)) = (val g (C.talk s σ f m0 say u v)).1 :=
  C.replay_talk' g hR hq hh (.inl hc) i
variable {C} (hC : C.Plain)
include hC
theorem noDraw_rounds (k : ℕ) (a : Fin k → List R.Ch → R.Msg) (h l) : NoDraw (C.rounds k a h l) := by
  induction k generalizing h l with
  | zero => trivial
  | succ k ih => exact noDraw_bind (hC.ask ..) fun _ => noDraw_bind (hC.next ..) fun _ => ih ..
theorem noDraw_replay (s σ f q π) : NoDraw (C.replay s σ f q π) :=
  noDraw_bind (hC.first ..) fun _ => noDraw_bind (hC.one _) fun _ => noDraw_bind (hC.second ..) fun _ =>
    noDraw_bind (noDraw_rounds hC ..) fun _ => noDraw_bind (hC.chi _) fun _ => hC.third ..
theorem noDraw_talk (s σ f m0 say u v) : NoDraw (C.talk s σ f m0 say u v) :=
  noDraw_bind (hC.first ..) fun _ => noDraw_bind (hC.one _) fun _ => noDraw_bind (hC.second ..) fun _ =>
  noDraw_bind (noDraw_rounds hC ..) fun _ => noDraw_bind (hC.chi _) fun _ => noDraw_bind (hC.third ..) fun _ => trivial
theorem noDraw_accepts (s σ f q π) : NoDraw (C.accepts s σ f q π) :=
  noDraw_bind (noDraw_replay hC ..) fun _ => noDraw_bind (hC.last ..) fun _ => trivial
end Chain

theorem recover_honest (hS : S.Exact) {s seeds : S.Leaves S.Seed} {t t' : S.Tapes} {w : Bits S.Wit} {k : S.Mask → Bits S.Spare}
    {c : S.Chal} (hsum : ∀ i, S.lead i → ∑ j, S.head (seeds i j) = w ∘ .inl) (H : S.Leaves S.Com → S.E → Bits S.Label → Bits S.Mask)
    (h : ∀ i j, j ≠ part c i → s i j = seeds i j ∧ t' i j = t i j) (h' : ∀ i, (t' i (part c i)).1 = (t i (part c i)).1) :
    let coms : S.Leaves S.Com := fun i j => (t i j).1
    let garbled := fun e m => H coms e (label (rows seeds t 0) e) m + H coms e (label (rows seeds t 0) e + S.cut w) m +
      S.f e (masks seeds t k m)
    (((fun i j => (t' i j).1, fixes seeds t w k, garbled), tags (corrected (rows s t' c) (fixes seeds t w k) c) fun e =>
      H (fun i j => (t' i j).1) e (label (corrected (rows s t' c) (fixes seeds t w k) c) e) + form e c • garbled e) : S.First × S.Tags) =
    ((coms, fixes seeds t w k, garbled), (tags (rows seeds t 0) fun e => H coms e (label (rows seeds t 0) e)) +
      S.lift c • slopes seeds t w k) := by
  intro coms garbled
  have e1 : (fun i j => (t' i j).1) = coms := by
    funext i j
    by_cases e : j = part c i
    · rw [e, h']
    · rw [(h i j e).2]
  rw [e1, rows_congr h, ← tags_honest t k hsum c hS]
  congr 2
  funext e m
  rw [label_honest t k hsum]
  rcases F2_cases (form e c) with h | h <;> simp only [garbled, h, zero_smul, add_zero, mul_zero, one_smul, mul_one, Pi.add_apply, Pi.zero_apply]
  rw [add_comm (H _ _ (label _ _) m) (H _ _ (_ + _) m), add_assoc, ← add_assoc, add_self2, zero_add]

namespace Ops
variable (O : Ops R Z V)
/-- The first message, the pads, the slopes and the intercepts. -/
def commit (w : Bits S.Wit) (σ : O.Salt) (k : O.T.Tops × (S.Mask → Bits S.Spare)) :
    Prog Z V (S.First × (S.Pad → S.K) × S.Tags × S.Tags) := do
  let seeds ← O.T.grow σ k.1 (w ∘ .inl)
  let t : S.Tapes := (fun t i j => t ⟨i, j⟩) <| ← allD fun x : Σ i, Idx (S.n i) => O.leaf σ x.1 x.2 (seeds x.1 x.2)
  let r := rows seeds t 0
  let coms := fun i j => (t i j).1
  let z ← all fun e => O.hash σ coms e (label r e)
  let z' ← all fun e => O.hash σ coms e (label r e + S.cut w)
  pure ((coms, fixes seeds t w k.2, fun e m => z e m + z' e m + S.f e (masks seeds t k.2 m)),
    fun a => masks seeds t k.2 (.inr a), slopes seeds t w k.2, tags r z)
/-- The prover from its coins to the last digest, with the proof that a counter, a challenge and an opening complete. -/
def draft (x : R.St × R.Say) (w : Bits S.Wit) (sent : O.Sent) (σ : O.Salt) (k : O.T.Tops × (S.Mask → Bits S.Spare)) :
    Prog Z V (O.C.D × (Fin O.C.counters × S.Chal × O.T.Open → Proof O)) := do
  let a ← O.commit w σ k
  let b ← O.C.talk x.1 σ a.1 x.2.1 (x.2.2 a.2.1) a.2.2.1 a.2.2.2
  pure (b.1, fun y => ⟨sent, a.1.2.1, a.1.2.2, y.2.2, fun i => a.1.1 i (part y.2.1 i), b.2 y.2.1 y.1⟩)
theorem prove_eq (x : R.St × R.Say) (w : Bits S.Wit) : O.prove x w = (do
    let sent ← O.nonce
    let σ ← O.salt x.1 sent
    let k ← O.coins x.1 σ w
    let y ← O.draft x w sent σ k
    Option.map y.2 <$> O.search y.1 (O.T.reveal σ k.1 (w ∘ .inl)) (List.finRange _)) := by
  simp only [prove, draft, commit, Chain.talk, bind_assoc, pure_bind, ← bind_pure_comp]
  iterate 13 refine bind_congr fun _ => ?_
  refine bind_congr fun y => ?_
  rcases y with _ | ⟨i, c, o⟩ <;> rfl
theorem val_search {h reveal} {l : List (Fin O.C.counters)} {y} (e : val g (O.search h reveal l) = some y) :
    val g (O.C.last h y.1) = some y.2.1 ∧ y.2.1 ≠ 0 ∧ val g (reveal y.2.1) = some y.2.2 := by
  induction l with
  | nil => cases e
  | cons i l ih =>
    rw [search, val_bind] at e
    split at e
    · next c hc =>
      split at e
      · exact ih e
      · next h0 =>
        rw [val_bind] at e
        split at e
        · next o ho => cases e; exact ⟨hc, h0, ho⟩
        · exact ih e
    · exact ih e
variable {O} {short : S.Chal → Prop} (hT : O.T.Correct short) (hO : O.Plain)
include hO
theorem noDraw_search {h reveal} (hr : ∀ c, NoDraw (reveal c)) (l : List (Fin O.C.counters)) : NoDraw (O.search h reveal l) := by
  induction l with
  | nil => trivial
  | cons i l ih =>
    refine noDraw_bind (hO.chain.last ..) fun c => ?_
    split
    · exact noDraw_ite ih (noDraw_bind (hr _) fun o => by split <;> trivial)
    · exact ih
include hT
theorem noDraw_draft (x w sent σ k) : NoDraw (O.draft x w sent σ k) :=
  noDraw_bind (noDraw_bind (hT.grow ..) fun _ => noDraw_bind (noDraw_allD fun _ => hO.leaf ..) fun _ =>
    noDraw_bind (noDraw_all fun _ => hO.hash ..) fun _ => noDraw_bind (noDraw_all fun _ => hO.hash ..) fun _ => trivial) fun _ =>
  noDraw_bind (Chain.noDraw_talk hO.chain ..) fun _ => trivial
theorem noDraw_recover (σ π) : NoDraw (O.recover σ π) := by
  refine noDraw_bind (hT.regrow ..) fun s => ?_
  split
  · exact noDraw_bind (noDraw_allD fun _ => noDraw_ite trivial (hO.leaf ..)) fun _ =>
      noDraw_bind (noDraw_all fun _ => hO.hash ..) fun _ => trivial
  · trivial
theorem noDraw_verify (s π) : NoDraw (O.verify s π) := by
  refine noDraw_bind (hO.salt ..) fun σ => noDraw_bind (noDraw_recover hT hO ..) fun y => ?_
  split
  · exact Chain.noDraw_accepts hO.chain ..
  · trivial
omit hO
/-- An honest opening gives the verifier the first message, and tags on the prover's lines. -/
theorem val_recover (hS : S.Exact) (w σ k) (π : Proof O) (ho : val g (O.T.reveal σ k.1 (w ∘ .inl) π.later.c) = some π.opening)
    (e : (π.fix, π.garbled) = (val g (O.commit w σ k)).1.2) (e' : ∀ i, π.hidden i = (val g (O.commit w σ k)).1.1 i (part π.later.c i)) :
    val g (O.recover σ π) = some ((val g (O.commit w σ k)).1,
      (val g (O.commit w σ k)).2.2.2 + S.lift π.later.c • (val g (O.commit w σ k)).2.2.1) := by
  obtain ⟨s, hs, agree⟩ := hT.opens g _ _ _ _ _ ho
  simp only [commit, val_bind, val_pure, val_all, val_allD, Prod.mk.injEq] at e e' ⊢
  simp only [recover, val_bind, Option.mem_def.1 hs, val_pure, val_all, val_allD, e.1, e.2, e']
  have hsum := hT.sum g σ k.1 (w ∘ .inl)
  generalize val g (O.T.grow σ k.1 (w ∘ .inl)) = seeds at *
  generalize π.later.c = c at *
  exact congrArg some (recover_honest hS hsum (fun c e l => val g (O.hash σ c e l))
    (fun i j h => ⟨agree i j h, by rw [if_neg h, agree i j h]⟩) fun i => by rw [if_pos rfl, val_pure])
theorem val_verify (hS : S.Exact) (hR : R.Graded (S.dm + 1)) {x w} (hw : R.Holds x w) (sent k) {y}
    (hy : val g (O.search (val g (O.draft x w sent (val g (O.salt x.1 sent)) k)).1
      (O.T.reveal (val g (O.salt x.1 sent)) k.1 (w ∘ .inl)) (List.finRange _)) = some y) :
    val g (O.verify x.1 ((val g (O.draft x w sent (val g (O.salt x.1 sent)) k)).2 y)) = true := by
  obtain ⟨hl, h0, ho⟩ := val_search g O hy
  have hΔ : S.lift y.2.1 ≠ 0 := fun e => h0 (hS.inj (e.trans (map_zero _).symm))
  simp only [draft, val_bind, val_pure] at hl ⊢
  have hc : ∀ s σ f m0 say u v c i, ((val g (O.C.talk s σ f m0 say u v)).2 c i).c = c ∧
      ((val g (O.C.talk s σ f m0 say u v)).2 c i).ctr = i := fun _ _ _ _ _ _ _ _ _ => by simp [Chain.talk]
  rw [verify, val_bind, val_bind, val_recover g hT hS w _ k _ (by simpa only [hc] using ho) rfl fun i => by simp only [hc]]
  have hu : ∀ σ, (val g (O.commit w σ k)).2.2.1.1 = up w (val g (O.commit w σ k)).2.1 := fun σ => by simp [commit, slopes]
  simp only [Chain.accepts, val_bind, val_pure, hc, decide_eq_true_eq]
  rw [O.C.replay_talk g hR (fun j => hu _ ▸ (hw _).1 j) (fun l e j => hu _ ▸ (hw _).2 l e j) hΔ]
  exact ⟨h0, hl⟩
end Ops

theorem Ops.mem_prove {O : Ops R Z V} {short} (hT : O.T.Correct short) (hO : O.Plain) {x w π}
    (h : some π ∈ (fixed g (O.prove x w)).support) : ∃ sent k y, val g (O.search (val g (O.draft x w sent (val g (O.salt x.1 sent)) k)).1
      (O.T.reveal (val g (O.salt x.1 sent)) k.1 (w ∘ .inl)) (List.finRange _)) = some y ∧
      (val g (O.draft x w sent (val g (O.salt x.1 sent)) k)).2 y = π := by
  rw [O.prove_eq] at h
  obtain ⟨sent, -, h⟩ := (mem_fixed_bind g).1 h
  rw [fixed_bind_val g (hO.salt ..)] at h
  obtain ⟨k, -, h⟩ := (mem_fixed_bind g).1 h
  rw [mem_fixed_val g (noDraw_bind (Ops.noDraw_draft hT hO ..) fun _ => noDraw_map _ (Ops.noDraw_search hO (hT.reveal _ _ _) _)),
    val_bind, val_map] at h
  exact ⟨sent, k, Option.map_eq_some_iff.1 h.symm⟩
/-- The answer to the first challenge is the one that the statement's messages give. -/
theorem Ops.first_answer {O : Ops R Z V} {short} (hT : O.T.Correct short) (hO : O.Plain) {x w π}
    (h : some π ∈ (fixed g (O.prove x w)).support) : ∃ u c, π.later.m1 = x.2.2 u [c] := by
  obtain ⟨sent, k, y, -, rfl⟩ := Ops.mem_prove g hT hO h
  simp only [Ops.draft, Chain.talk, val_bind, val_pure]
  exact ⟨_, _, rfl⟩
theorem accepted : Accepted := fun S R Z V O short hS hR hT hO g x w hw π h => by
  obtain ⟨sent, k, y, hy, rfl⟩ := Ops.mem_prove g hT hO h
  rw [fixed_eq_val g (Ops.noDraw_verify hT hO ..), Ops.val_verify g hT hS hR hw sent k hy]
end Vrf.Vole
