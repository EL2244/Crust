import Vrf.Lattice.Exec.Proof.Verify
/-! # Proving -/
namespace Vrf.Lattice.Exec
open Common
variable {P : Params} {H : Hash} {g : Bytes → P.Stream}

theorem move_eq (S : Secrets P) (j : Fin P.T) : move S j = Lattice.move S j := by simp only [move, shift_eq, Lattice.move]
theorem walk_eq (rule : Rule) (S : Secrets P) (ch : Fin P.T → ℤ) (u : Fin P.T → ℕ) (y : Stored P) :
    (walk rule S ch u y).map Stored.view = Lattice.walk rule S ch u y.view := by
  unfold walk Lattice.walk
  induction List.finRange P.T generalizing y with
  | nil => rfl
  | cons j l ih =>
    simp only [List.foldlM_cons, Option.bind_eq_bind, view_store, move_eq] at ih ⊢
    by_cases h : ch j = 0
    · simp only [if_pos h, Option.bind_some, ih]
    · simp only [if_neg h]
      cases rule S.norm (inner y.view (Lattice.move S j)) (u j) <;> simp only [Option.bind_some, ih, view_store]
      rfl

theorem expand_eq (k : Public P) (b : FastInput P) (claim : Bytes) (y : Stored P) : expand k b claim y =
    (fan k.K (low y.view.1) (y.view.stretch k.K.view), cells k.K7 b claim y.view.1 (y.view.expand k.K.view)) := by
  simp only [expand, view_tabP, State.expand, State.stretch, ← stretch_eq, view_f6]; rfl
theorem guard_layer (q Δ p τ : ℕ) {r n n' : ℕ} (K : Fast r n n') (c : R) (z : ℕ → Vec n') (hτ : 0 < τ) :
    (fanLayer q Δ τ K c z).guard p c ↔ FanGuard q Δ p τ K.K c z := by
  simp only [Fanned.guard, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_finRange, List.mem_range,
    forall_const, Fin.getElem_fin, view_φ, view_fanLayer _ _ _ _ _ _ hτ, FanGuard]
  exact and_congr ⟨fun h j hj => h ⟨j, by rwa [size_φ]⟩, fun h j => h j (j.isLt.trans_eq (size_φ ..))⟩ .rfl
theorem guard_iff (k : Public P) (b : FastInput P) (claim : Bytes) (y : Stored P) :
    guard (expand k b claim y) claim y ↔ Guard y.view k.K.view k.K7.K b.view claim := by
  have h3 := guard_layer P.q P.Δ P.p 1 k.K.K3 (low y.view.1) (fun _ => y.view.stretch k.K.view) (by decide)
  have h4 := guard_layer P.q P.Δ P.p 4 k.K.K4 (low y.view.1) (fan k.K (low y.view.1) (y.view.stretch k.K.view)).f3.view (by decide)
  have h5 := guard_layer P.q P.Δ P.p 16 k.K.K5 (low y.view.1) (fan k.K (low y.view.1) (y.view.stretch k.K.view)).f4.view (by decide)
  have h6 := guard_layer P.q P.Δ P.p 64 k.K.K6 (low y.view.1) (fan k.K (low y.view.1) (y.view.stretch k.K.view)).f5.view (by decide)
  simp only [expand_eq, guard, Bool.and_eq_true, decide_eq_true_eq, cells_φ, cells_ψ, Guard, and_assoc]
  rw [← view_f3, ← view_f4, ← view_f5]
  exact and_congr h3 <| and_congr h4 <| and_congr h5 <| and_congr h6 .rfl
theorem encode_eq (F : Tables) (K : FastHead P) (y : State P) : encode F K y = Lattice.encode F K.view y.1 y.2.1 y.2.2.1 y.2.2.2 := by
  simp only [encode, Lattice.encode, ← stretch_eq, hinting_eq, toLE_eq]; rfl
theorem judge_eq (k : Public P) (b : FastInput P) (claim : Bytes) (y : Option (Stored P)) :
    judge P.tables k b claim y = Lattice.judge k.K.view k.K7.K b.view claim (y.map Stored.view) := by
  cases y with
  | none => rfl
  | some y => simp only [judge, Lattice.judge, Option.map_some, encode_eq]; congr; exact propext (guard_iff ..)

theorem attempt_eq (hs : Serves P H g) {T : Lits} (hT : T.Ok P) {k : Key P} {k'} (hk : k.Holds k') {rule x rnd b claim a v}
    (h : attempt H T rule k x rnd b claim a = some v) : fixed g (Lattice.attempt rule k' x rnd b.view claim a) = .pure v := by
  obtain ⟨h0, hS, hK, h7, hpk⟩ := hk
  simp only [attempt, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
  obtain ⟨t, ht, ch, hch, rfl⟩ := h
  obtain ⟨hn, ht⟩ := ask_begins hs ht
  have hy := drawState_eq hT ht (by rw [hn]; exact Nat.mul_le_mul_left _ (by omega))
  have hc (j : Fin P.T) := coin_pad ht (i := P.draws + j) (by rw [hn]; exact Nat.mul_le_mul_left _ (by omega))
  simp only [expand_eq, message_eq, hy] at hch
  simp only [Lattice.attempt, fixed_bind, fixed_hash, PMF.pure_bind, fixed_pure, hT.1, judge_eq, walk_eq, hy, hc, challenge_eq hs hch,
    ← h0, ← hS, ← hK, ← h7, ← hpk]
  rfl
theorem untilBody_eq {f : ℕ → Option (Verdict P)} {f' : ℕ → Hashing P (Verdict P)}
    (hf : ∀ a v, f a = some v → fixed g (f' a) = .pure v) (l : List ℕ) {r} (h : untilBody f l = some r) :
    fixed g (Lattice.untilBody f' l) = .pure r := by
  induction l generalizing r with
  | nil => cases h; rfl
  | cons a l ih =>
    simp only [untilBody, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨v, hv, h⟩ := h
    rw [Lattice.untilBody, fixed_bind, hf a v hv, PMF.pure_bind]
    split at h
    · next hb => cases h; rw [if_pos hb]; rfl
    · next hb =>
      obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 h
      rw [if_neg hb, fixed_map, ih hr, PMF.pure_bind]
theorem prove_eq : Prove := fun P H g hs T hT k k' hk rule x rnd r h => by
  simp only [prove, Option.bind_eq_bind, Option.bind_eq_some_iff, dot_eq] at h
  obtain ⟨b, hb, h⟩ := h
  rw [Lattice.prove, fixed_bind, fixed_hash, PMF.pure_bind, ← hk.2.2.2.2, ← hk.2.1, ← inputVec_eq hs hb]
  dsimp only
  split at h
  · next e => cases h; rw [e]; rfl
  · next claim e =>
    obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    rw [e]; dsimp only
    rw [fixed_bind, untilBody_eq (fun _ _ => attempt_eq hs hT hk) _ hr, PMF.pure_bind]; rfl
end Vrf.Lattice.Exec
