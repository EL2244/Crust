import Deniable.Chain

/-!
# To lie, add one (Section 8.2)

Alice's lie takes a simulated state with the counter `b` to a simulated state with the counter `b + 1`. It does not touch the
layers before her last spare, and it makes the later ones just as the simulator would. The only flaw is the ciphertext that the
spent spare used to open. It should now be a random string, and it looks like one because the spare is gone.
-/

set_option synthInstance.maxSize 2000

noncomputable section
namespace Deniable.Chain
open Complexity Cryptography Filter

variable {W R : ℕ → Type} [∀ n, Coded (W n)] [∀ n, Coded (R n)] (S : Chain W R) {n : ℕ}

/-- Alice updates her state. Its input is on record, and stays the same. -/
def lie (w : List (W n)) (r : R n) (p : S.State n × S.Wire n) : Law (S.State n × S.Wire n) := do
  let A ← S.update w r p.1 p.2
  pure (A, p.2)

section
variable {S} {A : S.State n} (Λ : Layer (S.E.pk n) (S.size n) n) (C : S.Wire n) (w₀ : W n) (w : List (W n)) (r : R n)

theorem update_of_later_spare (later : 0 ∈ counter A) :
    S.update (w₀ :: w) r (Λ :: A) C = (S.update w r A (S.step C Λ)).map (Λ :: ·) := by
  simp [update, counter_cons, lastZero, later, evaluate]

theorem update_of_last_spare (spare : Λ.spare.isSome) (last : 0 ∉ counter A) :
    S.update (w₀ :: w) r (Λ :: A) C = S.spend Λ C w r := by
  simp [update, counter_cons, spare, lastZero, last, evaluate]

variable {C w r} in
/-- A lie keeps the first message. -/
theorem firstKeys_update {A' : S.State n} (mem : A' ∈ (S.update w r A C).support) : firstKeys A' = firstKeys A := by
  simp only [update] at mem
  split_ifs at mem with spare
  · simp only [spend, Law.bind_eq, Law.pure_eq, Law.mem_support_map, Law.mem_support_bind, Law.support_pure,
      Finset.mem_singleton] at mem
    obtain ⟨_, ⟨_, _, _, _, rfl⟩, rfl⟩ := mem
    cases A with
    | nil => exact absurd spare List.not_mem_nil
    | cons Λ A => cases lastZero (counter (Λ :: A)) <;> rfl
  · simp_all

variable {C r} in
/-- **Alice lies by adding one.** Whatever keys she has, if they spell out `b` and include a spare, then her fake keys spell out
`b + 1`, and they take the recorded input to the false result. -/
theorem update_adds_one {A' : S.State n} {b : Str n} {w : List (W n)} (spells : counter A = List.ofFn b) (spare : b ≠ 1)
    (length : w.length = A.length) (mem : A' ∈ (S.update w r A C).support) :
    counter A' = List.ofFn (addOne b) ∧ S.evaluate A' C = .inr r := by
  obtain ⟨front, a, before, after⟩ := exists_carry_bits spare
  rw [before] at spells
  rw [after]
  clear before after
  induction A generalizing front A' w C with
  | nil => simp [counter] at spells
  | cons Λ A ih =>
    obtain ⟨w₀, w, rfl⟩ := List.exists_cons_of_length_eq_add_one length
    cases front with
    | nil =>
      obtain ⟨zero, ones⟩ : _ ∧ counter A = List.replicate a 1 := List.cons.inj spells
      rw [update_of_last_spare _ _ _ _ _ (by simpa [Option.isSome_iff_ne_none] using zero) (by simp [ones])] at mem
      simp only [spend, Law.bind_eq, Law.pure_eq, Law.mem_support_bind, Law.support_pure, Finset.mem_singleton] at mem
      obtain ⟨new, simulated, K, programmed, rfl⟩ := mem
      obtain rfl : w.length = a := (Nat.succ.inj length).trans (by simpa [counter] using congrArg List.length ones)
      exact ⟨congrArg (1 :: ·) ((of_simulateLayers simulated).1.trans (by simp [counter, Function.comp_def, List.map_const'])),
        (congrArg (S.evaluate new.1) (S.F.programming programmed)).trans (of_simulateLayers simulated).2⟩
    | cons digit front =>
      rw [counter_cons, List.cons_append, List.cons.injEq] at spells
      obtain ⟨same, rest⟩ := spells
      rw [update_of_later_spare _ _ _ _ _ (by simp [rest])] at mem
      rw [Law.mem_support_map] at mem
      obtain ⟨A', mem, rfl⟩ := mem
      obtain ⟨spelled, result⟩ := ih (Nat.succ.inj length) mem front rest
      exact ⟨by rw [counter_cons, same, spelled, List.cons_append], result⟩

/-- If there is a spare further on, then it does not matter whether a layer is simulated before the lie or after it. -/
theorem lie_simulateLayer (s : F2 × W n) {p : S.State n × S.Wire n} (later : 0 ∈ counter p.1) :
    S.simulateLayer s p >>= S.lie (w₀ :: w) r = S.lie w r p >>= S.simulateLayer s := by
  let both (A : S.State n) := S.simulateLayer s p >>= fun q => pure (q.1.take 1 ++ A, q.2)
  calc _
    _ = S.simulateLayer s p >>= fun q => S.update w r p.1 p.2 >>= fun A => pure (q.1.take 1 ++ A, q.2) := by
      simp only [simulateLayer, Law.bind_eq, Law.pure_eq, Law.bind_bind, Law.pure_bind]
      iterate 4 refine Law.bind_congr _ fun _ => ?_
      refine Law.bind_congr_support _ fun K programmed => ?_
      rw [lie, update_of_later_spare _ _ _ _ _ later, step_layer programmed]
      rfl
    _ = S.update w r p.1 p.2 >>= both := Law.bind_comm ..
    _ = _ := Law.bind_congr_support _ (g := fun A => S.simulateLayer s (A, p.2)) fun A mem => by
      simp only [simulateLayer, firstKeys_update mem]
      rfl

theorem lie_simulateLayers (front back : List (F2 × W n)) (rest : S.State n × S.Wire n) (later : 0 ∈ back.map Prod.fst) :
    S.simulateLayers rest (front ++ back) >>= S.lie (front.map Prod.snd ++ w) r =
      S.simulateLayers rest back >>= S.lie w r >>= (S.simulateLayers · front) := by
  induction front with
  | nil => rfl
  | cons s front ih =>
    refine .trans ?_ (congrArg (· >>= S.simulateLayer s) ih)
    exact (S.simulateLayers rest (front ++ back)).bind_congr_support fun p mem =>
      lie_simulateLayer s.2 _ r s <| by
        simp only [(of_simulateLayers mem).1, List.map_append, List.mem_append, later, or_true, true_or]

end

/-- The spare is spent, and the ciphertext that it used to open now looks like a random string. -/
theorem spend_alike (w₀ : ∀ n, W n) (w : ∀ n, List (W n)) (r r' : ∀ n, R n) (short : Short w) :
    (fun n => S.simulateLayers ([], .inr (r n)) ((0, w₀ n) :: (w n).map (1, ·)) >>= S.lie (w₀ n :: w n) (r' n)) ≋
      fun n => S.simulateLayers ([], .inr (r' n)) ((1, w₀ n) :: (w n).map (0, ·)) := by
  have := S.results
  calc _
    _ ≋ (fun n => do
        let (A, C) ← S.simulateLayers ([], .inr (r' n)) ((w n).map (0, ·))
        let (pk, msk) ← S.E.gen n
        let c ← S.E.encrypt (pk, w₀ n)
        let K ← S.F.program (msk, firstKeys A, c, C)
        let other ← S.E.gen n
        let c' ← unif (Str (S.E.ciphertext n))
        pure (layer 1 pk K other :: A, (.inl (c', c) : S.Wire n))) := .of_eq fun n => by
      -- The old layers after the spare are thrown away.
      refine (Law.bind_bind ..).trans <| .trans (Law.bind_congr_support _ fun old mem => ?_) (Law.bind_const _ _)
      have last : 0 ∉ counter old.1 := by rw [(of_simulateLayers mem).1]; simp [counter]
      have spent (keys K msk C) := update_of_last_spare ⟨keys, K, some msk⟩ C (w₀ n) (w n) (r' n) rfl last
      reorder [simulateLayer, lie, layer, arrange, ite_true, one_ne_zero, ite_false, spent, spend, Option.getD_some,
        Links.ciphertexts, Sum.elim_inl]
    _ ≋ fun n => S.simulateLayers ([], .inr (r' n)) ((w n).map (0, ·)) >>= S.simulateLayer (1, w₀ n) := .fix fun new mem =>
      (S.F.pseudorandomness (fun n => firstKeys (new n).1) w₀ fun n => (new n).2).reduce
        (fun n (pk, c, K) => do
          let other ← S.E.gen n
          let c' ← unif (Str (S.E.ciphertext n))
          pure (layer 1 pk K other :: (new n).1, .inl (c', c)))
        (by advice [short_of_mem_support mem (by advice [r', short])]) (fun _ => rfl)
        (by reorder [simulateLayer, arrange, one_ne_zero, ite_false])

variable [∀ n, Nonempty (W n)]

/-- **Lemma 8.2.** A lie takes the counter from `b` to `b + 1`, and the result from `r` to `r'`. -/
theorem lie_adds_one (b : ∀ n, Str n) (w : ∀ n, Fin n → W n) (r r' : ∀ n, R n) (spare : ∀ᶠ n in atTop, b n ≠ 1) :
    (fun n => S.simulate (b n) (w n) (r n) >>= S.lie (List.ofFn (w n)) (r' n)) ≋
      fun n => S.simulate (addOne (b n)) (w n) (r' n) := by
  have nodes := S.nodes
  have carry (n) : ∃ (front : List (F2 × W n)) (w₀ : W n) (back : List (W n)), front.length ≤ n ∧ back.length ≤ n ∧ (b n ≠ 1 →
      List.ofFn (fun i => (b n i, w n i)) = front ++ (0, w₀) :: back.map (1, ·) ∧
      List.ofFn (fun i => (addOne (b n) i, w n i)) = front ++ (1, w₀) :: back.map (0, ·)) := by
    by_cases ones : b n = 1
    · exact ⟨[], Classical.arbitrary _, [], n.zero_le, n.zero_le, (absurd ones ·)⟩
    obtain ⟨front, w₀, back, h⟩ := exists_carry ones (w n)
    have : n = front.length + (back.length + 1) := by simpa using congrArg List.length h.1
    exact ⟨front, w₀, back, by omega, by omega, fun _ => h⟩
  choose front w₀ back le le' carry using carry
  have short : Short front := short_of_size (Bounded.psize_list (by ptime) (PTime.self.pbound.of_le le))
  have short' : Short back := short_of_size (nodes.psize_list (PTime.self.pbound.of_le le'))
  have spent := (S.spend_alike w₀ back r r' short').reduce (fun n p => S.simulateLayers p (front n)) (by advice [short])
    (fun _ => rfl) fun _ => rfl
  refine ((Alike.of_eventuallyEq (spare.mono fun n ne => ?_)).trans spent).trans (.of_eventuallyEq (spare.mono fun n ne => ?_))
  · have : List.ofFn (w n) = (front n).map Prod.snd ++ w₀ n :: back n := by
      simpa [Function.comp_def] using congrArg (·.map Prod.snd) (carry n ne).1
    rw [simulate, (carry n ne).1, this, lie_simulateLayers _ _ _ _ _ (by simp)]
  · rw [simulate, (carry n ne).2, simulateLayers_append]

/-- **A lie leaves no trace,** because a uniform counter plus one is uniform. -/
theorem lie_alike (w : ∀ n, Fin n → W n) (r r' : ∀ n, R n) :
    (fun n => do let b ← unif (Str n); S.simulate b (w n) (r n) >>= S.lie (List.ofFn (w n)) (r' n)) ≋
      (fun n => do let b ← unif (Str n); S.simulate b (w n) (r' n)) :=
  calc _
    _ ≋ (fun n => do let b ← unif (Str n); S.simulate (addOne b) (w n) (r' n)) :=
      .fix_unless rare_overflow fun b _ spare => S.lie_adds_one b w r r' spare
    _ ≋ _ := .of_eq fun n => unif_bind_addOne fun b => S.simulate b (w n) (r' n)

end Deniable.Chain
