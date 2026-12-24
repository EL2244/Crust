import NikeParties.Fixed.Secure

/-!
# Security for `k` parties when keys are used again (Remark 7.5)

The attacker may also ask a party for the key that it shares with another set of public keys.
-/

noncomputable section

namespace NikeParties

open Cryptography (QueryAlg Possible given)
open Cryptography.QueryAlg

variable {k n L S : ℕ} {Ω α : Type}

/-- An algorithm that queries the oracle and makes requests to the `k` parties. -/
abbrev Active (k : ℕ) (α : Type) : Type := QueryAlg (Query ⊕ KeyRequest k) Word α

/-- The public keys that a request names besides that of the party asked. -/
def KeyRequest.others (r : KeyRequest k) : Finset Word := (Finset.univ.erase r.1).image r.2

/-- The answers in Protocol 5.4, when the public keys are `y`. -/
def Table.answerWith (T : Table) (n : ℕ) (y : Fin k → Word) : Query ⊕ KeyRequest k → Word
  | .inl q => T.answer q
  | .inr r => if insert (y r.1) r.others = Finset.univ.image y then []
    else (T (.f (insert (y r.1) r.others))).takeD n false

/-- How much more often `D` accepts the real key than a uniform one, the public keys being real. -/
def keyGap (k n : ℕ) (T : Table) (D : Session k → Law Bool) : ℝ :=
  ((realSession k n T).bind D).pr (· = true) -
    ((realSession k n T).bind fun s => (randomWord n).bind fun z => D (s.1, z)).pr (· = true)

namespace Fixed

/-- The answers are found by looking up points. -/
def lookUpWith (n : ℕ) (y : Fin k → Word) : Query ⊕ KeyRequest k → QueryAlg Point Word Word
  | .inl q => q.lookUp
  | .inr r => if insert (y r.1) r.others = Finset.univ.image y then ret []
    else (query (.f (insert (y r.1) r.others))).map (·.takeD n false)

theorem run_lookUpWith (y : Fin k → Word) (T : Table) (q) : (lookUpWith n y q).run T = T.answerWith n y q := by
  obtain q | r := q
  · exact q.run_lookUp
  · simp only [lookUpWith, Table.answerWith]
    split_ifs <;> simp

theorem atMost_lookUpWith (y : Fin k → Word) (q) : (lookUpWith n y q).AtMost 2 := by
  obtain (_ | _) | r := q <;> simp only [lookUpWith]
  · simp [Query.lookUp, query]
  · simp [Query.lookUp, query]
  · split_ifs
    exacts [atMost_ret _, (atMost_query _).map _]

theorem sparesSession_lookUpWith (D : Session k → Active k Bool) :
    SparesSession fun s => (D s).subst (lookUpWith n s.1) := by
  intro s T read
  simp only [asked_subst, List.mem_flatMap] at read
  obtain ⟨(x | ⟨x, Y⟩) | r, -, read⟩ := read
  · simp [lookUpWith, Query.lookUp] at read
  · have e : Finset.univ.image s.1 = insert (T (.g x)) Y := by simpa [lookUpWith, Query.lookUp] using read
    obtain ⟨i, -, e⟩ := Finset.mem_image.1 (e ▸ Finset.mem_insert_self (T (.g x)) Y)
    exact ⟨i, x, e.symm⟩
  · simp only [lookUpWith] at read
    split_ifs at read with same
    · simp at read
    · exact (same (by simpa [eq_comm] using read)).elim

/-- Whoever holds the private keys `x` finds the answers by querying the oracle. -/
def askWith (n : ℕ) (x y : Fin k → Word) : Query ⊕ KeyRequest k → Alg Word
  | .inl q => query q
  | .inr r => if insert (y r.1) r.others = Finset.univ.image y then ret []
    else (query (.key (x r.1) r.others)).map (·.takeD n false)

theorem run_askWith (x : Fin k → Word) (T : Table) (q) :
    (askWith n x (fun j => T (.g (x j))) q).run T.answer = T.answerWith n (fun j => T (.g (x j))) q := by
  obtain q | r := q
  · rfl
  · simp only [askWith, Table.answerWith]
    split_ifs <;> simp [Table.answer]

theorem atMost_askWith (x y : Fin k → Word) (q) : (askWith n x y q).AtMost 1 := by
  obtain q | r := q <;> simp only [askWith]
  · exact atMost_query _
  · split_ifs
    exacts [atMost_ret _, (atMost_query _).map _]

/-- The repeated experiment: run `D` on the public keys for `x`, once with the real key and once with `z`. -/
def tryKeys (n : ℕ) (i : Fin k) (D : Session k → Active k Bool) (x : Fin k → Word) (z : Word) : Alg (Bool × Bool) :=
  (each fun j => query (.pub (x j))).bind fun y => (query (.key (x i) (Finset.univ.image y))).bind fun w =>
    ((D (y, w)).subst (askWith n x y)).bind fun real => ((D (y, z)).subst (askWith n x y)).map (real, ·)

theorem run_tryKeys (i : Fin k) (D : Session k → Active k Bool) (x : Fin k → Word) (z : Word) (T : Table) :
    (tryKeys n i D x z).run T.answer = ((D (T.session x)).run (T.answerWith n (T.session x).1),
      (D ((T.session x).1, z)).run (T.answerWith n (T.session x).1)) := by
  simp [tryKeys, Table.answer, Table.session, funext (run_askWith x T)]

theorem atMost_tryKeys (i : Fin k) {D : Session k → Active k Bool} (few : ∀ s, (D s).AtMost S) (hS : k < S)
    (x : Fin k → Word) (z : Word) : (tryKeys n i D x z).AtMost (3 * S) :=
  ((atMost_each_const fun _ => atMost_query (n := 0) _).bind fun _ => (atMost_query (n := 0) _).bind fun _ =>
    ((few _).subst (atMost_askWith _ _)).bind fun _ => ((few _).subst (atMost_askWith _ _)).map _).mono (by omega)

/-- Inequality (7.1) is applied once to the whole session and once to the public keys alone. -/
theorem abs_ex_keyGap_le (hk : 1 ≤ k) (hS : 128 * k ≤ S) (hn : S ^ 6 ≤ 2 ^ n) (hL : n ≤ L) {P : View}
    (hP : Possible (randomTable k L) P) (short : P.length ≤ 24 * S ^ 4) {D : Session k → Active k Bool}
    (few : ∀ s, (D s).AtMost S) :
    |(given (randomTable k L) P).ex fun T : Table =>
      keyGap k n T fun s => .pure ((D s).run (T.answerWith n s.1))| ≤ 2 / S := by
  have gap (E : Session k → Active k Bool) (few : ∀ s, (E s).AtMost S) :
      |(given (randomTable k L) P).ex fun T : Table =>
        sessionGap k n T fun s => .pure ((E s).run (T.answerWith n s.1))| ≤ 1 / S := by
    simpa only [run_subst, run_lookUpWith] using abs_ex_gap_le_of_spares hk hS hn hL hP short
      (sparesSession_lookUpWith E) fun s => (few s).subst (atMost_lookUpWith _)
  have split (T : Table) : (keyGap k n T fun s => .pure ((D s).run (T.answerWith n s.1))) =
      (sessionGap k n T fun s => .pure ((D s).run (T.answerWith n s.1))) -
        (randomWord n).ex fun z => sessionGap k n T fun s => .pure ((D (s.1, z)).run (T.answerWith n s.1)) := by
    simp only [keyGap, sessionGap, uniformSession, Law.pr_bind, Law.ex_sub, Law.ex_prod, Law.ex_const,
      (randomWord n).ex_comm]
    ring
  have whole := abs_le.1 (gap D few)
  have keys (z : Word) := abs_le.1 (gap (fun s => D (s.1, z)) fun _ => few _)
  have lower := (randomWord n).const_le_ex fun z => (keys z).1
  have upper := (randomWord n).ex_le_const fun z => (keys z).2
  simp only [split, Law.ex_sub]
  rw [Law.ex_comm _ (randomWord n), show (2 / S : ℝ) = 1 / S + 1 / S by ring]
  exact abs_le.2 ⟨by linarith [whole.1], by linarith [whole.2]⟩

/-- Lemma 7.1, applied to the gap with the sign `σ`. -/
theorem pr_signed_keyGap_le (hk : 1 ≤ k) (hS : 128 * k ≤ S) (hn : S ^ 6 ≤ 2 ^ n) (hL : n ≤ L) (coins : Law Ω)
    (D : Session k → Ω → Active k Bool) (few : ∀ s ω, (D s ω).AtMost S) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ((randomTable k L).pr fun T =>
      σ * (keyGap k n T fun s => coins.map fun ω => (D s ω).run (T.answerWith n s.1)) ≤ -2 * (2 / S)) ≤ 1 / 4 ^ S := by
  have S0 : 0 < S := by omega
  have : NeZero (4 * S ^ 3) := ⟨by positivity⟩
  let all := coins.prod (((randomWord n).iid (Fin k)).prod (randomWord n))
  let M (_ : View) (w : Ω × (Fin k → Word) × Word) := tryKeys n ⟨0, hk⟩ (D · w.1) w.2.1 w.2.2
  let value (b : Bool) : ℝ := if b = true then 1 else 0
  let score (b : Bool × Bool) : ℝ := σ * (value b.1 - value b.2)
  have mean (P : View) (T : Table) : meanScore all M score P T =
      coins.ex fun ω => σ * keyGap k n T fun s => .pure ((D s ω).run (T.answerWith n s.1)) := by
    simp only [meanScore, all, M, score, run_tryKeys, Law.ex_prod, Law.ex_const_mul, Law.ex_sub, Law.ex_const,
      keyGap, realSession, Law.pr_eq, Law.ex_bind, Law.ex_map, Law.ex_pure]
    rfl
  have fair (P : View) (hP : Possible (randomTable k L) P) (short : P.length ≤ 4 * S ^ 3 * (3 * S * 2)) :
      -(2 / S) ≤ (given (randomTable k L) P).ex (meanScore all M score P) := by
    rw [funext (mean P), Law.ex_comm]
    refine coins.const_le_ex fun ω => ?_
    have := abs_le.1 (abs_ex_keyGap_le hk hS hn hL hP (short.trans_eq (by ring)) (few · ω))
    rw [Law.ex_const_mul]
    rcases hσ with rfl | rfl <;> linarith [this.1, this.2]
  have bounded (a b) : score a - score b ≤ 2 := by
    simp only [score, value]
    rcases hσ with rfl | rfl <;> split_ifs <;> norm_num
  have cheap (P w) : (M P w).AtMost (3 * S) := atMost_tryKeys _ (few · w.1) (by omega) _ _
  have rare := concentration (γ := 2 / S) (4 * S ^ 3) cheap bounded two_pos (by positivity) fair
  refine le_trans (Law.pr_mono _ fun T h => ?_) (rare.trans (exp_neg_two_mul_le ?_))
  · simp only [mean, Law.ex_const, Law.ex_const_mul]
    refine le_of_eq_of_le (congrArg _ ?_) h
    simp only [keyGap, Law.ex_sub, Law.pr_bind]
    refine congrArg₂ _ (coins.ex_comm (realSession k n T) _) ((coins.ex_comm (realSession k n T) _).trans ?_)
    exact Law.ex_congr _ fun s => coins.ex_comm (randomWord n) _
  · push_cast
    field_simp
    norm_num

end Fixed

/-- **Remark 7.5,** for one attacker with `S ≤ 2 ^ (n / 6)` queries and requests. -/
theorem pr_keyGap_ge (hk : 1 ≤ k) (hS : 128 * k ≤ S) (hn : S ^ 6 ≤ 2 ^ n) (hL : n ≤ L) (coins : Law Ω)
    (D : Session k → Ω → Active k Bool) (few : ∀ s ω, (D s ω).AtMost S) :
    ((randomTable k L).pr fun T =>
      4 / S ≤ |keyGap k n T fun s => coins.map fun ω => (D s ω).run (T.answerWith n s.1)|) ≤ 2 / 4 ^ S := by
  refine (Law.pr_le_add _ fun T h => ?_).trans <| (add_le_add
    (Fixed.pr_signed_keyGap_le hk hS hn hL coins D few (.inr rfl))
    (Fixed.pr_signed_keyGap_le hk hS hn hL coins D few (.inl rfl))).trans_eq (by ring)
  rw [show (4 / S : ℝ) = 2 * (2 / S) by ring] at h
  exact (le_abs.1 h).imp (fun _ => by linarith) fun _ => by linarith

end NikeParties
