import RangeAvoidance.Oracles.Threshold

/-!
# Searching for a witness, one bit at a time

NP questions find the first string with a property. Merlin–Arthur questions find a witness of small expected cost
(Lemma 6.6, where the cost is the probability of rejection). They compare costs only roughly, so the search aims slightly
lower with each bit.
-/

noncomputable section

namespace RangeAvoidance

open Complexity

/-- The next bit of the first string with a property is 0 if it can be. -/
theorem IsFirst.next_bit {n k : ℕ} {P : Str n → Prop} {x π : Str n} (hx : IsFirst P x) (hk : k < n)
    (pre : splice k π x = x) : (∃ τ, P (splice (k + 1) (setBit π k 0) τ)) ↔ x ⟨k, hk⟩ = 0 := by
  refine ⟨fun ⟨τ, h⟩ => F2.ne_one_iff.1 fun one =>
    hx.not_before h (before_iff.2 ⟨⟨k, hk⟩, by simp [splice, setBit], one, fun j hj => ?_⟩),
    fun zero => ⟨x, by rw [← zero, splice_succ, pre]; exact hx.1⟩⟩
  have lt : j.val < k := hj
  rw [← pre]
  simp [splice, setBit, lt, lt.ne, Nat.lt_succ_of_lt lt]

variable {α Ω : Type} {e : α → Tree} {K : Questions Ω} {n m k : α → ℕ}

@[ptime] theorem ptime_setBit {x : ∀ a, Str (n a)} {b : α → F2} (hn : PTime e n) (hx : PTime e x) (hk : PTime e k)
    (hb : PTime e b) : PTime e fun a => setBit (x a) (k a) (b a) := by unfold setBit; ptime

@[ptime] theorem ptime_splice {x y : ∀ a, Str (n a)} (hn : PTime e n) (hk : PTime e k) (hx : PTime e x)
    (hy : PTime e y) : PTime e fun a => splice (k a) (x a) (y a) := by unfold splice; ptime

/-- The first string with a property, or the fact that there is none, is found with NP questions. -/
theorem Computes.first (P : ∀ a, Ω → Str (n a) → Prop) (hn : PTime e n)
    (hP : Decides (ext e fun a => Str (n a)) K fun p ω => P p.1 ω p.2) : Computes e K.merlin fun a ω => first (P a ω) := by
  have search : Finds e K.merlin fun a ω π => ∀ x, IsFirst (P a ω) x → π = x := by
    refine (Finds.loop (x := fun a (_ : Fin (n a)) => (0 : F2)) (fun a ω k π => ∀ x, IsFirst (P a ω) x → splice k π x = x)
      (by ptime) hn (by ptime) ?_).mono fun a ω π h x hx => (splice_all π x).symm.trans (h (fun _ _ => splice_zero ..) x hx)
    refine (Decides.exists (fun (p : Σ q : Σ _ : α, ℕ, Str (n q.1)) ω τ => P p.1.1 ω (splice (p.1.2 + 1) (setBit p.2 p.1.2 0) τ))
      (by ptime) ?_).map (fun p b => setBit p.2 p.1.2 (if b = true then 0 else 1)) (by ptime) fun p ω b iff lt old x hx => ?_
    · exact hP.pull (fun q : Σ p : Σ q : Σ _ : α, ℕ, Str (n q.1), Str (n p.1.1) =>
        ⟨q.1.1.1, splice (q.1.1.2 + 1) (setBit q.1.2 q.1.1.2 0) q.2⟩) (by ptree)
    · have bit : (if b = true then 0 else 1) = x ⟨p.1.2, lt⟩ := by
        simp only [iff.trans (hx.next_bit lt (old x hx))]
        rcases F2.eq_zero_or_one (x ⟨p.1.2, lt⟩) with h | h <;> simp [h]
      rw [bit, splice_succ, old x hx]
  refine search.bind (((Decides.exists P hn hP).pull Sigma.fst ptree_ext).map
    (fun p b => if b = true then some p.2 else none) (by ptime) fun p ω b iff found => ?_)
  split
  · next yes =>
    obtain ⟨x, hx⟩ := exists_isFirst (iff.1 yes)
    exact (found x hx).symm ▸ (first_eq_some.2 hx).symm
  · next no => exact (first_eq_none.2 fun x hx => no (iff.2 ⟨x, hx⟩)).symm

/-- The algorithm can have Arthur compute a string for it. -/
theorem Computes.viaArthur {y : ∀ a, Ω → Str (n a)} (hy : Computes e K y) (hn : PTime e n) : Computes e K.merlin y :=
  (Computes.first (fun a ω x => x = y a ω) hn
    (Computes.test (hy.pull (e' := ext e fun a => Str (n a)) Sigma.fst ptree_ext) (fun p v => p.2 = v) (by ptime))).map
    (fun _ o => o.getD fun _ => 0) (by ptime) fun a ω _ eq => by
      rw [eq.trans ((first_eq_some (P := (· = y a ω)) (x := y a ω)).2 (minimalFor_eq_iff.2 rfl))]; rfl

/-- With one question for each bit, a witness is found that costs at most one unit for each bit more than the best. -/
theorem FindsIn.prefix_search {cost : ∀ a, Ω → Str (n a) → Str (m a) → ℕ} {M t : α → ℕ}
    (hcost : Computes (ext e fun a => Str (n a) × Str (m a)) K fun p ω => cost p.1 ω p.2.1 p.2.2) (hn : PTime e n)
    (hm : PTime e m) (hM : PTime e M) (le : ∀ a ω τ r, cost a ω τ r ≤ M a) (ht : PTime e t) :
    FindsIn e K.merlin n fun a ω π => (∃ τ, (unif (Str (m a))).ex (fun r => (cost a ω τ r : ℝ)) < t a) →
      (unif (Str (m a))).ex (fun r => (cost a ω π r : ℝ)) < t a + n a := by
  have ask := askable_threshold (e := ext (ext e fun _ => ℕ) fun q => Str (n q.1)) (K := K) (M := fun p => M p.1.1)
    (t := fun p => t p.1.1 + p.1.2) (cost := fun p ω τ => cost p.1.1 ω (splice (p.1.2 + 1) (setBit p.2 p.1.2 0) τ))
    (hcost.pull (fun q : Σ p : Σ q : Σ _ : α, ℕ, Str (n q.1), Str (n p.1.1) × Str (m p.1.1) =>
      ⟨q.1.1.1, splice (q.1.1.2 + 1) (setBit q.1.2 q.1.1.2 0) q.2.1, q.2.2⟩) (by ptree))
    hn.weaken.weaken hm.weaken.weaken hM.weaken.weaken (fun _ _ _ _ => le ..) (by ptime)
  have search := FindsIn.loop (x := fun a (_ : Fin (n a)) => (0 : F2)) (b := fun _ => 1)
    (fun a ω k π => ∃ τ, (unif (Str (m a))).ex (fun r => (cost a ω (splice k π τ) r : ℝ)) < t a + k) (by ptime) hn
    (.const 1) (by ptime) <| (FindsIn.ask ask).map (fun p b => setBit p.2 p.1.2 (if b = true then 0 else 1)) (by ptime) <| by
      rintro ⟨⟨a, k⟩, π⟩ ω b answer lt ⟨τ, cheap⟩
      simp only [Nat.cast_add, Nat.cast_one, ← add_assoc] at answer lt cheap ⊢
      cases b
      · rw [← splice_succ lt] at cheap
        rcases F2.eq_zero_or_one (τ ⟨k, lt⟩) with bit | bit <;> rw [bit] at cheap
        · exact absurd cheap (answer τ).not_gt
        · exact ⟨τ, lt_trans cheap (lt_add_one _)⟩
      · exact answer
  simp only [Nat.one_mul, splice_zero, splice_all, Nat.cast_zero, add_zero] at search
  exact search.mono fun _ _ _ h start => (h start).choose_spec

/-- **Prefix search (Lemma 6.6).** Either every witness has expected cost above 1, or one of expected cost at most 2 is
found. -/
theorem Finds.cheap (cost : ∀ a, Ω → Str (n a) → Str (m a) → ℕ) {M : α → ℕ}
    (hcost : Computes (ext e fun a => Str (n a) × Str (m a)) K fun p ω => cost p.1 ω p.2.1 p.2.2) (hn : PTime e n)
    (hm : PTime e m) (hM : PTime e M) (le : ∀ a ω τ r, cost a ω τ r ≤ M a) :
    Finds e K.merlin fun a ω (o : Option (Str (n a))) =>
      o.elim (∀ τ, 1 < (unif (Str (m a))).ex fun r => (cost a ω τ r : ℝ))
        fun τ => (unif (Str (m a))).ex (fun r => (cost a ω τ r : ℝ)) ≤ 2 := by
  -- Costs are measured in units of `1 / (n + 1)`.
  have scaled := hcost.apply (fun p c => (n p.1 + 1) * c) (by ptime)
  have hM' : PTime e fun a => (n a + 1) * M a := by ptime
  have le' (a ω τ r) := Nat.mul_le_mul_left (n a + 1) (le a ω τ r)
  have ask := Finds.ask (askable_threshold (cost := fun a ω τ r => (n a + 1) * cost a ω τ r) (t := fun a => n a + 1)
    scaled hn hm hM' le' (by ptime))
  refine Finds.bind (FindsIn.prefix_search (cost := fun a ω τ r => (n a + 1) * cost a ω τ r) (t := fun a => n a + 1 + 1)
    scaled hn hm hM' le' (by ptime)).finds ((ask.pull Sigma.fst ptree_ext).map
      (fun p b => if b = true then some p.2 else none) (by ptime) fun p ω b answer found => ?_)
  have pos : (0 : ℝ) < n p.1 + 1 := by positivity
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Law.ex_const_mul] at answer found
  cases b
  · exact fun τ => lt_of_mul_lt_mul_left ((mul_one _).trans_lt (answer τ)) pos.le
  · exact (lt_of_mul_lt_mul_left ((found answer).trans_eq (by ring)) pos.le).le

end RangeAvoidance
