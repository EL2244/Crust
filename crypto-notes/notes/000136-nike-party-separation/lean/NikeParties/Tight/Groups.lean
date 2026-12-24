import NikeParties.Tight.Hybrid

/-!
# Many groups, each with its own key

Among `m` parties we form `m` groups of `k`, and each group runs a key exchange for `k` parties. Party `i` plays the
role `t` in the group `group t i`. It computes its output from the `k` keys that it learns. An execution of this
protocol is indistinguishable from one in which the groups are handed uniform keys, independent of the transcript.
-/

noncomputable section

namespace NikeParties.Tight

open Complexity

variable {k m : ℕ} {K : Type} (group : Fin k → Equiv.Perm (Fin m))

/-- The transcripts of the groups as one. Each party sends the messages of all its roles together. -/
def merge (τ : Fin m → Transcript k) : Transcript m :=
  (encode fun j => (τ j).1, fun i => encode fun t => (τ (group t i)).2 t)

/-- The transcript of the group `j`. -/
def split (τ : Transcript m) (j : Fin m) : Transcript k :=
  (decode (Fin m → Word) τ.1 j, fun t => decode (Fin k → Word) (τ.2 ((group t).symm j)) t)

/-- Every group runs `P`, and party `i` applies `output i` to its keys. -/
def inGroups (P : Protocol k Word) (output : Fin m → (Fin k → Word) → K) : Protocol m K where
  setup := (P.setup.iid (Fin m)).map encode
  gen i crs := (Law.pi fun t => P.gen t (decode (Fin m → Word) crs (group t i))).map fun first =>
    (encode fun t => (first t).1, encode fun t => (first t).2)
  derive i state τ := output i fun t => P.derive t (decode (Fin k → Word) state t) (split group τ (group t i))

/-- Independent samples may be sorted by group instead of by party. -/
theorem pi_regroup {α : Type} (μ : Fin m → Fin k → Law α) :
    (Law.pi fun i => Law.pi fun t => μ (group t i) t) =
      (Law.pi fun j => Law.pi fun t => μ j t).map fun x i t => x (group t i) t := by
  refine Law.eq_map_of_mass_equiv (α := Fin m → Fin k → α)
    ⟨fun x i t => x (group t i) t, fun x j t => x ((group t).symm j) t, fun x => by simp, fun x => by simp⟩ fun x => ?_
  simp only [Law.mass_pi]
  rw [Finset.prod_comm, Finset.prod_comm (s := Finset.univ (α := Fin m))]
  exact Finset.prod_congr rfl fun t _ => Equiv.prod_comp (group t) fun j => (μ j t).mass (x j t)

/-- An execution consists of independent executions of the groups. -/
theorem execution_inGroups (P : Protocol k Word) (output : Fin m → (Fin k → Word) → K) :
    (inGroups group P output).execution = (P.execution.iid (Fin m)).map fun run =>
      (merge group fun j => (run j).1, fun i => output i fun t => (run (group t i)).2 t) := by
  simp only [Protocol.execution, inGroups, Law.iid, Law.pi_bind, Law.pi_map, Law.map_bind, Law.bind_map, decode_encode]
  refine Law.bind_congr _ fun crs => ?_
  simp only [pi_regroup group fun j t => P.gen t (crs j), Law.map_map]
  refine Law.map_congr _ fun first => ?_
  simp [split, merge]

/-- The same experiment, when the groups are handed uniform keys of `n` bits that are independent of the transcript. -/
def idealExecution (P : Protocol k Word) (n : ℕ) (output : Fin m → (Fin k → Word) → K) :
    Law (Transcript m × (Fin m → K)) :=
  ((P.execution.map Prod.fst).iid (Fin m)).bind fun τ => ((randomWord n).iid (Fin m)).map fun key =>
    (merge group τ, fun i => output i fun t => key (group t i))

/-- The outcome when the members of each group have one key. -/
def ofSessions (output : Fin m → (Fin k → Word) → K) (session : Fin m → Transcript k × Word) :
    Transcript m × (Fin m → K) :=
  (merge group fun j => (session j).1, fun i => output i fun t => (session (group t i)).2)

/-- Unless some group disagrees, all its members have the key of the first. -/
theorem close_ofSessions [NeZero k] (P : Protocol k Word) (output : Fin m → (Fin k → Word) → K) :
    Close (m * P.error) (inGroups group P output).execution
      (((realSession P).iid (Fin m)).map (ofSessions group output)) := by
  rw [execution_inGroups, realSession, Law.iid, Law.iid, Law.pi_map, Law.map_map]
  refine (close_map_map _ _ _).mono ?_
  calc _ ≤ (P.execution.iid (Fin m)).pr fun run => ∃ j t t', (run j).2 t ≠ (run j).2 t' := by
        refine Law.pr_mono _ fun run differ => by_contra fun agree => differ ?_
        simp only [not_exists, not_not] at agree
        exact Prod.ext rfl (funext fun i => congrArg _ (funext fun t => agree _ t 0))
    _ ≤ Fintype.card (Fin m) * P.error := Law.pr_exists_le_card_mul_const _ fun j =>
        (Law.pr_pi_apply (fun _ => P.execution) j fun run => ∃ t t', run.2 t ≠ run.2 t').le
    _ = m * P.error := by rw [Fintype.card_fin]

variable [Coded K] [Data K] {O : Oracle} {P : ℕ → Protocol k Word} {output : ℕ → Fin m → (Fin k → Word) → K}

theorem isEfficient_inGroups {u : Uniformity} (h : Protocol.IsEfficient O u P)
    (easy : PolyTime fun p : ℕ × Fin m × (Fin k → Word) => output p.1 p.2.1 p.2.2) :
    Protocol.IsEfficient O u fun n => inGroups group (P n) (output n) where
  setup := (PPT.pi fun _ : Fin m => h.setup).map fun _ _ crs => encode crs
  gen i := (PPT.pi fun t => (h.gen t).pull fun _ crs => decode (Fin m → Word) crs (group t i)).map
    fun _ _ first => (encode fun t => (first t).1, encode fun t => (first t).2)
  derive i := (Efficient.pi fun t => (h.derive t).pull fun _ (p : Word × Transcript m) =>
    (decode (Fin k → Word) p.1 t, split group p.2 (group t i))).map fun n _ keys => output n i keys

/-- **The keys of the groups may be replaced by uniform ones.** -/
theorem indistinguishable_inGroups [NeZero k] {M : Model} (efficient : Protocol.IsEfficient O M.parties P)
    (correct : Correct P) (secure : ∀ D, PPT O M.attackers D → ¬Breaks D P)
    (easy : PolyTime fun p : ℕ × Fin m × (Fin k → Word) => output p.1 p.2.1 p.2.2) :
    Indistinguishable O M.attackers (fun n => (inGroups group (P n) (output n)).execution)
      fun n => idealExecution group (P n) n (output n) := by
  refine (Indistinguishable.of_close (correct.2.poly_mul (.const m)) fun n => close_ofSessions group _ _).trans ?_
  have hybrid := (indistinguishable_sessions efficient secure m).bind
    (.pure (g := fun n => ofSessions group (output n)) (.of_ptime (by polytime)))
  simp only [idealSession, Law.iid, Law.pi_prod] at hybrid
  exact hybrid

end NikeParties.Tight
