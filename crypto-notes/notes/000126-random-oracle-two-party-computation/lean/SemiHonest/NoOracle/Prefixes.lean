import SemiHonest.NoOracle.Rectangles

/-!
# Stopping a conversation early

Without an oracle, a prefix `w` of the transcript has probability `α x w * β y w`, and each message changes only the factor of
its sender. So to compare the chances of reaching a frontier under different inputs, it is enough to compare these products
on the frontier. This is the method of Maji, Prabhakaran and Rosulek, used in the proof of Theorem 7.1(ii).
-/

noncomputable section
namespace SemiHonest
open Classical Finset

variable {X Y M : Type} {E S : List M → Prop}

/-! ## Frontiers -/

/-- Some prefix of `t` has the property `S`. -/
def Reaches (S : List M → Prop) (t : List M) : Prop := ∃ w, S w ∧ w <+: t

/-- `w` has the property `E`, and no shorter prefix of it does. -/
def Shortest (E : List M → Prop) (w : List M) : Prop := E w ∧ ∀ w', w' <+: w → E w' → w' = w

/-- No member of `S` is a prefix of another. -/
abbrev IsFrontier (S : List M → Prop) : Prop := IsAntichain (· <+: ·) {w | S w}

/-- A transcript meets a frontier at most once. -/
theorem IsFrontier.unique (h : IsFrontier S) {w w' t : List M} (s : S w) (s' : S w') (p : w <+: t) (p' : w' <+: t) : w = w' :=
  (List.prefix_or_prefix_of_prefix p p').elim (h.eq s s') (h.eq' s s')

theorem IsFrontier.and (h : IsFrontier S) (E : List M → Prop) : IsFrontier fun w => S w ∧ E w := h.subset fun _ => And.left

theorem isFrontier_shortest (E : List M → Prop) : IsFrontier (Shortest E) := fun w h _ h' ne p => ne (h'.2 w p h.1)

theorem reaches_shortest {w : List M} (h : E w) : Reaches (Shortest E) w := by
  obtain ⟨v, ⟨p, e⟩, least⟩ := exists_minimalFor_of_wellFoundedLT (fun v => v <+: w ∧ E v) List.length ⟨w, List.prefix_rfl, h⟩
  exact ⟨v, ⟨e, fun u q e' => q.eq_of_length_le (least ⟨q.trans p, e'⟩ q.length_le)⟩, p⟩

/-! ## The two factors -/

/-- The distributions of the transcript of a protocol without an oracle, with their factors. -/
structure Transcripts (X Y M : Type) where
  law : X → Y → Law (List M)
  length : ℕ
  α : X → List M → ℝ
  β : Y → List M → ℝ
  length_eq : ∀ x y, ∀ t ∈ (law x y).support, t.length = length
  pr_prefix : ∀ x y w, w.length ≤ length → (law x y).pr (w <+: ·) = α x w * β y w
  α_nonneg : ∀ x w, 0 ≤ α x w
  β_nonneg : ∀ y w, 0 ≤ β y w
  β_nil : ∀ y, β y [] = 1
  one_sender : ∀ w m, (∀ x, α x (w ++ [m]) = α x w) ∨ ∀ y, β y (w ++ [m]) = β y w

theorem Protocol.history_prefix {OA OB : Type} (P : Protocol X Y OA OB) (H x r y s) {m n : ℕ} (le : m ≤ n) :
    P.history H x r y s m <+: P.history H x r y s n := by
  induction le with
  | refl => exact List.prefix_rfl
  | step _ ih => exact ih.trans (List.prefix_append _ _)

/-- A party's factor is the probability that its tape makes it send its messages in the prefix. -/
def Protocol.NoOracle.transcripts {OA OB : Type} {P : Protocol X Y OA OB} (no : P.NoOracle) : Transcripts X Y P.Message where
  law x y := (P.execute x y).map (·.transcript)
  length := P.messages
  α x w := P.alice.tape.pr (P.alice.Follows 0 no.oracle x · w)
  β y w := P.bob.tape.pr (P.bob.Follows 1 no.oracle y · w)
  length_eq x y := Law.pr_eq_one_iff.1 (by simp [Law.pr_eq, no.ex_execute, result])
  pr_prefix x y w le := by
    rw [← Law.pr_prod_and]
    refine (no.ex_execute x y _).trans ((P.alice.tape.prod P.bob.tape).pr_congr
      (E := fun r => w <+: P.history no.oracle x r.1 y r.2 P.messages) fun r => ?_)
    have early := P.history_prefix no.oracle x r.1 y r.2 le
    refine Iff.trans ?_ ((P.history_eq_iff_follows no.oracle x r.1 y r.2 w.length w).trans (and_iff_right rfl))
    exact ⟨fun p => (List.prefix_of_prefix_length_le early p (by simp)).eq_of_length (by simp), fun e => by rwa [e] at early⟩
  α_nonneg _ _ := Law.pr_nonneg _ _
  β_nonneg _ _ := Law.pr_nonneg _ _
  β_nil := by simp
  one_sender w m := by
    rcases Nat.mod_two_eq_zero_or_one w.length with h | h <;> simp [Party.follows_snoc, h]

namespace Transcripts
variable (T : Transcripts X Y M)

/-- Alice may draw her input at random. -/
def mixed : Transcripts (Law X) Y M where
  law u y := u.bind (T.law · y)
  length := T.length
  α u w := u.ex (T.α · w)
  β := T.β
  length_eq _ y t h := let ⟨x, _, h⟩ := Law.mem_support_bind.1 h; T.length_eq x y t h
  pr_prefix u y w le := by simp only [Law.pr_bind, T.pr_prefix _ y w le, Law.ex_mul_const]
  α_nonneg u w := u.ex_nonneg _ (T.α_nonneg · w)
  β_nonneg := T.β_nonneg
  β_nil := T.β_nil
  one_sender w m := (T.one_sender w m).imp_left fun h u => u.ex_congr h

variable [Finite M] {x₁ x₂ x₃ : X} {y₁ y₂ y₃ : Y} {c ε : ℝ}

/-- The probability of reaching a frontier is a sum over the frontier. -/
theorem exists_sum (hS : IsFrontier S) : ∃ W : Finset (List M), (∀ w ∈ W, S w) ∧
    ∀ x y, (T.law x y).pr (Reaches S) = ∑ w ∈ W, T.α x w * T.β y w := by
  let W := {w ∈ (List.finite_length_le M T.length).toFinset | S w}
  have mem (w) : w ∈ W ↔ w.length ≤ T.length ∧ S w := by simp [W]
  refine ⟨W, fun w h => ((mem w).1 h).2, fun x y => ?_⟩
  rw [← sum_congr rfl fun w h => T.pr_prefix x y w ((mem w).1 h).1]
  simp only [Law.pr_eq, ← Law.ex_sum]
  refine Law.ex_congr_support _ fun t ht => ?_
  split_ifs with h
  · obtain ⟨w, s, p⟩ := h
    rw [sum_eq_single_of_mem w ((mem w).2 ⟨T.length_eq x y t ht ▸ p.length_le, s⟩)
      fun w' h ne => ite_eq_right fun p' => ne (hS.unique ((mem w').1 h).2 s p' p), ite_eq_left p]
  · exact (sum_eq_zero fun w hw => ite_eq_right fun p => h ⟨w, ((mem w).1 hw).2, p⟩).symm

theorem pr_reaches_le_mul (hS : IsFrontier S) (h : ∀ w, S w → T.α x₁ w * T.β y₁ w ≤ c * (T.α x₂ w * T.β y₂ w)) :
    (T.law x₁ y₁).pr (Reaches S) ≤ c * (T.law x₂ y₂).pr (Reaches S) := by
  obtain ⟨W, sub, sum⟩ := T.exists_sum hS
  rw [sum, sum, mul_sum]
  exact sum_le_sum fun w hw => h w (sub w hw)

/-- A frontier on which two close distributions differ much is seldom reached. -/
theorem pr_reaches_le_of_close (hS : IsFrontier S) (close : Close ε (T.law x₂ y₂) (T.law x₃ y₃)) (hc : 0 ≤ c)
    (h : ∀ w, S w → T.α x₁ w * T.β y₁ w ≤ c * (T.α x₂ w * T.β y₂ w - T.α x₃ w * T.β y₃ w)) :
    (T.law x₁ y₁).pr (Reaches S) ≤ c * ε := by
  obtain ⟨W, sub, sum⟩ := T.exists_sum hS
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (close (Reaches S))) hc)
  rw [sum, sum, sum, ← sum_sub_distrib, mul_sum]
  exact sum_le_sum fun w hw => h w (sub w hw)

/-- The whole transcripts are a frontier too. -/
theorem pr_le_mul (h : ∀ t, E t → T.α x₁ t * T.β y₁ t ≤ c * (T.α x₂ t * T.β y₂ t)) :
    (T.law x₁ y₁).pr E ≤ c * (T.law x₂ y₂).pr E := by
  have whole (x y) : (T.law x y).pr E = (T.law x y).pr (Reaches fun t => t.length = T.length ∧ E t) :=
    Law.pr_congr_support _ fun t ht => ⟨fun e => ⟨t, ⟨T.length_eq x y t ht, e⟩, List.prefix_rfl⟩,
      fun ⟨w, s, p⟩ => p.eq_of_length (s.1.trans (T.length_eq x y t ht).symm) ▸ s.2⟩
  rw [whole, whole]
  exact T.pr_reaches_le_mul (fun w s w' s' ne p => ne (p.eq_of_length (s.1.trans s'.1.symm))) fun t s => h t s.2

end Transcripts
end SemiHonest
