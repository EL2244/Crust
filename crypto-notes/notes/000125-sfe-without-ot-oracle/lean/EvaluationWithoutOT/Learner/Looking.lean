import EvaluationWithoutOT.Learner.Marks

/-!
# Eve can look with few queries

She asks for the public key of each marked key, and tests each public key that has an owner. That tells her which of the
marked sessions she can find, and which of their keys she has. Then she makes her observation of each.
-/

namespace EvaluationWithoutOT

variable {Addr Req Ans Obs : Type}

/-- At most `n` words have been noted or opened. -/
protected def Status.Few (st : Status) (n : ℕ) : Prop := Few {w | w ∈ st.noted ∨ w ∈ st.opened} n

/-- With the keys that she knows, Eve can make this observation by `c` requests of price at most `c`. -/
def Observable (S : Service Addr Req Ans) (J : Set Role) (c : ℕ) (observe : (Addr → ℕ) → Obs) : Prop :=
  ∃ f, Queryable {r | S.price r ≤ c} c f ∧ ∀ x, f (S.serve J · x) = observe x

variable (S : ℕ → Service Addr Req Ans) (known : Finset Key) {M : List Mark} {H : Header} {s t c : ℕ}

/-- Eve looks at the keys. She is given the public keys `g` of those that are known from the start. -/
theorem exists_keySight (g : Key → ℕ) (observe : Header → Status → (Addr → ℕ) → Obs)
    (small : ∀ m ∈ M, m.item.Small s t) :
    ∃ f, Queryable (cheap S s) (M.length * 3) f ∧ ∀ O, (∀ k ∈ known, O (.gen k) = g k) →
      f (oracle S O) = ((look S known observe O M).gen, (look S known observe O M).found) := by
  classical
  let gen (k : Key) (O : Query Req → Answer Ans) : Option ℕ :=
    if Marked M (.key k) then (match O (.gen k) with | .number v => some v | _ => none)
    else if k ∈ known then some (g k) else none
  let found (p : PublicKey) (O : Query Req → Answer Ans) : Prop := owner M p ≠ none ∧ O (.test p) = .bit true
  have gens := (few_markedKeys M).queryable (ok := cheap S s) (g := gen)
    (fun k hk => (Queryable.query (ok := cheap S s) (q := Query.gen k) (Marked.small hk small)).of_determined
      fun O O' e => by simp only [gen, e])
    fun k hk _ _ => (ite_eq_right hk).trans (ite_eq_right hk).symm
  have tests := (few_owned M).queryable (ok := cheap S s) (g := found)
    (fun p owned => (Queryable.query (ok := cheap S s) (q := Query.test p) (small_of_owned small owned)).map
      (owner M p ≠ none ∧ · = Answer.bit true))
    fun p (hp : ¬owner M p ≠ none) _ _ => by simp only [found, hp, false_and]
  refine ⟨_, (gens.pair tests).of_le (by omega), fun O given => Prod.ext (funext fun k => ?_) (funext fun p => ?_)⟩
  · by_cases marked : Marked M (.key k) <;> by_cases old : k ∈ known <;>
      simp [look, gen, knownKeys, oracle, marked, old, given]
  · simp [look, found, oracle]

variable {S known} in
/-- Suppose that the keys of `O` look to Eve like those of `O₁`, where she finds a session for `H`. Then in `O` she
finds the true session, and the keys of it that she knows are the same. -/
theorem resolves_alike {O O₁ : Tables Addr} {sk₁ : Role → ℕ} (free : CollisionFree S O H.κ)
    (gen : ∀ k ∈ knownKeys known M, O (.gen k) = O₁ (.gen k))
    (found : ∀ pk a, owner M pk ≠ none → IsKeyFor S O₁ pk a → ∃ b, IsKeyFor S O pk b)
    (resolves : resolveWith S M (knownKeys known M) O₁ H = some sk₁) :
    ∃ sk, resolve S O H = some sk ∧ resolveWith S M (knownKeys known M) O H = some sk ∧
      ∀ j, ⟨H.κ, j, sk₁ j⟩ ∈ knownKeys known M ∨ ⟨H.κ, j, sk j⟩ ∈ knownKeys known M → sk₁ j = sk j := by
  obtain ⟨key₁, only₁⟩ := theOnly_eq_some.1 resolves
  have old {j} (hj : ⟨H.κ, j, sk₁ j⟩ ∈ knownKeys known M) : IsKeyFor S O (H.key j) (sk₁ j) :=
    (key₁ j).1.imp_right (gen _ hj).trans
  have hasKey (j : Role) : ∃ a, IsKeyFor S O (H.key j) a := by
    by_cases own : owner M (H.key j) = none
    exacts [⟨_, old ((key₁ j).2 own)⟩, found _ _ own (key₁ j).1]
  choose sk key using hasKey
  have only {j a} (h : IsKeyFor S O (H.key j) a) : a = sk j := free j _ _ _ h (key j)
  refine ⟨sk, theOnly_eq_some.2 ⟨key, fun _ h => funext fun j => only (h j)⟩,
    theOnly_eq_some.2 ⟨fun j => ⟨key j, fun own => only (old ((key₁ j).2 own)) ▸ (key₁ j).2 own⟩,
      fun _ h => funext fun j => only (h j).1⟩, ?_⟩
  rintro j (hj | hj)
  · exact only (old hj)
  -- A known key of the session in `O` would also serve in `O₁`.
  have same := only₁ (fun i => if i = j then sk j else sk₁ i) fun i => by
    by_cases e : i = j
    · rw [ite_eq_left e, e]
      exact ⟨(key j).imp_right (gen _ hj).symm.trans, fun _ => hj⟩
    · rw [ite_eq_right e]
      exact key₁ i
  simpa using (congrFun same j).symm

/-- Eve observes one session, once she has seen `gen` and `found` of the keys. -/
theorem exists_observation (observe : Header → Status → (Addr → ℕ) → Obs) (small : H.κ ≤ s)
    (h : ∀ sk, Observable (S H.κ) (status known M H sk).known c (observe H (status known M H sk)))
    (gen : Key → Option ℕ) (found : PublicKey → Prop) :
    ∃ f, Queryable (cheap S (s + c)) c f ∧ ∀ O, CollisionFree S O H.κ → (look S known observe O M).gen = gen →
      (look S known observe O M).found = found → f (oracle S O) =
        (resolveWith S M (knownKeys known M) O H).map fun sk => observe H (status known M H sk) (session O H.κ sk) := by
  classical
  -- She imagines any tables `O₁` that fit what she has seen, and in which she finds the session.
  by_cases findable : ∃ O₁ sk₁, (look S known observe O₁ M).gen = gen ∧ (look S known observe O₁ M).found = found ∧
    resolveWith S M (knownKeys known M) O₁ H = some sk₁
  swap
  · refine ⟨_, .const none, fun O _ e₁ e₂ => ?_⟩
    cases e : resolveWith S M (knownKeys known M) O H
    exacts [rfl, absurd ⟨O, _, e₁, e₂, e⟩ findable]
  obtain ⟨O₁, sk₁, rfl, rfl, resolves⟩ := findable
  -- She makes her requests with the keys that she would know there.
  obtain ⟨f, few, correct⟩ := h sk₁
  let shown (j : Role) := if ⟨H.κ, j, sk₁ j⟩ ∈ knownKeys known M then some (sk₁ j) else none
  let read (r : Req) : Answer Ans → Ans := fun | .reply (some a) => a | _ => (S H.κ).serve ∅ r fun _ => 0
  have request (r : Req) (hr : (S H.κ).price r ≤ c) :
      Queryable (cheap S (s + c)) 1 fun O : Query Req → Answer Ans => read r (O (.ask H shown r)) :=
    (Queryable.query (ok := cheap S (s + c)) (q := Query.ask H shown r) (Nat.add_le_add small hr)).map (read r)
  refine ⟨_, ((few.through request).map some).of_le (Nat.mul_one c).le, fun O free gen found => ?_⟩
  -- These are the right keys in `O` as well.
  obtain ⟨sk, real, eve, same⟩ := resolves_alike free (fun k hk => by simpa [look, hk] using congrFun gen k)
    (fun pk a own key => ((congrFun found pk).mpr ⟨own, a, key⟩).2) resolves
  have st : status known M H sk = status known M H sk₁ := congrArg (Status.mk · _ _ _) (Set.ext fun j =>
    ⟨fun hj => by rwa [Set.mem_ofPred_eq, same j (.inr hj)], fun hj => by rwa [Set.mem_ofPred_eq, ← same j (.inl hj)]⟩)
  have roles : {j | shown j = some (sk j)} = (status known M H sk₁).known := Set.ext fun j => by
    simpa [shown, status] using same j ∘ Or.inl
  simp only [oracle, real, eve, Option.map_some, read, roles, st, correct]

/-- Eve looks at the keys, and then at each session that she has touched. -/
theorem exists_look (g : Key → ℕ) (observe : Header → Status → (Addr → ℕ) → Obs) (small : ∀ m ∈ M, m.item.Small s t)
    (h : ∀ H st, H.κ ≤ s → st.Few (M.length * (t + 1)) → Observable (S H.κ) st.known c (observe H st)) :
    ∃ f, Queryable (cheap S (s + c)) (M.length * (c + 3)) f ∧ ∀ O, (∀ k ∈ known, O (.gen k) = g k) →
      (∀ κ ≤ s, CollisionFree S O κ) → f (oracle S O) = look S known observe O M := by
  classical
  obtain ⟨keys, fewKeys, seesKeys⟩ := exists_keySight S known g observe small
  replace fewKeys := fewKeys.mono (ok' := cheap S (s + c)) (fun _ => Nat.le_add_right_of_le) le_rfl
  choose f few correct using fun H (hH : Touched M H) => exists_observation S known observe (hH.small small)
    fun sk => h H (status known M H sk) (hH.small small) (few_markedWords small H)
  have sessions (gen found) := (few_touched M).queryable
    (g := fun H O => if hH : Touched M H then f H hH gen found O else none)
    (fun H hH => (few H hH gen found).congr fun O => (dite_eq_left hH (t := fun hH => f H hH gen found O)).symm)
    fun H (hH : ¬Touched M H) _ _ => by simp only [dite_eq_right hH]
  refine ⟨_, (fewKeys.bind fun x => (sessions x.1 x.2).map (Sight.mk x.1 x.2)).of_le (le_of_eq (by ring)),
    fun O given free => ?_⟩
  simp only [seesKeys O given]
  refine Sight.ext rfl rfl (funext fun H => ?_)
  by_cases hH : Touched M H
  · exact (dite_eq_left hH).trans ((correct H hH _ _ O (free _ (hH.small small)) rfl rfl).trans (ite_eq_left hH).symm)
  · exact (dite_eq_right hH).trans (ite_eq_right hH).symm

end EvaluationWithoutOT
