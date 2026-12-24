import Vrf.Vole.Statement.Endings
import Vrf.Vole.Proof.ExplainAlg
/-! # Pins: the simulator's state, the points it programs, and what counts as a guess -/
noncomputable section
namespace Vrf.Vole
open Classical Common Gadget Shape
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {St W K : Type}

section Any
variable {Z : Type} {V : Z → Type} (O : Ops R Z V) (F : Faker O) (U : Outer R St W K) (once : Prop) (t : ℕ)
/-- The state lists the simulated proofs. The newest plan that names a point answers it, and a statement is simulated from
its made-up messages, or gets its earlier proof again where the prover runs once. -/
theorem pin_simulator : let Γ := O.system F U once t
    (Γ.once ↔ once) ∧ Γ.secret = U.secret ∧ Γ.start = ([] : List (St × Option (O.Made F))) ∧ (∀ z, Γ.set [] z = none) ∧
    (∀ s l z, Γ.set ((s, none) :: l) z = Γ.set l z) ∧
    (∀ s m l z, Γ.set ((s, some m) :: l) z = (F.install m.plan m.h z).or (Γ.set l z)) ∧
    (∀ s (l : List (St × Option (O.Made F))), (¬ once ∨ ∀ y ∈ l, U.st y.1 ≠ U.st s) → Γ.simulate s l = do
      let m ← O.fake F (U.st s, ← sample (U.fake s)); pure (m.map (·.π), (s, m) :: l)) ∧
    ∀ s s' m l, once → U.st s' = U.st s → Γ.simulate s ((s', m) :: l) = pure (m.map (·.π), (s', m) :: l) := by
  refine ⟨.rfl, rfl, rfl, fun _ => rfl, fun _ _ _ => rfl, fun s m l z => ?_, fun s l h => ?_, fun s s' m l o e => ?_⟩
  · simp only [Ops.system, List.findSome?_cons, Option.bind_some]; cases F.install m.plan m.h z <;> rfl
  · have : l.find? (fun y => decide (once ∧ U.st y.1 = U.st s)) = none :=
      List.find?_eq_none.2 fun y hy k => h.elim (· (of_decide_eq_true k).1) (· y hy (of_decide_eq_true k).2)
    simp only [Ops.system, this]
  · simp only [Ops.system, List.find?_cons, o, e, and_self, decide_true]
/-- A guess names a simulated proof, and is what the form reads from the query beside that proof. After one proof these are all,
up to the first t. -/
theorem pin_guess : let Γ := O.system F U once t
    (∀ (l : List (St × Option (O.Made F))) z s k, (s, k) ∈ Γ.guess l z →
      ∃ m δ, (s, some m) ∈ l ∧ δ ∈ F.guess m.σ m.π m.note z ∧ U.proj δ = some k) ∧
    ∀ s m z, Γ.guess [(s, some m)] z = (((F.guess m.σ m.π m.note z).filterMap U.proj).map (s, ·)).take t := by
  refine ⟨fun l z s k h => ?_, fun s m z => by simp only [Ops.system, List.flatMap_singleton, Option.elim_some]⟩
  obtain ⟨⟨s', _ | m⟩, hy, h⟩ := List.mem_flatMap.1 (List.mem_of_mem_take h)
  · cases h
  · obtain ⟨k', h, e⟩ := List.mem_map.1 h
    obtain ⟨δ, a, b⟩ := List.mem_filterMap.1 h
    cases e; exact ⟨m, δ, hy, a, b⟩
/-- The noted labels are those that the verifier hashes. -/
theorem pin_labels (g σ π f q) (h : val g (O.recover σ π) = some (f, q)) : ∃ r, val g (O.labels σ π) = label r ∧
    q = tags r fun e => val g (O.hash σ f.1 e (label r e)) + form e π.later.c • π.garbled e := by
  simp only [Ops.recover, Ops.labels, val_bind] at h ⊢
  rcases e : val g (O.T.regrow σ π.later.c π.opening) with _ | s <;> rw [e] at h
  · cases h
  · simp only [val_bind, val_pure, val_all] at h ⊢
    cases h; exact ⟨_, rfl, rfl⟩
end Any

section Hashed
variable {X : Space (S := S)} {T : Trees S (Pt.Ans (R := R) (X := X)) X.Salt} {e C sa co} (d n short op path)
/-- A query under the salt of the proof is a guess if it asks for derived coins, or for a label, or lies on the hidden path. The plan
answers the counters at the last digest of the proof, and nothing else. -/
theorem pin_hashed : let F : Faker (hashed T e C sa co) := hashedFaker d n short op path
    F.note = Ops.labels _ ∧ F.opening = op ∧ (∀ p h (z : Pt R X) v, F.install p h z = some v →
      (∃ i, z = .grind (d h) i ∧ HEq v (p i).1) ∨ ∃ i, z = .delta (d h) i ∧ HEq v (p i).2) ∧
    ∀ σ π l z v δ, δ ∈ F.guess σ π l ⟨z, v⟩ ↔ ((∃ s, z = .coins s σ δ) ∧ ∃ r, co = .derived r) ∨ (∃ t k, z = .label σ t k (δ + l k)) ∨
      (z matches .coins .. | .label ..) = false ∧ δ ∈ path σ π.opening π.later.c z := by
  refine ⟨rfl, rfl, fun p h z v k => ?_, fun σ π l z v δ => ?_⟩
  · cases z <;> simp only [hashedFaker, Option.ite_none_right_eq_some, Option.some.injEq, reduceCtorEq] at k
    · exact .inl ⟨_, by rw [k.1], heq_of_eq k.2.symm⟩
    · exact .inr ⟨_, by rw [k.1], heq_of_eq k.2.symm⟩
  · cases z
    case coins s σ' x =>
      simp only [hashedFaker, List.mem_ite_nil_right, List.mem_singleton, reduceCtorEq, exists_false, false_and, or_false]
      exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨⟨s, by rw [a, c]⟩, by cases co <;> first | exact ⟨_, rfl⟩ | cases b⟩,
        fun ⟨⟨_, a⟩, _, b⟩ => by cases a; subst b; exact ⟨⟨rfl, rfl⟩, rfl⟩⟩
    case label σ' t k x =>
      simp only [hashedFaker, List.mem_ite_nil_right, List.mem_singleton, reduceCtorEq, exists_false, false_and, or_false, false_or]
      exact ⟨fun ⟨a, b⟩ => ⟨t, k, by rw [a, b, add_cancel2]⟩, fun ⟨_, _, a⟩ => by cases a; exact ⟨rfl, (add_cancel2 ..).symm⟩⟩
    all_goals simp only [hashedFaker, reduceCtorEq, exists_false, false_and, false_or, true_and]
end Hashed

/-- **What the simulators of the slim proof count as a guess.** δ plus the siblings above a hidden node or leaf is that node or leaf. -/
theorem pin_leanGuess (F : LeanForm) (μ : Ending F.X) (σ π l z v δ) : δ ∈ (F.fakerAt μ).guess σ π l ⟨z, v⟩ ↔
    ((∃ s, z = .coins s σ δ) ∧ ∃ r, F.co = .derived r) ∨ (∃ t k, z = .label σ t k (δ + l k)) ∨
    (∃ p : F.G.Inner, z = .node σ ⟨p.1, p.2, F.G.path π.later.c p⟩ (δ + above F.G π.opening p.1 (p.2 + 1))) ∨
    ∃ i, z = .leaf σ i (part π.later.c i) (δ + above F.G π.opening i (F.G.n i + 1)) := by
  show δ ∈ (leanFaker F.G F.z (μ.chain (S := F.S) F.R) id rfl F.sa F.co).guess σ π l ⟨z, v⟩ ↔ _
  unfold leanFaker
  refine ((pin_hashed _ _ _ _ _).2.2.2 σ π l z v δ).trans (or_congr_right (or_congr_right ?_))
  cases z
  case node σ' p x =>
    obtain ⟨i, t, p⟩ := p
    simp only [List.mem_ite_nil_right, List.mem_singleton, reduceCtorEq, exists_false, or_false, true_and]
    exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨⟨i, t⟩, by rw [a, funext b, c]; exact congrArg _ (add_cancel2 ..).symm⟩,
      fun ⟨⟨_, _⟩, a⟩ => by cases a; exact ⟨⟨rfl, fun _ => rfl⟩, (add_cancel2 ..).symm⟩⟩
  case leaf σ' i j x =>
    simp only [List.mem_ite_nil_right, List.mem_singleton, reduceCtorEq, exists_false, false_or, true_and]
    exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨i, by rw [a, b, c]; exact congrArg _ (add_cancel2 ..).symm⟩,
      fun ⟨_, a⟩ => by cases a; exact ⟨⟨rfl, rfl⟩, (add_cancel2 ..).symm⟩⟩
  all_goals simp only [reduceCtorEq, exists_false, List.not_mem_nil, and_false, or_false]
/-- On one tree the coins and the labels alone count. -/
theorem pin_wholeGuess (F : Whole) (μ : Ending F.X) (σ π l z v δ) : δ ∈ (F.fakerAt μ).guess σ π l ⟨z, v⟩ ↔
    ((∃ s, z = .coins s σ δ) ∧ ∃ r, F.co = .derived r) ∨ ∃ t k, z = .label σ t k (δ + l k) := by
  show δ ∈ (wholeFaker F.G F.z F.tree F.cap (μ.chain (S := F.S) F.R) id rfl F.sa F.co).guess σ π l ⟨z, v⟩ ↔ _
  unfold wholeFaker
  exact ((pin_hashed _ _ _ _ _).2.2.2 σ π l z v δ).trans (or_congr_right (or_iff_left fun h => List.not_mem_nil h.2))
end Vrf.Vole
