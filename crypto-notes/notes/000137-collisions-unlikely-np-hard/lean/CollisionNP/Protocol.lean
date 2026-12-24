import CollisionNP.ArthurMerlin
import CollisionNP.Lottery

/-!
# The lottery as an Arthur-Merlin protocol

Arthur sends the lotteries of Construction 8.2 as affine maps, and Merlin replies with a whole run, which Arthur can check in
polynomial time. The gap between the two bounds of Lemma 8.3 is an inverse polynomial, and that is enough for AM.
-/

noncomputable section

namespace CollisionNP

open Complexity Finset

/-- Merlin sends all the tokens and states of a run in one reply. -/
theorem wins_iff {σ T : Type} (V : σ → T → σ → ℚ → Prop) (accept : σ → Prop) (d : ℕ) (path : List T) (start : σ)
    (g : Fin d → List T → ℚ) : Wins V accept d path start g ↔ ∃ (a : Fin d → T) (s : Fin (d + 1) → σ),
      s 0 = start ∧ accept (s (Fin.last d)) ∧
        ∀ j : Fin d, V (s j.castSucc) (a j) (s j.succ) (g j (path ++ (List.ofFn a).take (j + 1))) := by
  induction d generalizing path start with
  | zero => exact ⟨fun h => ⟨Fin.elim0, fun _ => start, rfl, h, fun j => j.elim0⟩, fun ⟨_, _, eq, h, _⟩ => eq ▸ h⟩
  | succ d ih =>
    simp only [Wins, ih]
    constructor
    · rintro ⟨a₀, _, proof, a, s, rfl, last, proofs⟩
      refine ⟨Fin.cons a₀ a, Fin.cons start s, rfl, last, Fin.cases ?_ fun j => ?_⟩
      · simpa [List.ofFn_succ] using proof
      · simpa [List.ofFn_succ, Fin.tail, Fin.castSucc_succ] using proofs j
    · rintro ⟨a, s, rfl, last, proofs⟩
      refine ⟨a 0, s (Fin.succ 0), ?_, fun j => a j.succ, fun j => s j.succ, rfl, last, fun j => ?_⟩
      · simpa [List.ofFn_succ] using proofs 0
      · simpa [List.ofFn_succ, Fin.tail, Fin.castSucc_succ] using proofs j.succ

variable {α : Type} {e : α → Tree} {σ τ : α → Type} [∀ a, Coded (σ a)] [∀ a, Coded (τ a)]

/-- Arthur can check the reply. -/
theorem provable_wins {V : ∀ a, σ a → List F2 → σ a → ℚ → Prop} {accept : ∀ a, σ a → Prop} {start : ∀ a, σ a}
    {d ℓ : α → ℕ} {g : ∀ a, Fin (d a) → List (Str (ℓ a)) → ℚ} (short : Bounded e σ) (hσ : Recognized e σ)
    (hstart : PTime e start) (haccept : PDec (ext e σ) fun x => accept x.1 x.2) (hd : PTime e d) (hℓ : PTime e ℓ)
    (hg : BTime (ext e fun a => Fin (d a) × List (Str (ℓ a))) fun x => g x.1 x.2.1 x.2.2)
    (hV : Provable (ext (ext e σ) fun x => List F2 × σ x.1 × Binary ℚ) fun y => V y.1.1 y.1.2 y.2.1 y.2.2.1 y.2.2.2.val) :
    Provable e fun a => Wins (fun s t => V a s (List.ofFn t)) (accept a) (d a) [] (start a) (g a) := by
  obtain ⟨U, hU, eq⟩ : ∃ U : ∀ a, σ a → List F2 → σ a → Binary ℚ → Prop,
      (Provable (ext (ext e σ) fun x => List F2 × σ x.1 × Binary ℚ) fun y => U y.1.1 y.1.2 y.2.1 y.2.2.1 y.2.2.2) ∧
      ∀ a s t s' v, V a s t s' v = U a s t s' ⟨v⟩ := ⟨fun a s t s' v => V a s t s' v.val, hV, fun _ _ _ _ _ => rfl⟩
  simp only [wins_iff, eq, List.nil_append]
  polytime

/-- With these parameters, the bounds of Lemma 8.3 leave a gap from `3 / (100 n)` to `4 / (100 n)`. -/
theorem lottery_gap {d n η : ℝ} (nonneg : 0 ≤ d) (one : 1 ≤ n) (few : d + 1 ≤ 2 * n) (small : η ≤ 2 / (200 * n ^ 2)) :
    (3 + 1) / (100 * n) ≤ (1 / 2 - d * η) / (d + 1) ∧ 1 / (100 * n) + d * η ≤ 3 / (100 * n) := by
  have pos : 0 < n := by linarith
  have loss : d * η ≤ 2 / (100 * n) := calc
    _ ≤ d * (2 / (200 * n ^ 2)) := mul_le_mul_of_nonneg_left small nonneg
    _ ≤ 2 * n * (2 / (200 * n ^ 2)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by field_simp; ring
  refine ⟨?_, (add_le_add le_rfl loss).trans_eq (by ring)⟩
  have quarter : d * η ≤ 1 / 4 := loss.trans ((div_le_iff₀ (by positivity)).2 (by linarith))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [mul_le_mul_of_nonneg_right quarter pos.le]

/-- With `ℓ + E` bits in a ticket, rounding the weights of all tokens of `ℓ` bits loses at most `1 / E`. -/
theorem rounding_le (ℓ : ℕ) {E : ℕ} (pos : 0 < E) : Fintype.card (Str ℓ) * (1 / 2 ^ (ℓ + E) : ℝ) ≤ 1 / E := calc
  _ = (1 / 2 ^ E : ℝ) := by
    rw [show Fintype.card (Str ℓ) = 2 ^ ℓ by simp, pow_add]
    push_cast
    field_simp
  _ ≤ _ := one_div_le_one_div_of_le (Nat.cast_pos.2 pos) (by exact_mod_cast Nat.lt_two_pow_self.le)

/-- A process of fewer than `2 n` steps with certified samplers. Merlin can prove that it accepts with probability at least
`1 / 2`, and he cannot if that probability is well below `1 / n`. -/
theorem amProvable_of_sampler {step : ∀ a, σ a → Law (σ a)} {start : ∀ a, σ a} {accept possible : ∀ a, σ a → Prop}
    {d n : α → ℕ} (short : Bounded e σ) (hσ : Recognized e σ) (hstart : PTime e start)
    (haccept : PDec (ext e σ) fun x => accept x.1 x.2) (hd : PTime e d) (hn : PTime e n) (few : ∀ a, d a + 1 ≤ 2 * n a)
    (begins : ∀ a, possible a (start a)) (closed : ∀ a s, possible a s → ∀ s' ∈ (step a s).support, possible a s')
    (h : HasSampler (ext e σ) (fun x => step x.1 x.2) (fun x => 1 / (200 * n x.1 ^ 2 : ℕ)) fun x => possible x.1 x.2) :
    AMProvable e (fun a => 1 / 2 ≤ acceptProb (step a) (accept a) (d a) (start a))
      fun a => acceptProb (step a) (accept a) (d a) (start a) ≤ 1 / (100 * n a) := by
  obtain ⟨V, ℓ₀, hV, hℓ₀, certified⟩ := h
  -- A token has `ℓ` bits, the code of a path at most `m`, and a ticket `β`.
  obtain ⟨ℓ, hℓ, le⟩ := exists_uniform_bound hℓ₀ short
  obtain ⟨m₁, hm₁, fits₁⟩ := SmallIf.length_le (β := fun a => Str (ℓ a)) hd.pbound (by ptime)
  obtain ⟨m, hm, fits₂⟩ := hm₁.exists_ptime
  obtain ⟨β, hβ, eq⟩ : ∃ β : α → ℕ, PTime e β ∧ ∀ a, β a = ℓ a + 200 * n a ^ 2 := ⟨_, by ptime, fun _ => rfl⟩
  let H (a : α) := law fun (key : Key (m a) (β a)) (path : List (Str (ℓ a))) => ticket key path
  have lottery (a : α) : IsLottery (H a) {path | path.length ≤ d a} (1 / 2 ^ β a) :=
    have fits (path : List (Str (ℓ a))) (h : path.length ≤ d a) : codeLength path ≤ m a :=
      (codeLength_eq _).trans_le ((fits₁ a path h).trans (fits₂ a))
    have ⟨above, below, indep⟩ := isLottery_ticket (List (Str (ℓ a))) (m a) (β a)
    ⟨above, below, fun z h z' h' => indep z (fits z h) z' (fits z' h')⟩
  let U (a : α) (s : σ a) (t : Str (ℓ a)) := V ⟨a, s⟩ (List.ofFn t)
  have C (a : α) : Certifies (U a) (step a) (possible a) (1 / (200 * n a ^ 2 : ℕ)) :=
    ⟨closed a, fun s hs => Classical.choice (certified ⟨a, s⟩ hs (ℓ a) (le _))⟩
  have pos (a : α) : 0 < n a := by have := few a; omega
  have gap (a : α) {η : ℝ} (h : η ≤ 1 / (200 * n a ^ 2 : ℕ)) :=
    lottery_gap (d := d a) (n := n a) (η := 1 / (200 * n a ^ 2 : ℕ) + η) (Nat.cast_nonneg _) (by exact_mod_cast pos a)
      (by exact_mod_cast few a) ((add_le_add le_rfl h).trans_eq (by push_cast; ring))
  have same (a : α) (E) : ((H a).iid (Fin (d a))).pr E =
      ((unif (Key (m a) (β a))).iid (Fin (d a))).pr fun keys => E fun j => ticket (keys j) :=
    congrArg (Law.pr · E) (Law.pi_map ..)
  refine .of_gap (μ := fun a => (unif (Key (m a) (β a))).iid (Fin (d a))) (j := fun _ => 3) (d := fun a => 100 * n a)
    (q := fun a keys => Wins (U a) (accept a) (d a) [] (start a) fun j => ticket (keys j)) (by ptime [PSpace.matrix]) ?_
    (.const 3) (by ptime) (fun a => by have := pos a; omega) (fun a likely => ?_) fun a unlikely => ?_
  · have down : PTree (ext e fun a => Fin (d a) → Key (m a) (β a)) fun x => e x.1 := ptree_ext
    exact provable_wins (α := Σ a, Fin (d a) → Key (m a) (β a)) (σ := fun x => σ x.1) (ℓ := fun x => ℓ x.1)
      (d := fun x => d x.1) (V := fun x s => V ⟨x.1, s⟩) (accept := fun x => accept x.1) (g := fun x j => ticket (x.2 j))
      (short.pull _ down) (hσ.pull _ down) hstart.weaken (haccept.pull _ (down.ext_map σ)) hd.weaken hℓ.weaken (by ptime)
      (hV.pull _ ((down.ext_map σ).ext_map fun x => List F2 × σ x.1 × Binary ℚ))
  · refine le_trans ?_ (((C a).le_pr_wins (accept a) (lottery a) (begins a)).trans_eq (same ..))
    refine le_trans (by norm_num) (le_trans (gap a (eq a ▸ rounding_le (ℓ a) (by have := pos a; positivity))).1 ?_)
    exact div_le_div_of_nonneg_right (sub_le_sub_right likely _) (by positivity)
  · refine ((same ..).ge.trans ((C a).pr_wins_le (accept a) (lottery a) (d a) [] (begins a))).trans ?_
    have := (gap a (η := 0) (by positivity)).2
    push_cast at this ⊢
    linarith

/-- Two samplers, for two kinds of state, are one sampler. -/
theorem HasSampler.sum {γ : α → Type} [∀ a, Coded (γ a)] {D : ∀ a, σ a ⊕ τ a → Law (γ a)} {valid : ∀ a, σ a ⊕ τ a → Prop}
    {ε : α → ℝ} (shortσ : Bounded e σ) (shortτ : Bounded e τ)
    (h₁ : HasSampler (ext e σ) (fun x => D x.1 (.inl x.2)) (fun x => ε x.1) fun x => valid x.1 (.inl x.2))
    (h₂ : HasSampler (ext e τ) (fun x => D x.1 (.inr x.2)) (fun x => ε x.1) fun x => valid x.1 (.inr x.2)) :
    HasSampler (ext e fun a => σ a ⊕ τ a) (fun x => D x.1 x.2) (fun x => ε x.1) fun x => valid x.1 x.2 := by
  obtain ⟨V₁, ℓ₁, hV₁, hℓ₁, certified₁⟩ := h₁
  obtain ⟨V₂, ℓ₂, hV₂, hℓ₂, certified₂⟩ := h₂
  obtain ⟨b₁, hb₁, le₁⟩ := hℓ₁.exists_forall_le shortσ
  obtain ⟨b₂, hb₂, le₂⟩ := hℓ₂.exists_forall_le shortτ
  refine ⟨fun x l c v => (∃ s, x.2.getLeft? = some s ∧ V₁ ⟨x.1, s⟩ l c v) ∨ ∃ t, x.2.getRight? = some t ∧ V₂ ⟨x.1, t⟩ l c v,
    fun x => b₁ x.1 + b₂ x.1, ?_, (hb₁.add hb₂).pull _ ptree_ext, ?_⟩
  · let Input := Σ x : Σ a, σ a ⊕ τ a, List F2 × γ x.1 × Binary ℚ
    refine .or (PIn.exists_eq_some (by ptime) ?_) (PIn.exists_eq_some (by ptime) ?_)
    · exact hV₁.pull (fun z : Σ y : Input, σ y.1.1 => ⟨⟨z.1.1.1, z.2⟩, z.1.2⟩)
        ((PTree.self.fst.fst.fst.node PTree.self.snd).node PTree.self.fst.snd)
    · exact hV₂.pull (fun z : Σ y : Input, τ y.1.1 => ⟨⟨z.1.1.1, z.2⟩, z.1.2⟩)
        ((PTree.self.fst.fst.fst.node PTree.self.snd).node PTree.self.fst.snd)
  · rintro ⟨a, s | t⟩ h ℓ large
    · obtain ⟨S⟩ := certified₁ ⟨a, s⟩ h ℓ ((le₁ _).trans ((Nat.le_add_right ..).trans large))
      exact ⟨S.congr (by simp)⟩
    · obtain ⟨S⟩ := certified₂ ⟨a, t⟩ h ℓ ((le₂ _).trans ((Nat.le_add_left ..).trans large))
      exact ⟨S.congr (by simp)⟩

/-- The process that takes a first step and a second step in turn. -/
def alternate {σ τ : Type} (first : σ → Law τ) (second : τ → Law σ) : σ ⊕ τ → Law (σ ⊕ τ)
  | .inl s => (first s).map .inr
  | .inr t => (second t).map .inl

theorem steps_alternate {σ τ : Type} (first : σ → Law τ) (second : τ → Law σ) (s : σ) (Q : ℕ) :
    (Law.pure (.inl s)).steps (alternate first second) (2 * Q) =
      ((Law.pure s).steps (fun s => (first s).bind second) Q).map .inl := by
  induction Q with
  | zero => rfl
  | succ Q ih =>
    rw [Nat.mul_succ, Law.steps_succ, Law.steps_succ, ih]
    rfl

/-- A process of `Q` rounds, each made of two steps with certified samplers. Merlin can prove that it accepts with
probability at least `1 / 2`, and he cannot if that probability is well below `1 / Q`. -/
theorem amProvable_of_two_samplers {first : ∀ a, σ a → Law (τ a)} {second : ∀ a, τ a → Law (σ a)} {start : ∀ a, σ a}
    {accept : ∀ a, σ a → Prop} {Q : α → ℕ} (shortσ : Bounded e σ) (hσ : Recognized e σ) (shortτ : Bounded e τ)
    (hτ : Recognized e τ) (hstart : PTime e start) (haccept : PDec (ext e σ) fun x => accept x.1 x.2) (hQ : PTime e Q)
    (h₁ : HasSampler (ext e σ) (fun x => first x.1 x.2) fun x => 1 / (200 * (Q x.1 + 1) ^ 2 : ℕ))
    (h₂ : HasSampler (ext e τ) (fun x => second x.1 x.2) (fun x => 1 / (200 * (Q x.1 + 1) ^ 2 : ℕ))
      fun x => ∃ s, x.2 ∈ (first x.1 s).support) :
    let p (a : α) := ((Law.pure (start a)).steps (fun s => (first a s).bind (second a)) (Q a)).pr (accept a)
    AMProvable e (fun a => 1 / 2 ≤ p a) fun a => p a ≤ 1 / (100 * (Q a + 1)) := by
  intro p
  let possible (a : α) : σ a ⊕ τ a → Prop := Sum.elim (fun _ => True) fun t => ∃ s, t ∈ (first a s).support
  have sampler := HasSampler.sum (D := fun a => alternate (first a) (second a)) (valid := possible)
    (ε := fun a => 1 / (200 * (Q a + 1) ^ 2 : ℕ)) shortσ shortτ
    (h₁.map (shortτ.pull _ ptree_ext) (hτ.pull _ ptree_ext) (.inr .var))
    (h₂.map (shortσ.pull _ ptree_ext) (hσ.pull _ ptree_ext) (.inl .var))
  have closed (a : α) : ∀ u, possible a u → ∀ u' ∈ (alternate (first a) (second a) u).support, possible a u' := by
    rintro (s | t) - _ next <;> obtain ⟨_, mem, rfl⟩ := Law.mem_support_map.1 next
    exacts [⟨s, mem⟩, trivial]
  have same (a : α) :
      acceptProb (alternate (first a) (second a)) (Sum.elim (accept a) fun _ => False) (2 * Q a) (.inl (start a)) = p a := by
    rw [acceptProb, steps_alternate]
    rfl
  have protocol := amProvable_of_sampler (e := e) (σ := fun a => σ a ⊕ τ a) (start := fun a => .inl (start a))
    (accept := fun a => Sum.elim (accept a) fun _ => False) (d := fun a => 2 * Q a) (n := fun a => Q a + 1)
    (shortσ.sum shortτ) (hσ.sum hτ) (by ptime) (by ptime) (by ptime) (by ptime) (fun _ => by omega) (possible := possible)
    (fun _ => trivial) closed sampler
  simpa only [same, Nat.cast_add, Nat.cast_one] using protocol

end CollisionNP
