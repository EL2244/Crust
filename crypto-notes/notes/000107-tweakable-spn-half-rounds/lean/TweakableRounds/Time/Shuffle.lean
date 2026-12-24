import TweakableRounds.Time.Circuits

/-!
# Sampling a permutation lazily, by a circuit

This is the Fisher–Yates shuffle, run from both sides and one step for each query. The circuit remembers two permutations `A` and `B`,
as products of transpositions. They list the outputs and the inputs of the entries drawn so far, at a set `T` of positions that does
not depend on the queries. Given its memory, the permutation that it plays is `A ρ B⁻¹`, for a uniform `ρ` that fixes `T`.

The sampling is exact. A repeated query also draws an entry, so that the law of the next coin is known in advance.
-/

noncomputable section
namespace TweakableRounds.Shuffle
open Complexity Cryptography Equiv Finset

variable {X σ : Type} [DecidableEq X] {T : Finset X} {a : X} {ρ g : Perm X} {j : ℕ}

/-- The query `x` stands at the position `B⁻¹ x`. If that is an old position, it has its answer already. Otherwise it moves to the new
position `a`, and is answered from the position `u` that the coin names. The result is the position that moves to `a`, and the answer. -/
def reply (T : Finset X) (a u : X) (A B : Perm X) (x : X) : X × X :=
  Prod.map id A (if B⁻¹ x ∈ T then (a, B⁻¹ x) else (B⁻¹ x, u))

section Law
variable [Fintype X]

/-! ## The law of the permutation -/

/-- A uniform permutation among those that fix each point of `T`. -/
def fixing (T : Finset X) : Law (Perm X) := (unif (Perm X)).cond fun ρ => ∀ x ∈ T, ρ x = x

/-- A uniform permutation among those that map `B z` to `A z` for each position `z` in `T`. -/
def completion (T : Finset X) (A B : Perm X) : Law (Perm X) := (fixing T).map fun ρ => A * ρ * B⁻¹

private theorem possible (T : Finset X) : 0 < (unif (Perm X)).pr fun ρ => ∀ x ∈ T, ρ x = x := pr_unif_pos ⟨1, fun _ _ => rfl⟩

theorem fixes_of_mem (h : ρ ∈ (fixing T).support) : ∀ x ∈ T, ρ x = x := ((Law.mem_support_cond (possible T)).1 h).2

private theorem ex_fixing_equiv (f : Perm (Perm X)) (keeps : ∀ ρ, ∀ x ∈ T, f ρ x = x ↔ ρ x = x) (φ : Perm X → ℝ) :
    ((fixing T).ex fun ρ => φ (f ρ)) = (fixing T).ex φ := by
  simp only [fixing, Law.ex_cond (possible T)]
  rw [← ex_unif_equiv f fun ρ => if ∀ x ∈ T, ρ x = x then φ ρ else 0]
  simp only [fun ρ => forall₂_congr (keeps ρ)]

theorem ex_fixing_mul_left (h : ∀ x ∈ T, g x = x) (φ : Perm X → ℝ) : ((fixing T).ex fun ρ => φ (g * ρ)) = (fixing T).ex φ :=
  ex_fixing_equiv (Equiv.mulLeft g) (fun _ x hx => g.injective.eq_iff' (h x hx)) φ

theorem ex_fixing_mul_right (h : ∀ x ∈ T, g x = x) (φ : Perm X → ℝ) : ((fixing T).ex fun ρ => φ (ρ * g)) = (fixing T).ex φ :=
  ex_fixing_equiv (Equiv.mulRight g) (fun ρ x hx => by simp [h x hx]) φ

/-- Inverting the permutation exchanges the two lists. -/
theorem ex_completion_inv (A B : Perm X) (φ : Perm X → ℝ) : ((completion T B A).ex fun π => φ π⁻¹) = (completion T A B).ex φ := by
  refine .trans ?_ (ex_fixing_equiv (Equiv.inv _) (fun ρ _ _ => ρ.symm_apply_eq.trans eq_comm) fun ρ => φ (A * ρ * B⁻¹))
  simp [completion, mul_assoc]

/-- One step of the shuffle: draw the image of `a`, and then the rest. -/
theorem ex_fixing_insert (a : X) (φ : Perm X → ℝ) :
    (fixing T).ex φ = (fixing T).ex fun coin => (fixing (insert a T)).ex fun ρ => φ (swap a (coin a) * ρ) := calc
  _ = (fixing (insert a T)).ex fun ρ => (fixing T).ex fun coin => φ (coin * ρ) :=
    .symm <| (Law.ex_congr_support _ fun ρ hρ =>
      ex_fixing_mul_right (fun x hx => fixes_of_mem hρ x (mem_insert_of_mem hx)) φ).trans (Law.ex_const _ _)
  _ = _ := (Law.ex_comm ..).trans <| Law.ex_congr_support _ fun coin hcoin => by
    have fixes : ∀ x ∈ insert a T, (swap a (coin a) * coin) x = x := fun x hx => by
      have := fixes_of_mem hcoin x
      have := coin.injective (a₁ := x) (a₂ := a)
      rw [Perm.mul_apply, swap_apply_def]
      grind
    simpa [← mul_assoc] using ex_fixing_mul_left fixes fun ρ => φ (swap a (coin a) * ρ)

/-- **The reply has the right law,** jointly with the whole permutation. The position `a` is new unless none is left. -/
theorem ex_completion_apply (new : a ∈ T → ∀ z, z ∈ T) (A B : Perm X) (x : X) (φ : Perm X → X → ℝ) :
    ((completion T A B).ex fun π => φ π (π x)) = (fixing T).ex fun coin =>
      (completion (insert a T) (A * swap a (coin a)) (B * swap a (reply T a (coin a) A B x).1)).ex
        fun π => φ π (reply T a (coin a) A B x).2 := by
  simp only [completion, Law.ex_map, reply, Perm.mul_apply]
  generalize B⁻¹ x = z
  by_cases old : z ∈ T
  · refine (ex_fixing_insert a _).trans (Law.ex_congr_support _ fun coin hcoin => Law.ex_congr_support _ fun ρ hρ => ?_)
    have stays : swap a (coin a) z = z := by
      have := fixes_of_mem hcoin z old
      have := coin.injective (a₁ := z) (a₂ := a)
      grind
    simp [old, fixes_of_mem hρ z (mem_insert_of_mem old), stays, mul_assoc, ← Perm.one_def]
  · rw [← ex_fixing_mul_right (g := swap a z) fun y hy => swap_apply_of_ne_of_ne (by grind) (by grind)]
    refine (ex_fixing_insert a _).trans (Law.ex_congr _ fun coin => Law.ex_congr_support _ fun ρ hρ => ?_)
    simp [old, fixes_of_mem hρ a (mem_insert_self a T), mul_assoc]

end Law

/-! ## The circuit -/

variable [Bits X] [Faithful X] [Bits σ] {A B : σ → Perm X}

/-- From the memory `s`, the permutation `A s` and its inverse are as cheap to evaluate as `j` transpositions. -/
structure Stored (j : ℕ) (A : σ → Perm X) : Prop where
  forward : HasCirc (fun p : σ × X => A p.1 p.2) (10 * len X * j)
  backward : HasCirc (fun p : σ × X => (A p.1)⁻¹ p.2) (10 * len X * j)

theorem Stored.mul_swap (h : Stored j A) (a : X) {u : X × X → X} (free : IsProj u) :
    Stored (j + 1) fun s : σ × X × X => A s.1 * swap a (u s.2) := by
  have wire {f : X × X → X} (free : IsProj f) : HasCirc f 0 := free.hasCirc
  have transpose : HasCirc (fun p : X × X => swap a p.1 p.2) (10 * len X) :=
    (((wire IsProj.id.snd).decideEq (wire (.const a))).ifThenElse (wire IsProj.id.fst)
      (((wire IsProj.id.snd).decideEq (wire IsProj.id.fst)).ifThenElse (wire (.const a)) (wire IsProj.id.snd))).mono (by omega)
  have new : HasCirc (fun p : (σ × X × X) × X => u p.1.2) 0 := (free.comp IsProj.id.fst.snd).hasCirc
  have old : HasCirc (fun p : (σ × X × X) × X => p.1.1) 0 := IsProj.id.fst.fst.hasCirc
  have input : HasCirc (fun p : (σ × X × X) × X => p.2) 0 := IsProj.id.snd.hasCirc
  constructor
  · exact (h.forward.comp (old.prodMk (transpose.comp (new.prodMk input)))).mono (by simp [Nat.mul_succ])
  · exact ((transpose.comp (new.prodMk (h.backward.comp (old.prodMk input)))).mono (by grind)).congr (by simp)

theorem hasCirc_reply (few : #T ≤ j) (a u : X) (hA : Stored j A) (hB : Stored j B) :
    HasCirc (fun p : σ × X => reply T a u (A p.1) (B p.1) p.2) (28 * len X * j) := by
  have search (T : Finset X) : HasCirc (fun z => if z ∈ T then (a, z) else (z, u)) (8 * len X * #T) := by
    induction T using Finset.induction_on with
    | empty => exact (IsProj.id.prodMk (.const u)).hasCirc.congr (by simp)
    | insert y T fresh ih =>
      refine ((((IsProj.id.hasCirc (s := 0)).decideEq ((IsProj.const y).hasCirc (s := 0))).ifThenElse
        (((IsProj.const a).prodMk .id).hasCirc (s := 0)) ih).mono ?_).congr fun z => by by_cases z = y <;> simp [*]
      rw [card_insert_of_notMem fresh, len_prod]
      grind
  have positions := ((search T).mono (Nat.mul_le_mul_left _ few)).comp hB.backward
  exact (positions.share ((IsProj.id.snd.fst.hasCirc (s := 0)).prodMk
    (hA.forward.comp_proj (IsProj.id.fst.fst.prodMk IsProj.id.snd.snd)))).mono (by grind)

variable [Fintype X]

/-- The memory `s` holds at most `j` entries, and `ν s` is the law of a uniform permutation that has them. -/
def Memory (j : ℕ) (ν : σ → Law (Perm X)) : Prop :=
  ∃ (T : Finset X) (A B : σ → Perm X), #T ≤ j ∧ Stored j A ∧ Stored j B ∧ ν = fun s => completion T (A s) (B s)

theorem memory_empty (j : ℕ) : Memory j fun _ : Unit => unif (Perm X) :=
  have one : Stored j fun _ : Unit => (1 : Perm X) := ⟨IsProj.id.snd.hasCirc, IsProj.id.snd.hasCirc⟩
  ⟨∅, _, _, by simp, one, one, by simp [completion, fixing]⟩

/-- **One query.** A random circuit reads the memory and the query, and returns two more positions to remember and the answer. -/
theorem Memory.step {ν : σ → Law (Perm X)} [Nonempty X] (h : Memory j ν) :
    ∃ (ν' : σ × X × X → Law (Perm X)) (step : Law (σ × Bool × X → (X × X) × X)),
      Memory (j + 1) ν' ∧ (∀ f ∈ step.support, HasCirc f (len X * (56 * j + 9))) ∧ ∀ s query (φ : Perm X → X → ℝ),
        ((ν s).ex fun π => φ π (bothWays π query)) =
          step.ex fun f => (ν' (s, (f (s, query)).1)).ex fun π => φ π (f (s, query)).2 := by
  obtain ⟨T, A, B, few, hA, hB, rfl⟩ := h
  obtain ⟨a, new⟩ : ∃ a, a ∈ T → ∀ z, z ∈ T := by
    by_cases full : ∀ z, z ∈ T
    exacts [⟨Classical.arbitrary X, fun _ => full⟩, (not_forall.1 full).imp fun _ h mem => (h mem).elim]
  refine ⟨_, (fixing T).map fun coin p =>
      if p.2.1 then Prod.map (coin a, ·) id (reply T a (coin a) (A p.1) (B p.1) p.2.2)
      else Prod.map (·, coin a) id (reply T a (coin a) (B p.1) (A p.1) p.2.2),
    ⟨insert a T, _, _, (card_insert_le a T).trans (by omega), hA.mul_swap a IsProj.id.fst, hB.mul_swap a IsProj.id.snd, rfl⟩,
    fun f hf => ?_, ?_⟩
  · obtain ⟨coin, -, rfl⟩ := Law.mem_support_map.1 hf
    have input : IsProj fun p : σ × Bool × X => (p.1, p.2.2) := by fun_prop
    have left : IsProj fun p : X × X => ((coin a, p.1), p.2) := by fun_prop
    have right : IsProj fun p : X × X => ((p.1, coin a), p.2) := by fun_prop
    refine (HasCirc.ifThenElse (u := 0) (by simpa using IsProj.id.snd.fst.hasCirc)
      (left.comp_circ ((hasCirc_reply few a (coin a) hA hB).comp_proj input))
      (right.comp_circ ((hasCirc_reply few a (coin a) hB hA).comp_proj input))).mono ?_
    simp only [len_prod]
    grind
  · rintro s ⟨_ | _, x⟩ φ
    · exact (ex_completion_inv ..).symm.trans ((ex_completion_apply new (B s) (A s) x fun π => φ π⁻¹).trans
        (Law.ex_congr (fixing T) fun coin => ex_completion_inv _ _ fun π => φ π (reply T a (coin a) (B s) (A s) x).2))
    · exact ex_completion_apply new (A s) (B s) x φ

end TweakableRounds.Shuffle
