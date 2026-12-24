import CollisionNP.Attackers.Lazy
import CollisionNP.Collapse
import CollisionNP.Runs
import CollisionNP.Tickets

/-!
# Sam imitates a random attacker (the plan of Corollary 11.2)

Suppose that a random function, whose values are drawn independently with the help of Sam, is probably an attacker. A
black-box reduction works with that function, and Sam can simulate it by drawing each value when it is first asked for.

The paper conditions a collision finder's values on being correct. Here a value may be wrong, with a probability that is
exponentially small in the length of the query, and one union bound serves finders and samplers alike.
-/

noncomputable section

namespace CollisionNP

open Complexity Finset

variable {α Q Q' A A' : Type} [Coded α] [Coded Q] [Coded Q'] [Coded A] [Coded A']

theorem card_strings (n : ℕ) : Fintype.card (Str n) = 2 ^ n := by simp

/-- What Sam's answers look like. -/
theorem exists_of_mem_support_sam {n m w : ℕ} {C : Fin w → Netlist (Fin n) (Fin m)} {a : Answer}
    (h : a ∈ (Sam ⟨n, m, w, C⟩).support) :
    ∃ (x : Str n) (xs : Fin w → Str n), a = answer (x :: List.ofFn xs) ∧ ∀ i, (C i).run (xs i) = (C i).run x := by
  obtain ⟨x, -, h⟩ := Law.mem_support_bind.1 h
  obtain ⟨xs, siblings, rfl⟩ := Law.mem_support_map.1 h
  refine ⟨x, xs, rfl, fun i => ?_⟩
  exact (mem_filter.1 ((support_unifOn _ _).le (Law.mem_support_pi.1 siblings i))).2

/-- The circuit for a key of a family can be written down in polynomial time. -/
theorem Family.exists_circuit {K : Type} [Coded K] (H : Family K) :
    ∃ C : ∀ k, Netlist (Fin (H.inputs k)) (Fin (H.outputs k)),
      PTime enc (fun k => (⟨H.inputs k, H.outputs k, C k⟩ : Circ)) ∧ ∀ k, (C k).run = H.hash k := by
  have hinputs := H.inputs_polyTime.ptime
  have hhash : PTime (ext enc fun k => Str (H.inputs k)) fun p => H.hash p.1 p.2 := H.hash_polyTime.ptime
  have houtputs : PTime enc H.outputs :=
    .of_listed_fin (PTime.listed (f := fun k => H.hash k fun _ => 0) (hhash.subst (f := H.hash) (by ptime)))
  obtain ⟨C, hC, computes⟩ := PTime.exists_netlist (f := H.hash) hhash
  exact ⟨C, by polytime, computes⟩

/-! ## There are few short queries -/

theorem finite_codeLength_le (Q : Type) [Coded Q] (s : ℕ) : {q : Q | codeLength q ≤ s}.Finite :=
  (List.finite_length_le Bool s).preimage encode_injective.injOn

theorem card_codeLength_eq_le (S : Finset Q) (s : ℕ) : #{q ∈ S | codeLength q = s} ≤ 2 ^ s := by
  simpa using card_le_card_of_injOn (s := {q ∈ S | codeLength q = s}) (t := univ) (pad s) (fun _ _ => by simp)
    fun q hq q' hq' => pad_injective (mem_filter.1 hq).2.le (mem_filter.1 hq').2.le

/-- A union bound over queries of all lengths. -/
theorem pr_exists_le_of_codeLength {Ω : Type} {μ : Law Ω} {S : Finset Q} {bad : Q → Ω → Prop}
    (rare : ∀ q ∈ S, μ.pr (bad q) ≤ 1 / 2 ^ (2 * codeLength q + 5)) : (μ.pr fun ω => ∃ q ∈ S, bad q ω) ≤ 1 / 16 := by
  have shorter (s : ℕ) : (μ.pr fun ω => ∃ q ∈ S, codeLength q < s ∧ bad q ω) ≤ 1 / 16 - 1 / 2 ^ (s + 4) := by
    induction s with
    | zero => norm_num
    | succ s ih =>
      have few : (#{q ∈ S | codeLength q = s} : ℝ) ≤ 2 ^ s := by exact_mod_cast card_codeLength_eq_le S s
      have exactly := (μ.pr_exists_mem_le_card_mul {q ∈ S | codeLength q = s} (E := bad) (p := 1 / 2 ^ (2 * s + 5))
        fun q hq => (mem_filter.1 hq).2 ▸ rare q (mem_filter.1 hq).1).trans (mul_le_mul_of_nonneg_right few (by positivity))
      refine ((μ.pr_le_add ?_).trans (add_le_add ih exactly)).trans_eq (by field_simp; ring)
      rintro ω ⟨q, hq, lt, h⟩
      exact (Nat.le_of_lt_succ lt).lt_or_eq.imp (fun lt => ⟨q, hq, lt, h⟩) fun eq => ⟨q, mem_filter.2 ⟨hq, eq⟩, h⟩
  exact (μ.pr_mono fun ω ⟨q, hq, h⟩ => ⟨q, hq, Nat.lt_succ_of_le (le_sup (f := codeLength) hq), h⟩).trans
    ((shorter (S.sup codeLength + 1)).trans (sub_le_self _ (by positivity)))

/-! ## Simulating a reduction -/

protected theorem Drawable.lazily [DecidableEq Q] {ν : Q → Law A} {ask : α → List A → Q} (hν : Drawable enc ν)
    (hask : PTime (ext enc fun _ : α => List A) fun p => ask p.1 p.2) :
    Drawable (ext enc fun _ : α => List A) fun p => lazily ν (ask p.1) p.2 :=
  (hν.pull _ hask).map (f := fun (p : Σ _ : α, List A) y => (recalled (ask p.1) p.2).getD y) (by polytime)

namespace Reduction

variable [DecidableEq Q] (R : Reduction α Q A)

/-- The verdict when each new query `q` is answered with a sample from `ν q`, and an old one as before. -/
def verdictLazy (ν : Q → Law A) (x : α) : Law Bool :=
  (unif (Fin (R.coins x) → Bool)).bind fun ρ =>
    (process (lazily ν (R.algorithm.query (x, List.ofFn ρ))) (R.algorithm.rounds (x, List.ofFn ρ))).map
      (R.algorithm.output (x, List.ofFn ρ))

/-- This is the verdict with a random function, provided it is random at all queries that can come up. -/
theorem verdictLazy_eq (x : α) : ∃ S₀ : Finset Q, ∀ (ν : Q → Law A) S O₀, S₀ ⊆ S →
    R.verdictLazy ν x = (randomOn ν S O₀).bind fun O => R.verdict O x := by
  obtain ⟨c, short⟩ := R.algorithm_polyTime.short
  refine ⟨univ.biUnion fun ρ : Fin (R.coins x) → Bool =>
    (finite_codeLength_le Q ((codeLength (x, List.ofFn ρ) + 1) ^ c)).toFinset, fun ν S O₀ sub => ?_⟩
  refine Eq.trans (Law.bind_congr _ fun ρ => ?_) (Law.bind_comm (unif (Fin (R.coins x) → Bool)) (randomOn ν S O₀)
    fun ρ O => .pure (R.algorithm.run O (x, List.ofFn ρ)))
  rw [process_lazily _ _ ν O₀ fun l h => sub (mem_biUnion.2 ⟨ρ, mem_univ _, by simpa using short _ l h⟩)]
  rfl

theorem provableBelow_verdictLazy {ν : Q → Law A} (hν : Drawable enc ν) (hA : Recognized enc fun _ : Unit => A)
    (verdict : Bool) : ProvableBelow enc fun x => (R.verdictLazy ν x).pr (· = verdict) := by
  obtain ⟨hrounds, hquery, houtput, -⟩ := R.algorithm_polyTime
  obtain ⟨b, hb, short⟩ := R.short_answers hν
  have pair : PTime (ext enc fun _ : α × List Bool => List A) fun p => (p.1, p.2) := PTree.self
  have run := provableBelow_process (next := fun x => lazily ν (R.algorithm.query x))
    (accept := fun x l => R.algorithm.output x l = verdict) (hν.lazily (ask := R.algorithm.query) (hquery.call pair))
    (hA.pull (fun _ => ()) (.const (enc ()))) hrounds.ptime (.eq (houtput.call pair) (.const verdict)) hb
    fun x l early earlier y hy => (mem_support_lazily hy).elim (earlier y) (short x l early y)
  exact (run.mean_coins R.coins_polyTime).congr fun x => by simp only [verdictLazy, Law.pr_bind, Law.pr_map]

end Reduction

/-- Sam can imitate an attacker: a function whose values are drawn independently, on as large a finite set as we like, is
probably one. -/
def Imitable (IsAttacker : (Q → A) → Prop) : Prop :=
  ∃ (ν : Q → Law A) (O₀ : Q → A), Drawable enc ν ∧ ∀ S₀, ∃ S, S₀ ⊆ S ∧ (randomOn ν S O₀).pr (¬IsAttacker ·) ≤ 1 / 16

theorem Imitable.mono {IsAttacker IsAttacker' : (Q → A) → Prop} (h : Imitable IsAttacker)
    (imp : ∀ O, IsAttacker O → IsAttacker' O) : Imitable IsAttacker' :=
  let ⟨ν, O₀, hν, likely⟩ := h
  ⟨ν, O₀, hν, fun S₀ => (likely S₀).imp fun _ h => ⟨h.1, (Law.pr_mono _ fun O => mt (imp O)).trans h.2⟩⟩

theorem Imitable.exists_attacker {IsAttacker : (Q → A) → Prop} (h : Imitable IsAttacker) : ∃ O, IsAttacker O := by
  obtain ⟨ν, O₀, -, likely⟩ := h
  obtain ⟨S, -, rare⟩ := likely ∅
  obtain ⟨O, -, attacks⟩ := Law.exists_not_of_pr_lt_one _ (rare.trans_lt (by norm_num))
  exact ⟨O, not_not.1 attacks⟩

/-- The simulated reduction errs with probability at most `1 / 3 + 1 / 16`. -/
theorem Imitable.barrier {IsAttacker : (Q → A) → Prop} (h : Imitable IsAttacker)
    (hA : Recognized enc fun _ : Unit => A := by ptime) : Barrier IsAttacker := by
  classical
  obtain ⟨ν, O₀, hν, likely⟩ := h
  rintro α _ L ⟨R, correct⟩
  have error (x : α) (wrong : Bool → Prop) (h : ∀ O, IsAttacker O → (R.verdict O x).pr wrong ≤ 1 / 3) :
      (R.verdictLazy ν x).pr wrong ≤ 1 / 3 + 1 / 16 := by
    obtain ⟨S₀, simulates⟩ := R.verdictLazy_eq x
    obtain ⟨S, sub, rare⟩ := likely S₀
    rw [simulates ν S O₀ sub, Law.pr_bind]
    exact (Law.ex_le_add_pr _ (bad := (¬IsAttacker ·)) (c := 1 / 3) (by norm_num) (fun _ => Law.pr_le_one _ _)
      fun O hO => h O (not_not.1 hO)).trans (add_le_add le_rfl rare)
  have decides : Decides (R.verdictLazy ν) L (1 / 3 + 1 / 16) :=
    ⟨fun x hx => error x _ fun O hO => (correct O hO).1 x hx, fun x hx => error x _ fun O hO => (correct O hO).2 x hx⟩
  have both := decides.inAMAndCoAM (by norm_num) (R.provableBelow_verdictLazy hν hA)
  exact ⟨both, fun hard => collapse_of_npHard hard both.2⟩

/-! ## Search problems -/

/-- One batch of queries to Sam solves the search problem, except with an exponentially small probability. -/
def SamSolves (Solution : Q → A → Prop) : Prop :=
  ∃ ν : Q × ℕ → Law A, Drawable enc ν ∧ ∀ q t, (ν (q, t)).pr (¬Solution q ·) ≤ 1 / 2 ^ t

namespace SamSolves

variable {Solution : Q → A → Prop}

theorem exists_solver (h : SamSolves Solution) : ∃ O : Q → A, ∀ q, Solution q (O q) := by
  obtain ⟨ν, -, rare⟩ := h
  choose O _ solves using fun q => Law.exists_not_of_pr_lt_one _ ((rare q 1).trans_lt (by norm_num))
  exact ⟨O, fun q => not_not.1 (solves q)⟩

theorem imitable (h : SamSolves Solution) : Imitable fun O : Q → A => ∀ q, Solution q (O q) := by
  classical
  obtain ⟨O₀, solves⟩ := h.exists_solver
  obtain ⟨ν, hν, rare⟩ := h
  have input : PTime enc fun q : Q => (q, 2 * codeLength q + 5) := by ptime
  refine ⟨fun q => ν (q, 2 * codeLength q + 5), O₀, hν.pull _ input, fun S => ⟨S, Subset.refl S, ?_⟩⟩
  refine le_trans (Law.pr_mono_support _ fun O hO fails => ?_)
    (pr_exists_le_of_codeLength (S := S) (bad := fun q O => ¬Solution q (O q)) fun q hq => ?_)
  · obtain ⟨q, wrong⟩ := not_forall.1 fails
    exact ⟨q, not_not.1 fun out => wrong (eq_of_mem_support_randomOn hO out ▸ solves q), wrong⟩
  · rw [← Law.pr_map _ (fun O : Q → A => O q) (¬Solution q ·), randomOn_map_apply hq]
    exact rare q _

/-- Sam also solves every search problem that reduces to this one. -/
theorem of_reduction {Solution' : Q' → A' → Prop} (h : SamSolves Solution) (f : Q' → Q) (g : Q' × A → A') (hf : PolyTime f)
    (hg : PolyTime g) (correct : ∀ q a, Solution (f q) a → Solution' q (g (q, a))) : SamSolves Solution' := by
  obtain ⟨ν, hν, rare⟩ := h
  have input : PTime enc fun p : Q' × ℕ => (f p.1, p.2) := by polytime
  exact ⟨_, (hν.pull _ input).map (f := fun (p : Q' × ℕ) a => g (p.1, a)) (by polytime),
    fun q t => ((ν (f q, t)).pr_mono fun a => mt (correct q a)).trans (rare _ t)⟩

end SamSolves

end CollisionNP
