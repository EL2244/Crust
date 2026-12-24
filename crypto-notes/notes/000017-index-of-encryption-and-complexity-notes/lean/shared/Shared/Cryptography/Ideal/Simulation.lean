import Shared.Cryptography.Ideal.Basic

/-!
# Building query algorithms

One oracle can be simulated with another, a run can be cut off at a budget, and queries whose answers are already known can
be dropped. `HasQueries f n` says that some algorithm computes `f` with `n` queries, and its rules usually make it
unnecessary to write the algorithm down.
-/

noncomputable section
namespace Cryptography

variable {Q R X Y α β : Type} {O : Q → R} {m n c : ℕ}

namespace QueryAlg

/-- Answer every query `x` by running `C x`. -/
def subst (C : X → QueryAlg Q R Y) : QueryAlg X Y α → QueryAlg Q R α
  | ret a => ret a
  | ask x k => (C x).bind fun y => (k y).subst C

@[simp] theorem run_subst (C : X → QueryAlg Q R Y) (A : QueryAlg X Y α) :
    (A.subst C).run O = A.run fun x => (C x).run O := by induction A <;> simp [subst, *]

@[simp] theorem asked_subst (C : X → QueryAlg Q R Y) (A : QueryAlg X Y α) :
    (A.subst C).asked O = (A.asked fun x => (C x).run O).flatMap fun x => (C x).asked O := by
  induction A <;> simp [subst, *]

protected theorem CostsAtMost.subst {A : QueryAlg X Y α} {C : X → QueryAlg Q R Y} {price : X → ℕ} {cost : Q → ℕ}
    (h : A.CostsAtMost price n) (hC : ∀ x, (C x).CostsAtMost cost (price x)) : (A.subst C).CostsAtMost cost n := by
  induction A generalizing n with
  | ret a => trivial
  | ask x k ih => exact ((hC x).bind fun y => ih y (h.2 y)).mono (Nat.add_sub_cancel' h.1).le

protected theorem AtMost.subst {A : QueryAlg X Y α} {C : X → QueryAlg Q R Y} (h : A.AtMost n)
    (hC : ∀ x, (C x).AtMost c) : (A.subst C).AtMost (n * c) := by
  induction A generalizing n with
  | ret a => exact atMost_ret a
  | ask x k ih =>
    cases n with
    | zero => simp at h
    | succ n => exact ((hC x).bind fun y => ih y (atMost_ask_succ.1 h y)).mono (by rw [Nat.succ_mul, add_comm])

/-- Give up and return `d` rather than spend more than `n`. -/
def cutOff (cost : Q → ℕ) (d : α) : QueryAlg Q R α → ℕ → QueryAlg Q R α
  | ret a, _ => ret a
  | ask q k, n => if cost q ≤ n then ask q fun r => (k r).cutOff cost d (n - cost q) else ret d

theorem costsAtMost_cutOff (cost : Q → ℕ) (d : α) (A : QueryAlg Q R α) (n : ℕ) :
    (A.cutOff cost d n).CostsAtMost cost n := by
  induction A generalizing n with
  | ret a => trivial
  | ask q k ih => by_cases h : cost q ≤ n <;> simp [cutOff, h, ih]

theorem atMost_cutOff (d : α) (A : QueryAlg Q R α) (n : ℕ) : (A.cutOff (fun _ => 1) d n).AtMost n :=
  atMost_iff_costsAtMost.2 (costsAtMost_cutOff ..)

protected theorem CostsAtMost.cutOff {A : QueryAlg Q R α} {price : Q → ℕ} (h : A.CostsAtMost price m) (cost : Q → ℕ)
    (d : α) (n : ℕ) : (A.cutOff cost d n).CostsAtMost price m := by
  induction A generalizing m n with
  | ret a => trivial
  | ask q k ih =>
    rw [cutOff]
    split_ifs
    exacts [⟨h.1, fun r => ih r (h.2 r) _⟩, trivial]

theorem asked_cutOff_prefix (cost : Q → ℕ) (d : α) (A : QueryAlg Q R α) (n : ℕ) :
    (A.cutOff cost d n).asked O <+: A.asked O := by
  induction A generalizing n with
  | ret a => simp [cutOff]
  | ask q k ih => by_cases h : cost q ≤ n <;> simp [cutOff, h, ih]

/-- A run that keeps to the budget is not changed. -/
theorem cutOff_of_le {cost : Q → ℕ} (d : α) {A : QueryAlg Q R α} (h : ((A.asked O).map cost).sum ≤ n) :
    (A.cutOff cost d n).run O = A.run O ∧ (A.cutOff cost d n).asked O = A.asked O := by
  induction A generalizing n with
  | ret a => simp [cutOff]
  | ask q k ih =>
    rw [asked_ask, List.map_cons, List.sum_cons] at h
    simpa [cutOff, show cost q ≤ n by omega] using ih (O q) (n := n - cost q) (by omega)

/-- Suppose that the oracle is known to lie in `𝒪`. Then the answer to a query never follows from the earlier answers. -/
def Irredundant : QueryAlg Q R α → Set (Q → R) → Prop
  | ret _, _ => True
  | ask q k, 𝒪 => (∀ r, ∃ O ∈ 𝒪, O q ≠ r) ∧ ∀ r, (k r).Irredundant {O ∈ 𝒪 | O q = r}

/-- Without loss of generality, an algorithm asks no redundant query. -/
theorem exists_irredundant (A : QueryAlg Q R α) (𝒪 : Set (Q → R)) :
    ∃ B : QueryAlg Q R α, B.Irredundant 𝒪 ∧ (∀ cost n, A.CostsAtMost cost n → B.CostsAtMost cost n) ∧
      ∀ O ∈ 𝒪, B.run O = A.run O ∧ (B.asked O).Sublist (A.asked O) := by
  induction A generalizing 𝒪 with
  | ret a => exact ⟨ret a, trivial, fun _ _ h => h, fun _ _ => ⟨rfl, .refl _⟩⟩
  | ask q k ih =>
    by_cases known : ∃ r, ∀ O ∈ 𝒪, O q = r
    · obtain ⟨r, hr⟩ := known
      obtain ⟨B, irr, cheap, same⟩ := ih r 𝒪
      refine ⟨B, irr, fun cost n h => (cheap _ _ (h.2 r)).mono (Nat.sub_le _ _), fun O hO => ?_⟩
      rw [run_ask, asked_ask, hr O hO]
      exact ⟨(same O hO).1, (same O hO).2.cons q⟩
    · choose B irr cheap same using fun r => ih r {O ∈ 𝒪 | O q = r}
      refine ⟨ask q B, ⟨by simpa using known, irr⟩, fun cost n h => ⟨h.1, fun r => cheap r _ _ (h.2 r)⟩, fun O hO => ?_⟩
      simpa using same (O q) O ⟨hO, rfl⟩

theorem Irredundant.exists_ne {A : QueryAlg Q R α} {𝒪 : Set (Q → R)} (h : A.Irredundant 𝒪) {y : Q}
    (hy : y ∈ A.asked O) : ∃ O' ∈ 𝒪, O' y ≠ O y := by
  induction A generalizing 𝒪 with
  | ret a => simp at hy
  | ask q k ih =>
    rcases List.mem_cons.1 hy with rfl | hy
    · exact h.1 _
    · obtain ⟨O', mem, ne⟩ := ih _ (h.2 _) hy
      exact ⟨O', mem.1, ne⟩

/-- No earlier answer determines a later one. -/
theorem Irredundant.pairwise {A : QueryAlg Q R α} {𝒪 : Set (Q → R)} (h : A.Irredundant 𝒪) (O : Q → R) :
    (A.asked O).Pairwise fun x y => ∃ O' ∈ 𝒪, O' x = O x ∧ O' y ≠ O y := by
  induction A generalizing 𝒪 with
  | ret a => exact .nil
  | ask q k ih =>
    refine .cons (fun y hy => ?_) ((ih _ (h.2 _)).imp fun ⟨O', mem, e⟩ => ⟨O', mem.1, e⟩)
    obtain ⟨O', mem, ne⟩ := (h.2 _).exists_ne hy
    exact ⟨O', mem.1, mem.2, ne⟩

theorem Irredundant.nodup {A : QueryAlg Q R α} {𝒪 : Set (Q → R)} (h : A.Irredundant 𝒪) (O : Q → R) :
    (A.asked O).Nodup :=
  (h.pairwise O).imp fun ⟨_, _, same, ne⟩ e => ne (e ▸ same)

/-- Without loss of generality, an algorithm never repeats a query. -/
theorem AtMost.exists_nodup {A : QueryAlg Q R α} (h : A.AtMost n) :
    ∃ B : QueryAlg Q R α, B.AtMost n ∧ ∀ O, B.run O = A.run O ∧ (B.asked O).Nodup := by
  obtain ⟨B, irr, cheap, same⟩ := A.exists_irredundant Set.univ
  exact ⟨B, atMost_iff_costsAtMost.2 (cheap _ _ (atMost_iff_costsAtMost.1 h)), fun O => ⟨(same O trivial).1, irr.nodup O⟩⟩

/-- The algorithm that also returns its trace. -/
def withTrace : QueryAlg Q R α → QueryAlg Q R (α × List (Q × R))
  | ret a => ret (a, [])
  | ask q k => ask q fun r => (k r).withTrace.map fun p => (p.1, (q, r) :: p.2)

@[simp] theorem run_withTrace (A : QueryAlg Q R α) : A.withTrace.run O = (A.run O, A.trace O) := by
  induction A <;> simp [withTrace, *]

@[simp] theorem asked_withTrace (A : QueryAlg Q R α) : A.withTrace.asked O = A.asked O := by
  induction A <;> simp [withTrace, *]

end QueryAlg

/-! ## Functions of the oracle that take few queries -/

/-- Some algorithm with at most `n` queries computes `f O` for every oracle `O`. -/
def HasQueries (f : (Q → R) → α) (n : ℕ) : Prop := ∃ A : QueryAlg Q R α, A.AtMost n ∧ ∀ O, A.run O = f O

theorem QueryAlg.AtMost.hasQueries {A : QueryAlg Q R α} (h : A.AtMost n) : HasQueries (A.run ·) n := ⟨A, h, fun _ => rfl⟩

namespace HasQueries
variable {f : (Q → R) → α}

/-- It is enough to keep to the budget when the answers come from an oracle. -/
theorem of_length_le {A : QueryAlg Q R α} (h : ∀ O, (A.asked O).length ≤ n) [Nonempty α] : HasQueries (A.run ·) n :=
  ⟨_, A.atMost_cutOff (Classical.arbitrary α) n, fun O => (QueryAlg.cutOff_of_le _ (by simpa using h O)).1⟩

theorem mono (h : HasQueries f m) (le : m ≤ n) : HasQueries f n := h.imp fun _ h => ⟨h.1.mono le, h.2⟩
theorem congr {g : (Q → R) → α} (h : HasQueries f n) (e : ∀ O, f O = g O) : HasQueries g n := funext e ▸ h
theorem const (a : α) : HasQueries (fun _ : Q → R => a) n := (QueryAlg.atMost_ret a).hasQueries
theorem query (q : Q) : HasQueries (fun O : Q → R => O q) 1 := (QueryAlg.atMost_query q).hasQueries

theorem bind {g : α → (Q → R) → β} (hf : HasQueries f m) (hg : ∀ a, HasQueries (g a) n) :
    HasQueries (fun O => g (f O) O) (m + n) := by
  obtain ⟨A, hA, e⟩ := hf
  choose B hB e' using hg
  exact ⟨A.bind B, hA.bind hB, fun O => by simp [e, e']⟩

theorem map (hf : HasQueries f n) (g : α → β) : HasQueries (fun O => g (f O)) n :=
  hf.bind (n := 0) fun a => const (g a)

theorem pair {g : (Q → R) → β} (hf : HasQueries f m) (hg : HasQueries g n) : HasQueries (fun O => (f O, g O)) (m + n) :=
  hf.bind fun a => hg.map (a, ·)

/-- The oracle is itself computed with `c` queries for each answer. -/
theorem comp {f : (X → Y) → α} {C : (Q → R) → X → Y} (hf : HasQueries f n) (hC : ∀ x, HasQueries (C · x) c) :
    HasQueries (fun O => f (C O)) (n * c) := by
  obtain ⟨A, hA, e⟩ := hf
  choose B hB e' using hC
  exact ⟨A.subst B, hA.subst hB, fun O => by simp [e, e']⟩

theorem listMap {ι : Type} {f : ι → (Q → R) → α} (l : List ι) (h : ∀ i ∈ l, HasQueries (f i) n) :
    HasQueries (fun O => l.map (f · O)) (l.length * n) := by
  induction l with
  | nil => exact const []
  | cons i l ih =>
    obtain ⟨first, rest⟩ := List.forall_mem_cons.1 h
    exact (first.bind fun a => (ih rest).map (a :: ·)).mono (by rw [List.length_cons, Nat.succ_mul, add_comm])

theorem pi {ι : Type} [Fintype ι] {f : ι → (Q → R) → α} (h : ∀ i, HasQueries (f i) n) :
    HasQueries (fun O i => f i O) (Fintype.card ι * n) := by
  have tuple : ∀ k (g : Fin k → (Q → R) → α), (∀ i, HasQueries (g i) n) → HasQueries (fun O i => g i O) (k * n) := by
    intro k
    induction k with
    | zero => exact fun g _ => (const Fin.elim0).congr fun _ => funext fun i => i.elim0
    | succ k ih =>
      intro g hg
      refine (((ih _ fun i => hg i.succ).bind fun t => (hg 0).map fun a => (Fin.cons a t : Fin (k + 1) → α)).mono
        (Nat.succ_mul k n).ge).congr fun O => funext fun i => ?_
      cases i using Fin.cases <;> simp
  exact ((tuple _ _ fun j => h ((Fintype.equivFin ι).symm j)).map fun t i => t (Fintype.equivFin ι i)).congr
    fun O => by simp

theorem iterate {g : α → (Q → R) → α} (hg : ∀ a, HasQueries (g a) n) (a : α) (k : ℕ) :
    HasQueries (fun O => (g · O)^[k] a) (k * n) := by
  induction k with
  | zero => exact const a
  | succ k ih => exact ((ih.bind hg).mono (Nat.succ_mul k n).ge).congr fun O => (Function.iterate_succ_apply' (g · O) k a).symm

end HasQueries

theorem QueryAlg.AtMost.withTrace {A : QueryAlg Q R α} (h : A.AtMost n) : A.withTrace.AtMost n := by
  induction A generalizing n with
  | ret a => exact atMost_ret _
  | ask q k ih =>
    cases n with
    | zero => simp at h
    | succ n => exact atMost_ask_succ.2 fun r => (ih r (atMost_ask_succ.1 h r)).map _

end Cryptography
