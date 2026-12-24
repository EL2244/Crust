import EKEM.Machine.Programs
import EKEM.Machine.Oracles

/-! # Feasible randomized functions

`Feasible c f t` says that the computer `c` can sample `f x` from `x` in `t` steps, with the help of private random
oracles and of advice that is drawn from any distribution. The steps include the description, and so the advice. When a
solver is extracted, the best advice is fixed and the oracles become parts of one. -/

noncomputable section
namespace EKEM
open Complexity

variable {α β γ : Type} [Bits α] [Bits β] [Bits γ] {c : Computer} {s t : ℕ} {f f' : α → Law β}

/-- Feasible without advice. -/
def Oracular (c : Computer) (f : α → Law β) (t : ℕ) : Prop :=
  ∃ (Name : Type) (_ : Fintype Name) (run : (Name → Hash) → α → Law β), Fintype.card Name ≤ t ∧
    (∀ x, f x = ((randomOracle maxQuery).iid Name).bind (run · x)) ∧
    ∀ name : Name → List Bool, (∀ i, (name i).length = 1024) →
      Samples c Prod.fst (fun k : Empty => k.elim) Prod.snd (fun p : Hash × α =>
        run (fun i => under (name i) p.1) p.2) t

def Feasible (c : Computer) (f : α → Law β) (t : ℕ) : Prop :=
  ∃ advice : Law (α → Law β), (∀ g ∈ advice.support, Oracular c g t) ∧ ∀ x, f x = advice.bind (· x)

namespace Oracular

theorem mono (h : Oracular c f s) (le : s ≤ t) : Oracular c f t :=
  let ⟨Name, fin, run, few, eq, h⟩ := h
  ⟨Name, fin, run, few.trans le, eq, fun name length => (h name length).mono le⟩

theorem bind {g : α × β → Law γ} (hf : Oracular c f s) (hg : Oracular c g t) :
    Oracular c (fun x => (f x).bind fun y => g (x, y)) (s + t) := by
  obtain ⟨Name, _, run, few, eq, h⟩ := hf
  obtain ⟨Name', _, run', few', eq', h'⟩ := hg
  refine ⟨Name ⊕ Name', inferInstance, fun O x => (run (O ∘ .inl) x).bind fun y => run' (O ∘ .inr) (x, y),
    by rw [Fintype.card_sum]; omega, fun x => ?_, fun name length => ?_⟩
  · simp only [eq, eq', Law.iid]
    rw [Law.pi_sumElim]
    refine Law.ext' fun φ => congrArg (Law.pi fun _ : Name => randomOracle maxQuery).ex (funext fun O => ?_)
    exact Law.ex_comm (run O x) _ fun y O' => (run' O' (x, y)).ex φ
  · exact (h (name ∘ .inl) fun _ => length _).bind ((h' (name ∘ .inr) fun _ => length _).call
      (fun p : (Hash × α) × β => (p.1.1, p.1.2, p.2)) id id (fun _ _ => rfl) fun _ k => k.elim)

theorem feasible (h : Oracular c f t) : Feasible c f t := ⟨.pure f, by simpa using h, fun _ => rfl⟩

end Oracular

namespace Feasible

theorem mono (h : Feasible c f s) (le : s ≤ t) : Feasible c f t :=
  h.imp fun _ h => ⟨fun g hg => (h.1 g hg).mono le, h.2⟩

theorem congr (h : Feasible c f t) (eq : ∀ x, f x = f' x) : Feasible c f' t := funext eq ▸ h

theorem of_straight {f : α → β} (h : Straight f t) :
    Feasible c (fun x => .pure (f x)) (2 * (t + 2 * len α + len β + 3)) :=
  Oracular.feasible ⟨Empty, inferInstance, fun _ x => .pure (f x), Nat.zero_le _, fun _ => (Law.bind_const ..).symm,
    fun _ _ => .of_computes (.line rfl le_rfl h)⟩

/-- Sample `y` from `f x`, and then use it together with `x`. -/
theorem bind {g : α × β → Law γ} (hf : Feasible c f s) (hg : Feasible c g t) :
    Feasible c (fun x => (f x).bind fun y => g (x, y)) (s + t) := by
  obtain ⟨μ, hμ, eq⟩ := hf
  obtain ⟨ν, hν, eq'⟩ := hg
  refine ⟨μ.bind fun f => ν.map fun g x => (f x).bind fun y => g (x, y), fun k hk => ?_, fun x => ?_⟩
  · obtain ⟨f, hf, hk⟩ := Law.mem_support_bind.1 hk
    obtain ⟨g, hg, rfl⟩ := Law.mem_support_map.1 hk
    exact (hμ f hf).bind (hν g hg)
  · simp only [eq, eq']
    exact Law.ext' fun φ => congrArg μ.ex (funext fun f => Law.ex_comm (f x) ν fun y g => (g (x, y)).ex φ)

theorem comp {g : β → Law γ} (hg : Feasible c g t) (hf : Feasible c f s) :
    Feasible c (fun x => (f x).bind g) (s + t) := by
  obtain ⟨ν, hν, eq⟩ := hg
  refine hf.bind (g := fun p => g p.2) ⟨ν.map fun g p => g p.2, fun k hk => ?_, fun p => eq p.2⟩
  obtain ⟨g, hg, rfl⟩ := Law.mem_support_map.1 hk
  obtain ⟨Name, fin, run, few, eq, h⟩ := hν g hg
  exact ⟨Name, fin, fun O p => run O p.2, few, fun p => eq p.2, fun name length =>
    (h name length).call (fun p : Hash × α × β => (p.1, p.2.2)) Sum.inr id (fun _ _ => rfl) fun _ k => k.elim⟩

/-- Randomness that does not depend on the input may have any distribution. -/
theorem advice {Ω : Type} (ν : Law Ω) {f : Ω → α → Law β} (h : ∀ a ∈ ν.support, Feasible c (f a) t) :
    Feasible c (fun x => ν.bind (f · x)) t := by
  have : Nonempty (Law (α → Law β)) := ⟨ν.map f⟩
  choose! μ hμ eq using h
  refine ⟨ν.bind μ, fun g hg => ?_, fun x => Law.ext' fun φ => ν.ex_congr_support fun a ha => ?_⟩
  · obtain ⟨a, ha, hg⟩ := Law.mem_support_bind.1 hg
    exact hμ a ha g hg
  · exact congrArg (·.ex φ) (eq a ha x)

/-- A loop of `m` rounds. -/
theorem loop (f : ℕ → α → Law β) (step : ℕ → α × β → Law β) (m : ℕ) (start : Feasible c (f 0) s)
    (cost : ∀ i < m, Feasible c (step i) t) (next : ∀ i < m, ∀ x, ((f i x).bind fun y => step i (x, y)) = f (i + 1) x) :
    Feasible c (f m) (s + m * t) := by
  induction m with
  | zero => exact start.mono (by omega)
  | succ m ih =>
    exact (((ih (fun i h => cost i (by omega)) fun i h => next i (by omega)).bind (cost m (by omega))).congr
      (next m (by omega))).mono (by rw [Nat.succ_mul]; omega)

/-- For any distribution `μ` of instances, some program writes a good answer at least as often as `f` does. -/
theorem exists_solver {a b : ℕ} {f : (Fin a → Bool) → Law (Fin b → Bool)} (h : Feasible c f t) (ht : t ≤ 2 ^ 1024)
    (ha : a ≤ 2 ^ 64) {Ω : Type} (μ : Law Ω) (input : Ω → List Bool) (good : Ω → Set (List Bool))
    (short : ∀ ω, ∀ x ∈ good ω, x.length ≤ b) :
    ∃ A : Program Empty, c.Runs A ∧ A.QueriesFit (2 * maxQuery) ∧ A.CostsAtMost solverSteps (t + 2 ^ 8 * (a + b + 1)) ∧
      (μ.ex fun ω => (f fun i => padded (input ω) i).pr fun y => List.ofFn y ∈ good ω) ≤
        μ.ex fun ω => (randomOracle (2 * maxQuery)).ex fun H => A.prob H (input ω) (good ω) := by
  obtain ⟨ν, hν, eq⟩ := h
  obtain ⟨g, hg, best⟩ := ν.exists_mem_ex_le fun g =>
    μ.ex fun ω => (g fun i => padded (input ω) i).pr fun y => List.ofFn y ∈ good ω
  obtain ⟨Name, _, run, few, eq', samples⟩ := hν g hg
  let name (i : Name) := binary 1024 (Fintype.equivFin Name i)
  have inj : name.Injective := fun i j eq => (Fintype.equivFin Name).injective <| Fin.ext <|
    binary_inj ((Fin.isLt _).trans_le (few.trans ht)) ((Fin.isLt _).trans_le (few.trans ht)) eq
  obtain ⟨A, runs, fits, costs, prob⟩ := (samples name fun _ => length_binary).program ha
  refine ⟨A, runs, fits, costs, le_trans ?_ (best.trans (μ.ex_mono fun ω => ?_))⟩
  · simp only [eq]
    exact (Law.ex_comm μ ν _).le
  · rw [eq', ← map_under inj fun _ => length_binary]
    refine (randomOracle (2 * maxQuery)).ex_mono fun H => ?_
    rw [prob H _ _ (short ω)]
    exact Law.pr_mono _ fun y hy => ⟨_, hy, List.prefix_rfl⟩

end Feasible
end EKEM
