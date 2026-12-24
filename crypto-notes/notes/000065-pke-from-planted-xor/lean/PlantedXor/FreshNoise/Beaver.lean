import PlantedXor.FreshNoise.Gates
import PlantedXor.Masking.Decomposable
import PlantedXor.Noise
import Shared.Complexity.PolyTime.Search.Echelon

/-!
# One gate (Section 5)

A gate holds a decomposition `U = Γ(key) + P Q` of a uniform family. When its factors have the values `a` and `b`, it adds
`a b P Q` to the sum, up to a codeword. Beaver's identity

    a b P Q + a P R' + b R Q + R R' = (R + a P) (R' + b Q)

turns this term into fresh noise, whatever `a`, `b`, `P` and `Q` are.
-/

noncomputable section
namespace PlantedXor.Garbling
open Complexity Cryptography Filter

section
variable {K : Type} [Fintype K] {n m r : ℕ}

/-- Two families of thin matrices. -/
abbrev Thin (n m r : ℕ) : Type := (Fin m → Matrix (Fin n) (Fin r) F2) × (Fin m → Matrix (Fin r) (Fin n) F2)

theorem errorOf_apply (t : Triple K (Fin m → Square n)) (j : Fin m) : errorOf t j = t.2.1 j - ∑ k, t.2.2 k • t.1 k j := by
  simp [errorOf, codeword_apply, ZModModule.sub_eq_add]

/-- The data of a gate, given a triple and the factors `P` and `Q` of its error. -/
def beaver (t : Triple K (Fin m → Square n)) (PQ : Thin n m r) : Law (GateData K (Fin m → Square n)) :=
  law fun R : Thin n m r => (t, fun j => PQ.1 j * R.2 j, fun j => R.1 j * PQ.2 j, fun j => R.1 j * R.2 j)

/-- The noise of a gate is fresh. -/
theorem beaver_map_gateView {t : Triple K (Fin m → Square n)} {PQ : Thin n m r} (eq : ∀ j, PQ.1 j * PQ.2 j = errorOf t j)
    (c : F2 × F2) : (beaver t PQ).map (gateView c) = (noiseFamily n m r).map fun E => (t.2.1, t.1, E) := by
  rw [noiseFamily_eq_law, beaver, law_map, law_map]
  refine Eq.trans ?_ (law_comp (law_add_right ((c.1 • PQ.1, c.2 • PQ.2) : Thin n m r))
    fun R : Thin n m r => (t.2.1, t.1, fun j => R.1 j * R.2 j))
  refine law_congr fun R => Prod.ext rfl (Prod.ext rfl (funext fun j => ?_))
  show (c.1 * c.2) • errorOf t j + (c.1 • (PQ.1 j * R.2 j) + c.2 • (R.1 j * PQ.2 j)) + R.1 j * R.2 j =
    (R.1 j + c.1 • PQ.1 j) * (R.2 j + c.2 • PQ.2 j)
  simp only [← eq, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
  module

end

variable {D : ℕ} {α : Type} [Setting D α] {d l κ e : ℕ}

/-- Decompose a uniform family. Its list can be simulated, so the two look independent (Lemma 11.1(b)). -/
theorem exists_hidesWord (h : AllDecomposable α d l κ e) :
    ∃ (L E : ℕ) (triple : ∀ a : α, Law (Triple (Fin (L * q a ^ κ)) (Family d l a))) (simulate : _),
      HidesWord triple simulate ∧ ∀ᶠ a in large α, ∀ t ∈ (triple a).support, ∀ j, (errorOf t j).rank ≤ E * q a ^ e := by
  obtain ⟨L, E, run, simulate, hrun, hsimulate, correct, hides⟩ := h
  have uniform : PUniform code fun a : α => Family d l a := by fast
  refine ⟨L, E, fun a => (unif (Family d l a)).bind fun U => (run a () U).map fun y => (y.1, U, y.2),
    fun a => simulate a (), ⟨by fast, by fast, ?_⟩, correct.mono fun a correct t mem j => ?_⟩
  · exact hides.reduce (fun a _ => unif (Family d l a)) (fun _ _ U => ((), U)) (fun _ _ U Γ => .pure (Γ, U))
      (.of_forall fun _ _ => rfl) (.of_forall fun a _ => Law.bind_comm (simulate a ()) (unif (Family d l a)) _)
  · obtain ⟨U, -, mem⟩ := Law.mem_support_bind.1 mem
    obtain ⟨y, hy, rfl⟩ := Law.mem_support_map.1 mem
    rw [errorOf_apply]
    exact correct () U y hy j

/-- Gaussian elimination writes each member of low rank as a product of two thin matrices. -/
theorem exists_factor {n m r : α → ℕ} (hn : PTime code n) (hm : PTime code m) (hr : PTime code r) :
    ∃ factor : ∀ a, (Fin (m a) → Square (n a)) → Thin (n a) (m a) (r a), Fast factor ∧
      ∀ a E j, (E j).rank ≤ r a → (factor a E).1 j * (factor a E).2 j = E j := by
  obtain ⟨P, Q, hP, hQ, eq⟩ := PTime.exists_factorization (e := ext code fun a => Square (n a))
    (μ := fun p => Fin (r p.1)) (A := fun p => if p.2.rank ≤ r p.1 then p.2 else 0) (.const F2) (by fast) (by fast)
    (by fast) fun p => by split_ifs with low <;> simp [low]
  obtain ⟨one, hone, product⟩ : ∃ one : ∀ a, Square (n a) →
      Matrix (Fin (n a)) (Fin (r a)) F2 × Matrix (Fin (r a)) (Fin (n a)) F2,
      Fast one ∧ ∀ a E, E.rank ≤ r a → (one a E).1 * (one a E).2 = E :=
    ⟨fun a E => (P ⟨a, E⟩, Q ⟨a, E⟩), hP.pair hQ, fun a E low => (eq ⟨a, E⟩).trans (ite_eq_left low)⟩
  exact ⟨fun a E => (fun j => (one a (E j)).1, fun j => (one a (E j)).2), by fast, fun a E j => product a (E j)⟩

/-- **A decomposition makes a gate,** whose noise has the rank of the error. -/
theorem exists_hidesGate (h : AllDecomposable α d l κ e) :
    ∃ (L E : ℕ) (ρ : ∀ a : α, Law (GateData (Fin (L * q a ^ κ)) (Family d l a))) (simulate : _),
      HidesGate ρ simulate fun a => noiseFamily (q a ^ l) (q a ^ d) (E * q a ^ e) := by
  obtain ⟨L, E, triple, simulate, ⟨htriple, hsimulate, hides⟩, low⟩ := exists_hidesWord h
  obtain ⟨factor, hfactor, product⟩ := exists_factor (n := fun a : α => q a ^ l) (m := fun a => q a ^ d)
    (r := fun a => E * q a ^ e) (by ptime) (by ptime) (by ptime)
  have add : PAdd code fun a : α => Family d l a := by fast
  refine ⟨L, E, fun a => (triple a).bind fun t => beaver t (factor a (errorOf t)), simulate, by fast, hsimulate, by fast, ?_⟩
  refine Hybrid.use hides (fun a _ y => (noiseFamily (q a ^ l) (q a ^ d) (E * q a ^ e)).map fun N => (y.2, y.1, N))
    (low.mono fun a low c => ?_) (.of_forall fun a _ => Law.ext' fun φ => ?_)
  · exact Law.bind_congr_support (triple a) fun t mem => beaver_map_gateView (fun j => product a _ j (low t mem j)) c
  · simp only [Law.ex_prod, Law.ex_bind, Law.ex_map]
    exact Law.ex_comm _ _ _

end PlantedXor.Garbling
