import OneWayHelp.Machines.Oracles
import Shared.Cryptography.Definitions.Queries

/-!
# Machines ask few queries

Apart from there being only countably many machines, this is all that the separations use about polynomial time.
-/

noncomputable section
namespace OneWayHelp
open Complexity Cryptography

variable {X Y Q A : Type}

/-- Whatever the answers are, the algorithm asks at most `n` queries, and all of them have the property `P`. -/
inductive Within (P : Q → Prop) : ℕ → QueryAlg Q A Y → Prop
  | ret (n : ℕ) (y : Y) : Within P n (.ret y)
  | ask {n : ℕ} {q : Q} {k : A → QueryAlg Q A Y} : P q → (∀ r, Within P n (k r)) → Within P (n + 1) (.ask q k)

theorem Within.mono {P P' : Q → Prop} {n m : ℕ} {a : QueryAlg Q A Y} (h : Within P n a) (le : n ≤ m)
    (imp : ∀ q, P q → P' q) : Within P' m a := by
  induction h generalizing m with
  | ret n y => exact .ret ..
  | ask hq _ ih =>
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    exact .ask (imp _ hq) fun r => ih r (by omega)

theorem Within.asked {P : Q → Prop} {n : ℕ} {a : QueryAlg Q A Y} (h : Within P n a) (O : Q → A) :
    (a.asked O).length ≤ n ∧ ∀ q ∈ a.asked O, P q := by
  induction h with
  | ret n y => exact ⟨Nat.zero_le _, nofun⟩
  | ask hq _ ih => exact ⟨Nat.succ_le_succ (ih _).1, List.forall_mem_cons.2 ⟨hq, (ih _).2⟩⟩

/-- The last `k` rounds of a machine that has had the answers `l`. -/
def lastRounds (M : OracleAlgorithm X Q A Y) (x : X) : ℕ → List A → QueryAlg Q A Y
  | 0, l => .ret (M.output x l)
  | k + 1, l => .ask (M.query x l) fun r => lastRounds M x k (l ++ [r])

variable [Coded X] [Coded Y] [Coded Q] [Coded A]

/-- A polynomial-time machine asks polynomially many queries of polynomial length. -/
theorem exists_queryAlg {M : OracleAlgorithm X Q A Y} (h : M.IsPolyTime) : ∃ c : ℕ, ∀ x, ∃ a : QueryAlg Q A Y,
    Within (codeLength · ≤ (codeLength x + 1) ^ c) ((codeLength x + 1) ^ c) a ∧ ∀ O, a.run O = M.run O x := by
  obtain ⟨c, short⟩ := h.short
  obtain ⟨d, few⟩ := h.rounds.ptime.pbound
  refine ⟨c + d, fun x => ⟨lastRounds M x (M.rounds x) [], ?_, fun O => ?_⟩⟩
  · have within (k : ℕ) (l : List A) (le : l.length + k ≤ M.rounds x) :
        Within (codeLength · ≤ (codeLength x + 1) ^ c) k (lastRounds M x k l) := by
      induction k generalizing l with
      | zero => exact .ret ..
      | succ k ih => exact .ask (short x l (by omega)) fun r => ih _ (by simp; omega)
    refine (within _ [] (by simp)).mono ((few x).trans ?_) fun q le =>
      le.trans (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))
    rw [codeLength_eq]
    exact Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
  · have run (k i : ℕ) : (lastRounds M x k (M.answers O x i)).run O = M.output x (M.answers O x (i + k)) := by
      induction k generalizing i with
      | zero => rfl
      | succ k ih => exact (ih (i + 1)).trans (by rw [Nat.add_right_comm]; rfl)
    exact (run _ 0).trans (by rw [Nat.zero_add]; rfl)

variable {Ω Ω' : Type} [Oracle Ω] [Oracle Ω']

theorem BlackBox.exists_queryAlg {F : Ω → Ω'} (h : BlackBox F) :
    ∃ c : ℕ, ∀ q, ∃ a : QueryAlg (Query Ω) (Answer Ω) (Answer Ω'),
      Within (codeLength · ≤ (codeLength q + 1) ^ c) ((codeLength q + 1) ^ c) a ∧ ∀ O, a.run (ask O) = ask (F O) q :=
  let ⟨_, hM, eq⟩ := h
  (OneWayHelp.exists_queryAlg hM).imp fun _ h q => (h q).imp fun _ h => ⟨h.1, fun O => by rw [h.2, eq]⟩

/-- An efficient sampler is a law of algorithms that ask few queries. -/
theorem OPPT.exists_queryAlg [Nonempty Y] (hΩ : ShortAnswers Ω fun r => r) {μ : Ω → X → Law Y}
    (h : OPPT (fun p : Ω × X => enc p.2) (fun p => μ p.1 p.2) fun p => ask p.1)
    (hY : Recognized (enc : Unit → Tree) fun _ => Y) : ∃ c : ℕ, ∀ x, ∃ L : Law (QueryAlg (Query Ω) (Answer Ω) Y),
      (∀ a ∈ L.support, Within (codeLength · ≤ (codeLength x + 1) ^ c) ((codeLength x + 1) ^ c) a) ∧
      ∀ O, μ O x = L.map (·.run (ask O)) := by
  obtain ⟨r, g, hr, hg, eq⟩ := h
  obtain ⟨b, le⟩ := hr.pbound
  obtain ⟨N, hN, le'⟩ := (((PBound.size (e := (enc : X → Tree))).add (.const 1)).pow b).exists_ptime
  have fits (p : Ω × X) : r p ≤ N p.2 := (le p).trans (le' p.2)
  have coins : PTime (ext (fun p : Ω × X => enc p.2) fun p => Str (N p.2))
      fun q (i : Fin (r q.1)) => q.2 (Fin.castLE (fits q.1) i) := by ptime
  obtain ⟨M, hM, run⟩ := hΩ.exists_algorithm (X := Σ x, Str (N x))
    (f := fun O p => g (O, p.1) fun i => p.2 (Fin.castLE (fits (O, p.1)) i)) Classical.ofNonempty hY
    ((hg.pull (fun q : Σ p : Ω × X, Str (N p.2) => ⟨q.1, fun i => q.2 (Fin.castLE (fits q.1) i)⟩)
      (ptree_ext.node coins)).pull (fun p : Ω × Σ x, Str (N x) => ⟨(p.1, p.2.1), p.2.2⟩) .self)
  obtain ⟨c, h⟩ := OneWayHelp.exists_queryAlg hM
  choose a within same using h
  obtain ⟨B, ⟨d, hd⟩, hB⟩ := (((PBound.size (e := ext enc fun x => Str (N x))).add (.const 1)).pow c).exists_forall_le
    (by ptime)
  refine ⟨d, fun x => ⟨law fun ρ => a ⟨x, ρ⟩, fun _ mem => ?_, fun O => ?_⟩⟩
  · obtain ⟨ρ, rfl⟩ := (mem_support_law ..).1 mem
    have le : (codeLength (⟨x, ρ⟩ : Σ x, Str (N x)) + 1) ^ c ≤ (codeLength x + 1) ^ d := by
      simp only [codeLength_eq]
      exact (hB ⟨x, ρ⟩).trans (hd x)
    exact (within _).mono le fun _ h => h.trans le
  · simp only [law_map, same, run]
    exact (eq (O, x)).trans (law_comp (law_coordinates (Fin.castLE_injective (fits (O, x)))) _).symm

end OneWayHelp
