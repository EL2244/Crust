import OneWayHelp.Separation.OneWorld
import OneWayHelp.Separation.Relative
import OneWayHelp.Statements
import Shared.Cryptography.Ideal.RandomOracle

/-!
# The helper and a one-way function can both be secure

This shows that the hypothesis of the positive result can be met. The table is now a random function. It does not depend
on the helper, so it is stable, and a random function is one-way against few queries.
-/

noncomputable section
namespace OneWayHelp
open Complexity Cryptography Shared Filter

/-- The table of a length-preserving function. -/
abbrev FunctionTable : Type := Answers fun ℓ : ℕ => ℓ

namespace FunctionTable
variable (t : FunctionTable) {n : ℕ}

def toFunction (ℓ : ℕ) (v : Str ℓ) : Str ℓ := t ⟨ℓ, v⟩

/-- The table with a new function at one length. -/
def set (f : Str n → Str n) : FunctionTable := fun p => Function.update t.toFunction n f p.1 p.2

theorem set_self (f : Str n → Str n) (v : Str n) : t.set f ⟨n, v⟩ = f v := by simp [set]

theorem set_of_ne (f : Str n → Str n) {p : Σ ℓ, Str ℓ} (ne : p.1 ≠ n) : t.set f p = t p := by
  simp [set, ne, toFunction]

/-- The random helper and an independent random function. -/
abbrev random : ℕ × Finset (Σ ℓ, Str ℓ) → Law (World × FunctionTable) := randomAnswers fun ℓ _ _ => unif (Str ℓ)

/-- Once the function at the length `n` is drawn, it may be drawn again. -/
theorem ex_random {part : ℕ × Finset (Σ ℓ, Str ℓ)} (drawn : ∀ v, ⟨n, v⟩ ∈ part.2) (φ : World × FunctionTable → ℝ) :
    (random part).ex φ = (random part).ex fun ω => (unif (Str n → Str n)).ex fun f => φ (ω.1, ω.2.set f) := by
  simp only [random, randomAnswers, randomOracles, Law.ex_bind, Law.ex_map]
  refine Law.ex_congr _ fun Z => ?_
  have again := Law.pi_resample (fun p : part.2 => unif (Str p.1.1)) (·.1.1 = n)
  have length := Law.pi_map_comp (fun p : part.2 => unif (Str p.1.1)) (e := fun v => ⟨⟨n, v⟩, drawn v⟩)
    fun _ _ h => by simpa using h
  refine (congrArg (·.ex fun t => φ (Z, fillIn part.2 t)) again.symm).trans
    ((Law.ex_bind ..).trans (Law.ex_congr _ fun old => ?_))
  refine Eq.trans ?_ (congrArg (·.ex fun f => φ (Z, set (fillIn part.2 old) f))
    (length.trans (unif_fun (Str n) (Str n)).symm))
  simp only [Law.ex_map]
  refine Law.ex_congr _ fun new => congrArg (fun t => φ (Z, t)) (funext fun ⟨ℓ, v⟩ => ?_)
  by_cases same : ℓ = n
  · subst same
    rw [set_self, fillIn_of_mem _ (drawn v), ite_eq_left rfl]
  · rw [set_of_ne _ _ same]
    simp [fillIn, Function.updateFinset, same]

end FunctionTable

/-- With everything else fixed, an adversary is a query algorithm for the function at one length. -/
theorem Reads.exists_queryAlg {α : Type} {allowed : (Σ ℓ, Str ℓ) → Prop} {q : ℕ} {g : World → FunctionTable → α}
    (h : Reads allowed q g) (Z : World) (t : FunctionTable) (n : ℕ) :
    ∃ A : QueryAlg (Str n) (Str n) α, A.AtMost q ∧ ∀ f, A.run f = g Z (t.set f) := by
  induction h with
  | const a => exact ⟨.ret a, QueryAlg.atMost_ret a, fun _ => rfl⟩
  | askHelper x g _ ih => exact (ih _).imp fun _ h => ⟨h.1.mono (Nat.le_succ _), h.2⟩
  | askTable p g _ _ ih =>
    choose A few runs using ih
    obtain ⟨ℓ, v⟩ := p
    by_cases same : ℓ = n
    · subst same
      exact ⟨.ask v A, few, fun f => by simp only [FunctionTable.set_self, QueryAlg.run_ask, runs]⟩
    · exact ⟨A (t ⟨ℓ, v⟩), (few _).mono (Nat.le_succ _), fun f => by
        simp only [t.set_of_ne f (p := ⟨ℓ, v⟩) same, runs]⟩

/-- For most oracles, the random function is one-way. -/
theorem mostly_oneWay {Ω : Type} [Oracle Ω] {Φ : World → FunctionTable → Ω} (cheap : Cheap Sigma.fst Φ) :
    HoldsExcept FunctionTable.random (1 / 4) fun ω =>
      (OWF .ordinary).SecureRelativeTo (Φ ω.1 ω.2) (FunctionTable.toFunction ω.2) := by
  have := countable_adversaries (Ω := Ω) (Θ := fun n => Str n → Str n) fun _ => Function.injective_id
  have (n : ℕ) : Nonempty (Answer (Str n → Str n)) := ⟨(0 : Str n)⟩
  choose q poly coins B draws reads using fun A : {A : Ω → ∀ n, Law (Str n → Str n) // BlackBoxPPT A} =>
    cheap.reads A.2 (by polytime : Bounded enc fun n : ℕ => Str n)
  refine (HoldsExcept.negligible
    (fun A n ω => (unif _).ex fun r => inverts (FunctionTable.toFunction ω.2 n) (B A n ω.1 ω.2 r))
    (fun _ _ _ => Law.ex_nonneg _ _ fun _ => Law.pr_nonneg _ _) (fun A n => ?_) fun A => ?_).imp fun ω h A hA d => by
      have same (n : ℕ) : A (Φ ω.1 ω.2) n = _ := draws ⟨A, hA⟩ n ω.1 ω.2
      simpa only [OWF, same, ex_law] using h ⟨A, hA⟩ d
  · refine ((IsLocallyConstant.iff_eventually_eq _).2 fun ω => ?_).continuous
    filter_upwards [eventually_all.2 fun v => eventually_same_entry ω ⟨n, v⟩,
      eventually_all.2 fun r => eventually_all.2 fun y : Str n => (reads A n r y).eventually_eq ω] with ω' table same
    exact Law.ex_congr _ fun r => congrArg₂ inverts (funext table) (funext (same r))
  · refine ⟨fun n => 2 * q A n + 1, ((PolyBounded.const 2).mul (poly A)).add (.const 1), fun n => ?_⟩
    filter_upwards [eventually_all.2 fun v => eventually_entry (⟨n, v⟩ : Σ ℓ, Str ℓ)] with part drawn
    rw [Law.ex_comm]
    refine Law.ex_le_const _ fun r => (FunctionTable.ex_random drawn _).trans_le (Law.ex_le_const _ fun ω => ?_)
    have algorithm (y : Str n) : ∃ C : QueryAlg (Str n) (Str n) (Str n), C.AtMost (q A n) ∧
        ∀ f, C.run f = B A n ω.1 (ω.2.set f) r y := (reads A n r y).exists_queryAlg ω.1 ω.2 n
    choose C few runs using algorithm
    refine le_of_eq_of_le ?_ ((randomOracle_oneWay few).trans_eq ?_)
    · simp only [inverts, FunctionTable.toFunction, FunctionTable.set_self, runs]
      exact Law.ex_comm ..
    · rw [Nat.card_eq_fintype_card, card_str]
      push_cast
      ring

theorem bothCanBeSecure : BothCanBeSecure := by
  have cheap : Cheap Sigma.fst fun Z (t : FunctionTable) => (t.toFunction, Z.toHelper) :=
    cheap_pair (E := FunctionTable.toFunction) .id monotone_id fun n (v : Str n) => ⟨⟨n, v⟩, id, le_rfl, fun _ => rfl⟩
  have secure := cheap.mostly_secure (ν := fun p _ => unif (Str p.1)) .id monotone_id
    fun _ _ => .of_eq (by positivity) fun _ _ => rfl
  obtain ⟨⟨Z, t⟩, accurate, oneWay, secure⟩ :=
    ((mostly_accurate _).and ((mostly_oneWay cheap).and secure)).exists (by norm_num)
  exact ⟨(FunctionTable.toFunction t, World.toHelper Z), ⟨trivial, fun κ => (accurate κ).hasTables⟩,
    oneWay.joint secure (shortAnswers_functions.prod_id shortAnswers_helper) presentable_functions presentable_attacks⟩

end OneWayHelp
