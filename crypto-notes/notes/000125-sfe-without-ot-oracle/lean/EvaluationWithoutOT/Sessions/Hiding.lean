import EvaluationWithoutOT.Sessions.Oracle
import EvaluationWithoutOT.Background.Numbers
import EvaluationWithoutOT.Background.Algorithms

/-!
# The honest key stays hidden

This is the first step of Lemma 7.3 and of Proposition 8.2. Even an algorithm that is given the honest public key, and
the whole session of every header, is unlikely to name the honest secret key. To see this, draw a second key as a decoy.
Exchanging the cells of the two keys changes nothing that the algorithm sees until it names one of them, so it is just
as likely to name the decoy first.
-/

noncomputable section
namespace EvaluationWithoutOT
open Cryptography (QueryAlg)

variable {Addr Req Ans α : Type} (S : ℕ → Service Addr Req Ans)

/-- The session that a header names. -/
def sessionOf (O : Tables Addr) (H : Header) : Option (Addr → ℕ) := (resolve S O H).map (session O H.κ)

/-- What may be given away about a secret key: its public key, the public keys of the other role, and the session of
every header. -/
structure Surroundings (Addr : Type) where
  pk : ℕ
  others : ℕ → ℕ
  session : Header → Option (Addr → ℕ)

def surroundings (O : Tables Addr) (k : Key) : Surroundings Addr :=
  ⟨O (.gen k), fun b => O (.gen ⟨k.κ, !k.role, b⟩), sessionOf S O⟩

/-- The query contains the secret key `k`. -/
def Query.Mentions (k : Key) : Query Req → Prop
  | .gen k' => k' = k
  | .test _ => False
  | .ask H shown _ => H.κ = k.κ ∧ shown k.role = some k.val

/-! ## Renaming secret keys -/

/-- An exchange of secret keys in pairs, within each security parameter and role. -/
structure Renaming where
  key : ℕ → Role → ℕ → ℕ
  twice : ∀ κ j v, key κ j (key κ j v) = v
  valid : ∀ κ j v, key κ j v < (S κ).keys ↔ v < (S κ).keys

variable {S} {s : ℕ} {μ : Law (Tables Addr)} {known : Finset Key}

namespace Renaming
variable (π : Renaming S) (O : Tables Addr)

/-- The cell that takes the place of a given one. -/
def cell : Cell Addr → Cell Addr
  | .gen k => .gen ⟨k.κ, k.role, π.key k.κ k.role k.val⟩
  | .data κ sk a => .data κ (if ∀ j, sk j < (S κ).keys then fun j => π.key κ j (sk j) else sk) a

/-- The tables after the renaming. -/
def tables : Tables Addr := fun c => O (π.cell c)

theorem cell_cell (c : Cell Addr) : π.cell (π.cell c) = c := by
  cases c with
  | gen k => simp only [cell, π.twice]
  | data κ sk a =>
    by_cases h : ∀ j, sk j < (S κ).keys
    · simp only [cell, h, π.valid, π.twice, implies_true, ite_true]
    · simp only [cell, ite_eq_right h]

theorem isKeyFor (p : PublicKey) (v : ℕ) : IsKeyFor S (π.tables O) p v ↔ IsKeyFor S O p (π.key p.κ p.role v) :=
  and_congr (π.valid ..).symm Iff.rfl

theorem resolve_eq (H : Header) : resolve S (π.tables O) H = (resolve S O H).map fun sk j => π.key H.κ j (sk j) := by
  refine Option.ext fun sk => ?_
  simp only [Option.map_eq_some_iff, resolve, theOnly_eq_some, isKeyFor]
  constructor
  · refine fun ⟨h, only⟩ => ⟨_, ⟨h, fun b hb => ?_⟩, by simp only [π.twice]⟩
    rw [← only (fun j => π.key H.κ j (b j)) (by simpa only [π.twice] using hb)]
    simp only [π.twice]
  · rintro ⟨a, ⟨h, only⟩, rfl⟩
    refine ⟨by simpa only [π.twice] using h, fun b hb => ?_⟩
    rw [← only _ hb]
    simp only [π.twice]

theorem session_eq {H : Header} {sk : Role → ℕ} (found : resolve S O H = some sk) :
    session (π.tables O) H.κ (fun j => π.key H.κ j (sk j)) = session O H.κ sk := funext fun a => by
  have valid (j) : sk j < (S H.κ).keys := ((theOnly_eq_some.1 found).1 j).1
  simp only [session, tables, cell, π.valid, valid, implies_true, ite_true, π.twice]

/-- A header names the same session as before. -/
theorem sessionOf_eq : sessionOf S (π.tables O) = sessionOf S O := funext fun H => by
  rw [sessionOf, sessionOf, resolve_eq]
  cases found : resolve S O H with
  | none => rfl
  | some sk => exact congrArg some (π.session_eq O found)

/-- A query notices the renaming only if it contains a key that has moved. -/
theorem oracle_eq {q : Query Req} (fixed : ∀ k, q.Mentions k → π.key k.κ k.role k.val = k.val) :
    oracle S (π.tables O) q = oracle S O q := by
  cases q with
  | gen k => simp only [oracle, tables, cell, fixed k rfl]
  | test p =>
    refine congrArg Answer.bit (decide_eq_decide.2 ?_)
    simp only [isKeyFor]
    exact ⟨fun ⟨_, h⟩ => ⟨_, h⟩, fun ⟨v, h⟩ => ⟨π.key p.κ p.role v, by rwa [π.twice]⟩⟩
  | ask H shown r =>
    simp only [oracle, resolve_eq]
    cases found : resolve S O H with
    | none => rfl
    | some sk =>
      have still (j v) (h : shown j = some v) : shown j = some (π.key H.κ j v) :=
        h.trans (congrArg some (fixed ⟨H.κ, j, v⟩ ⟨rfl, h⟩).symm)
      have roles (j) : shown j = some (π.key H.κ j (sk j)) ↔ shown j = some (sk j) :=
        ⟨fun h => by simpa only [π.twice] using still j _ h, still j _⟩
      simp only [Option.map_some, roles, π.session_eq O found]

/-- Renaming keys that are not known does not change a source. -/
theorem map_source (src : IsSource S s μ known)
    (moved : ∀ κ j v, π.key κ j v ≠ v → κ ≤ s ∧ v < (S κ).keys ∧ ⟨κ, j, v⟩ ∉ known) : μ.map π.tables = μ := by
  have moved' (κ j v) (h : π.key κ j v ≠ v) := moved κ j (π.key κ j v) (by rw [π.twice]; exact h.symm)
  refine (src.indep.comp (Function.LeftInverse.injective π.cell_cell)).ext src.indep fun c => ?_
  rw [Law.map_map]
  rcases c with ⟨κ, j, v⟩ | ⟨κ, sk, a⟩
  · by_cases h : π.key κ j v = v
    · simp only [cell, h]
    obtain ⟨le, valid, new⟩ := moved _ _ _ h
    obtain ⟨-, valid', new'⟩ := moved' _ _ _ h
    exact src.alike κ le j _ valid' v valid new' new
  by_cases valid : ∀ j, sk j < (S κ).keys
  swap
  · simp only [cell, ite_eq_right valid]
  simp only [cell, ite_eq_left valid]
  by_cases h : ∀ j, π.key κ j (sk j) = sk j
  · simp only [h]
  -- The session and its image both have an unknown key, so both are fresh.
  obtain ⟨j, h⟩ := not_forall.1 h
  obtain ⟨le, -, new⟩ := moved _ _ _ h
  obtain ⟨-, -, new'⟩ := moved' _ _ _ h
  simpa only [Law.map_map, session] using congrArg (Law.map · (· a))
    ((src.fresh κ le (fun j => π.key κ j (sk j)) (fun j => (π.valid ..).2 (valid j)) ⟨j, new'⟩).trans
      (src.fresh κ le sk valid ⟨j, new⟩).symm)

/-- The exchange of the two keys `a` and `b` of the role `j`. -/
def swap {κ a b : ℕ} (j : Role) (va : a < (S κ).keys) (vb : b < (S κ).keys) : Renaming S where
  key κ' j' v := if κ' = κ ∧ j' = j then Equiv.swap a b v else v
  twice := by grind
  valid := by grind

theorem surroundings_swap {κ a b : ℕ} (j : Role) (va : a < (S κ).keys) (vb : b < (S κ).keys) :
    surroundings S ((swap j va vb).tables O) ⟨κ, j, b⟩ = surroundings S O ⟨κ, j, a⟩ := by
  rw [surroundings, sessionOf_eq]
  simp [surroundings, tables, cell, swap]

end Renaming

/-! ## The decoy -/

/-- If two oracles differ only on the queries in `P` and `P'`, an algorithm meets these first at the same query. -/
theorem first_asked {Q R : Type} {O O' : Q → R} {P P' : Q → Prop} (same : ∀ q, ¬P q → ¬P' q → O' q = O q)
    (A : QueryAlg Q R α) (h : ∃ q ∈ A.asked O, P q) : (∃ q ∈ A.asked O, P' q) ∨ ∃ q ∈ A.asked O', P q := by
  induction A with
  | ret a => simp at h
  | ask q k ih =>
    by_cases h₁ : P q
    · exact .inr ⟨q, by simp, h₁⟩
    by_cases h₂ : P' q
    · exact .inl ⟨q, by simp, h₂⟩
    simpa [h₁, h₂, same q h₁ h₂] using ih (O q) (by simpa [h₁] using h)

/-- A key that was drawn independently of some queries is unlikely to be in them. -/
theorem pr_mentioned_le {N : ℕ} (pos : 0 < N) (κ : ℕ) (j : Role) (known : Finset Key) (l : List (Query Req)) :
    ((uniformBelow N).pr fun a => ⟨κ, j, a⟩ ∈ known ∨ ∃ x ∈ l, x.Mentions ⟨κ, j, a⟩) ≤
      (l.length + known.card) / N := by
  let named : Query Req → ℕ | .gen k => k.val | .test _ => 0 | .ask _ shown _ => (shown j).getD 0
  refine (pr_uniformBelow_le pos ((l.map named).toFinset ∪ known.image Key.val) ?_).trans
    (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
  · rintro a - (h | ⟨x, hx, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem Key.val h)
    · refine Finset.mem_union_left _ (List.mem_toFinset.2 (List.mem_map.2 ⟨x, hx, ?_⟩))
      cases x with
      | gen k => exact congrArg Key.val h
      | test p => exact h.elim
      | ask H shown r => exact congrArg (·.getD 0) h.2
  · exact_mod_cast (Finset.card_union_le ..).trans
      (Nat.add_le_add ((List.toFinset_card_le _).trans (List.length_map named (as := l)).le) Finset.card_image_le)

variable {A : Surroundings Addr → QueryAlg (Query Req) (Answer Ans) α} {κ q : ℕ}

variable (S known A) in
/-- The key `k` is known beforehand, or the algorithm names it when it is given the surroundings of `honest`. -/
def Exposes (honest k : Key) (O : Tables Addr) : Prop :=
  k ∈ known ∨ ∃ x ∈ (A (surroundings S O honest)).asked (oracle S O), x.Mentions k

/-- The algorithm knows nothing about the decoy `b`. -/
theorem decoy_hidden (few : ∀ x, (A x).AtMost q) (pos : 0 < (S κ).keys) (j : Role) (honest : Key) :
    ((uniformBelow (S κ).keys).ex fun b => μ.pr (Exposes S known A honest ⟨κ, j, b⟩)) ≤
      (q + known.card) / (S κ).keys := by
  rw [← Law.pr_prod _ μ fun x => Exposes S known A honest ⟨κ, j, x.1⟩ x.2, Law.pr_prod']
  refine Law.ex_le_const _ fun O =>
    (pr_mentioned_le pos κ j known ((A (surroundings S O honest)).asked (oracle S O))).trans ?_
  gcongr
  exact (few _).length_le _

/-- Suppose that the algorithm names the honest key `a` before the decoy `b`. With the two keys exchanged it still
names `a`, which is then the decoy. -/
theorem IsSource.pr_exposes_le (src : IsSource S s μ known) (le : κ ≤ s) (j : Role) {a b : ℕ} (va : a < (S κ).keys)
    (vb : b < (S κ).keys) : μ.pr (Exposes S known A ⟨κ, j, a⟩ ⟨κ, j, a⟩) ≤
      μ.pr (Exposes S known A ⟨κ, j, a⟩ ⟨κ, j, b⟩) + μ.pr (Exposes S known A ⟨κ, j, b⟩ ⟨κ, j, a⟩) := by
  by_cases old : (⟨κ, j, b⟩ : Key) ∈ known ∨ (⟨κ, j, a⟩ : Key) ∈ known
  · exact μ.pr_le_add fun O _ => old.imp .inl .inl
  let π := Renaming.swap j va vb
  have renamed (E : Tables Addr → Prop) : μ.pr E = μ.pr fun O => E (π.tables O) := by
    rw [← Law.pr_map μ π.tables E, π.map_source src fun κ' j' v => by simp only [π, Renaming.swap]; grind]
  have unnoticed (O : Tables Addr) (x : Query Req) (notA : ¬x.Mentions ⟨κ, j, a⟩) (notB : ¬x.Mentions ⟨κ, j, b⟩) :
      oracle S (π.tables O) x = oracle S O x :=
    π.oracle_eq O fun ⟨κ', j', v⟩ h => by simp only [π, Renaming.swap]; grind
  rw [renamed (Exposes S known A ⟨κ, j, b⟩ ⟨κ, j, a⟩)]
  refine μ.pr_le_add fun O exposed => ?_
  exact (first_asked (unnoticed O) _ (Or.resolve_left exposed fun h => old (.inr h))).imp .inr
    fun h => .inr (Renaming.surroundings_swap O j va vb ▸ h)

/-- **The honest key stays hidden.** It is exposed at most twice as often as a decoy. -/
theorem IsSource.key_hidden (src : IsSource S s μ known) (le : κ ≤ s) (pos : 0 < (S κ).keys) (j : Role)
    (A : Surroundings Addr → QueryAlg (Query Req) (Answer Ans) α) (few : ∀ x, (A x).AtMost q) :
    ((uniformBelow (S κ).keys).ex fun a => μ.pr (Exposes S known A ⟨κ, j, a⟩ ⟨κ, j, a⟩)) ≤
      2 * (q + known.card) / (S κ).keys := by
  let keys := uniformBelow (S κ).keys
  let chance (honest k : ℕ) : ℝ := μ.pr (Exposes S known A ⟨κ, j, honest⟩ ⟨κ, j, k⟩)
  calc _ ≤ keys.ex fun a => keys.ex fun b => chance a b + chance b a :=
        Law.ex_mono_support _ fun a ha => Law.const_le_ex_support _ fun b hb =>
          src.pr_exposes_le le j ((mem_support_uniformBelow pos).1 ha) ((mem_support_uniformBelow pos).1 hb)
    _ = 2 * keys.ex fun a => keys.ex (chance a) := by
        simp only [Law.ex_add]
        rw [Law.ex_comm _ _ fun a b => chance b a, two_mul]
    _ ≤ _ := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (Law.ex_le_const _ fun a => decoy_hidden few pos j _) zero_le_two

end EvaluationWithoutOT
