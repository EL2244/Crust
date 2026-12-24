import DepthHierarchy.Arithmetic.Unprovable.Requests
import DepthHierarchy.Adversary
/-!
# The adversary meets any few requests

Suppose that every gate has become a shallow decision tree in the variables of a CNF that has an adversary. To decide a gate, we ask
the adversary the questions of its tree. To find the largest witness, we take the largest one that the adversary could ever confirm,
and keep only the few answers that confirm it. This is Step 4 of the proof of Theorem 17.5.
-/
namespace DepthHierarchy.Arithmetic.Unprovable
open ProofSystems Complexity
open scoped FirstOrder
variable {n : ℕ}

/-! ## The answers are short numbers -/

/-- The length of the value of a term is a polynomial of this degree in the lengths of its variables. -/
def degree : Term n → ℕ
  | .var _ => 1
  | .func _ ts => ∑ i, degree (ts i) + 1

theorem size_eval_le {K : ℕ} (hK : 2 ≤ K) {v : Fin n → ℕ} (hv : ∀ i, (v i).size ≤ K) (t : Term n) :
    (eval v t).size ≤ K ^ degree t := by
  have binary {x y a b : ℕ} (hx : x.size ≤ K ^ a) (hy : y.size ≤ K ^ b) :
      (x + y).size ≤ K ^ (a + b + 1) ∧ (x * y).size ≤ K ^ (a + b + 1) ∧ (2 ^ (x.size * y.size)).size ≤ K ^ (a + b + 1) := by
    have ha : 0 < K ^ a := Nat.pow_pos (by omega)
    have hb : 0 < K ^ b := Nat.pow_pos (by omega)
    have twice : K ^ a * K ^ b * 2 ≤ K ^ (a + b + 1) := by rw [Nat.pow_succ, Nat.pow_add]; exact Nat.mul_le_mul_left _ hK
    have := Nat.le_mul_of_pos_right (K ^ a) hb
    have := Nat.le_mul_of_pos_left (K ^ b) ha
    have := Nat.mul_le_mul hx hy
    have both : (x + 1) * (y + 1) ≤ 2 ^ K ^ (a + b + 1) :=
      (Nat.mul_le_mul (Nat.size_le.1 hx) (Nat.size_le.1 hy)).trans (by
        rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.succ_mul, Nat.mul_succ] at both
    exact ⟨Nat.size_le.2 (by omega), Nat.size_le.2 (by omega), by rw [Nat.size_pow]; omega⟩
  induction t with
  | var i =>
    obtain ⟨⟨⟩⟩ | i := i
    exact (hv i).trans (Nat.pow_one K).ge
  | func f ts ih =>
    have unary (i) := (ih i).trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
    cases f <;> simp only [degree, Fin.sum_univ_one, Fin.sum_univ_two]
    case zero => exact Nat.size_zero.trans_le (Nat.zero_le _)
    case succ => exact (binary (b := 0) (ih 0) Nat.size_one.le).1
    case half => exact (Nat.size_le_size (Nat.div_le_self _ 2)).trans (unary 0)
    case len => exact (Nat.size_le.2 Nat.lt_two_pow_self).trans (unary 0)
    case add => exact (binary (ih 0) (ih 1)).1
    case mul => exact (binary (ih 0) (ih 1)).2.1
    case smash => exact (binary (ih 0) (ih 1)).2.2

/-- A bound on the answer. -/
def Request.bound : {n : ℕ} → Request n → Term n
  | _, .value t => t
  | _, .bit | _, .gate _ => 0
  | _, .witness _ _ | _, .unconfirmed _ => &0

/-- Meeting the request takes the values of `(ℓ + 2) ^ r.effort` gates. -/
def Request.effort : {n : ℕ} → Request n → ℕ
  | _, .value _ | _, .bit => 0
  | _, .gate φ | _, .witness φ _ => nesting φ
  | _, .unconfirmed φ => nesting φ + 1

open Classical in
/-- The gates that may have to be decided, when the request is made about numbers of at most `ℓ` digits. -/
noncomputable def Request.gates (ℓ : ℕ) : {n : ℕ} → Request n → Finset Gate
  | n, .gate φ => (Fintype.piFinset fun _ : Fin n => Finset.range (2 ^ ℓ)).image (.fails φ)
  | _, _ => ∅

noncomputable def Name.gates (ℓ : ℕ) : Name → Finset Gate
  | .input => ∅
  | .answer r _ => r.gates ℓ

/-- One constant that bounds all the exponents that come from a request. -/
def Name.size : Name → ℕ
  | .input => 0
  | @answer n r _ => n + r.effort + degree r.bound

def Name.height : Name → ℕ
  | .input => 0
  | .answer _ v => (Finset.univ.sup fun i => (v i).height) + 1

/-! ## The adversary's answers -/

variable {V : Type} {τ : CNF V} {t d ℓ D m m' : ℕ} {H : PartialAssignment V → Prop} {tree : Gate → DecisionTree V Bool}
  {π : PartialAssignment V} {P Q : Set (Literal Gate) → Prop}

variable (H tree) in
/-- After the answers `π`, the adversary can give `m` more, such that the gates have the property `P` whatever is asked later. -/
def CanEnsure (π : PartialAssignment V) (m : ℕ) (P : Set (Literal Gate) → Prop) : Prop :=
  ∃ π', H π' ∧ π ⊆ π' ∧ π'.length ≤ π.length + m ∧ ∀ π'', H π'' → π' ⊆ π'' → P (known tree (answers π''))

theorem CanEnsure.mono (h : CanEnsure H tree π m P) (hm : m ≤ m') (hPQ : ∀ L, P L → Q L) : CanEnsure H tree π m' Q :=
  h.imp fun _ ⟨h₁, h₂, h₃, h₄⟩ => ⟨h₁, h₂, by omega, fun π'' h hs => hPQ _ (h₄ π'' h hs)⟩

/-- A gate is decided by asking the questions of its tree. -/
theorem ensure_decided (S : τ.Strategy t H) (hπ : H π) (room : π.length + m ≤ t) {g : Gate} (shallow : (tree g).depth ≤ m)
    (decides : LocallyDecides τ (tree g) fun π => P (known tree π)) : CanEnsure H tree π m fun L => (g, false) ∈ L ↔ ¬P L := by
  obtain ⟨π', b, h', sub, short, reaches⟩ := ask S (tree g) hπ (by omega)
  refine ⟨π', h', sub, by omega, fun π'' h'' sub' => ?_⟩
  have right := decides _ (consistent_answers S h'')
  have reaches := reaches.mono (answers_mono sub')
  refine ⟨fun h => by simpa using right false h, fun h => ?_⟩
  cases b
  exacts [reaches, absurd ((right true reaches).1 rfl) h]

/-- Of some narrow DNFs, the adversary makes true the last one that it can. -/
theorem ensure_largest (S : τ.Strategy t H) (hπ : H π) (shallow : ∀ g, (tree g).depth ≤ D) {w bound : ℕ}
    {R : ℕ → Set (Literal Gate) → Prop} (narrow : ∀ z ≤ bound, Narrow w (R z)) :
    ∃ x ≤ bound, CanEnsure H tree π (w * D) fun L => ∀ z ≤ bound, R z L → z ≤ x ∧ R x L := by
  classical
  let Possible z := ∃ π', H π' ∧ π ⊆ π' ∧ R z (known tree (answers π'))
  have le := Nat.findGreatest_le (P := Possible) bound
  refine ⟨_, le, ?_⟩
  by_cases some : ∃ z ≤ bound, Possible z
  · obtain ⟨z, hz, possible⟩ := some
    obtain ⟨π', h', sub, holds⟩ := Nat.findGreatest_spec (P := Possible) hz possible
    obtain ⟨reason, short, sub', enough⟩ := (narrow _ le).comp_known shallow _ holds
    refine ⟨π ++ reason, S.forget π' _ h' (List.append_subset.2 ⟨sub, sub'⟩), List.subset_append_left _ _,
      by rw [List.length_append]; omega, fun π'' h'' sub'' z hz holds => ?_⟩
    obtain ⟨old, new⟩ := List.append_subset.1 sub''
    exact ⟨Nat.le_findGreatest hz ⟨π'', h'', old, holds⟩, enough _ fun _ hl => new hl⟩
  · exact ⟨π, hπ, List.Subset.refl _, by omega, fun π' h' sub z hz holds => absurd ⟨z, hz, π', h', sub, holds⟩ some⟩

/-- The adversary can meet any one request. -/
theorem ensure_meets (S : τ.Strategy t H) (hπ : H π) (shallow : ∀ g, (tree g).depth ≤ D) (r : Request n) (v : Fin n → ℕ)
    (enough : (ℓ + 2) ^ r.effort * D ≤ m) (room : π.length + m ≤ t)
    (decides : ∀ g ∈ r.gates ℓ, 0 < g.level → g.level ≤ d → LocallyDecides τ (tree g) fun π => g.Fires ℓ (known tree π)) :
    ∃ x ≤ eval v r.bound, CanEnsure H tree π m fun L => Meets d ℓ L r v x := by
  have fits g : (tree g).depth ≤ m := (shallow g).trans ((Nat.le_mul_of_pos_left D (Nat.pow_pos (by omega))).trans enough)
  cases r with
  | value t => exact ⟨eval v t, le_rfl, π, hπ, List.Subset.refl _, by omega, fun _ _ _ => rfl⟩
  | bit =>
    exact ⟨0, le_rfl, ensure_decided (P := fun L => (Gate.bit (v 0), true) ∈ L) S hπ room (fits (.bit (v 0)))
      fun π hπ b hb => ⟨fun e => by subst e; exact hb, hb.unique hπ⟩⟩
  | gate φ =>
    refine ⟨0, le_rfl, ?_⟩
    by_cases h : rank φ false < d ∧ ∀ i, (v i).size ≤ ℓ
    · have mem : .fails φ v ∈ (Request.gate φ).gates ℓ := by
        simpa [Request.gates, ← Nat.size_le] using h.2
      exact (ensure_decided S hπ room (fits _) (decides _ mem (Nat.succ_pos _) h.1)).mono le_rfl fun L decided _ _ => decided
    · exact ⟨π, hπ, List.Subset.refl _, by omega, fun _ _ _ h₁ h₂ => absurd ⟨h₁, h₂⟩ h⟩
  | witness φ b =>
    obtain ⟨x, le, h⟩ := ensure_largest (bound := v 0) S hπ shallow fun z _ => narrow_forces ℓ φ (Fin.snoc (Fin.tail v) z) b
    exact ⟨x, le, h.mono enough fun L largest => ⟨le, largest⟩⟩
  | unconfirmed φ =>
    -- Take the largest `x` such that `φ` is confirmed for all smaller numbers.
    obtain ⟨x, le, h⟩ := ensure_largest (bound := min (v 0) ℓ) (w := (ℓ + 2) ^ (nesting φ + 1)) S hπ shallow fun x hx =>
      (narrow_forall_lt (fun z => narrow_forces ℓ φ (Fin.snoc (Fin.tail v) z) true) x).mono
        (by rw [Nat.pow_succ']; exact Nat.mul_le_mul_right _ (by omega))
    have le : x ≤ v 0 := by omega
    refine ⟨x, le, h.mono enough fun L largest => ⟨le, fun few confirmed z hz => ?_⟩⟩
    have upto := Nat.forall_lt_succ_right.2 ⟨(largest 0 (Nat.zero_le _) nofun).2, confirmed⟩
    have := fun h => (largest (x + 1) h upto).1
    exact upto z (by omega)

/-- **The adversary can meet any few requests,** one after the other, starting from the input `b`. -/
theorem ensure_all (S : τ.Strategy t H) (start : H π) (shallow : ∀ g, (tree g).depth ≤ D) {b K s : ℕ} (hK : 2 ≤ K)
    (hb : b.size ≤ K) (hs : 1 ≤ s) (enough : (ℓ + 2) ^ s * D ≤ m) (F : Finset Name) (small : ∀ a ∈ F, a.size ≤ s)
    (room : π.length + F.card * m ≤ t)
    (decides : ∀ a ∈ F, ∀ g ∈ a.gates ℓ, 0 < g.level → g.level ≤ d →
      LocallyDecides τ (tree g) fun π => g.Fires ℓ (known tree π)) :
    ∃ c : Name → ℕ, c .input = b ∧ (∀ a, (c a).size ≤ K ^ s ^ F.card) ∧
      CanEnsure H tree π (F.card * m) fun L => ∀ a ∈ F, a.Met d ℓ L c := by
  classical
  induction F using Finset.induction_on_max_value Name.height with
  | empty => exact ⟨fun _ => b, rfl, by simpa using fun _ => hb, π, start, by simp⟩
  | insert a F new highest ih =>
    rw [Finset.card_insert_of_notMem new, Nat.succ_mul] at room ⊢
    rw [Finset.forall_mem_insert] at small decides
    obtain ⟨c, input, short, π, hπ, old, few, met⟩ := ih small.2 (by omega) decides.2
    have short' a : (c a).size ≤ K ^ s ^ (F.card + 1) :=
      (short a).trans (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right hs (Nat.le_succ _)))
    cases a with
    | input =>
      exact ⟨c, input, short', π, hπ, old, by omega, fun π' h' sub =>
        (Finset.forall_mem_insert _ _ _).2 ⟨trivial, met π' h' sub⟩⟩
    | @answer n r v =>
      have : n + r.effort + degree r.bound ≤ s := small.1
      obtain ⟨x, le, π', h', sub, few', meets⟩ := ensure_meets (d := d) S hπ shallow r (c ∘ v)
        ((Nat.mul_le_mul_right D (Nat.pow_le_pow_right (by omega) (by omega))).trans enough) (by omega) decides.1
      -- No request so far is about the new answer.
      have unchanged {n'} {r' : Request n'} {v'} (h : (Name.answer r' v').height ≤ (Name.answer r v).height) :
          Function.update c (.answer r v) x ∘ v' = c ∘ v' := by
        refine funext fun i => Function.update_of_ne (fun e => ?_) _ _
        have := Finset.le_sup (f := fun i => (v' i).height) (Finset.mem_univ i)
        rw [← e, Name.height] at h
        omega
      refine ⟨Function.update c (.answer r v) x, by simpa using input, fun a => ?_, π', h', List.Subset.trans old sub, by omega,
        fun π'' h'' sub' => (Finset.forall_mem_insert _ _ _).2 ⟨?_, fun a ha => ?_⟩⟩
      · by_cases e : a = .answer r v
        · have two : 2 ≤ K ^ s ^ F.card := hK.trans (Nat.le_self_pow (Nat.pow_pos hs).ne' K)
          rw [e, Function.update_self, Nat.pow_succ, Nat.pow_mul]
          exact (Nat.size_le_size le).trans
            ((size_eval_le two (fun i => short (v i)) _).trans (Nat.pow_le_pow_right (by omega) (by omega)))
        · rw [Function.update_of_ne e]; exact short' a
      · rw [Name.Met, unchanged le_rfl, Function.update_self]
        exact meets π'' h'' sub'
      · cases a with
        | input => trivial
        | answer r' v' =>
          rw [Name.Met, unchanged (highest _ ha), Function.update_of_ne fun e => new (by rwa [← e])]
          exact met π'' h'' (List.Subset.trans sub sub') _ ha

end DepthHierarchy.Arithmetic.Unprovable
