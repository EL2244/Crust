import DepthHierarchy.UpperBound.Outlines
/-!
# Short arguments

The derivations of Lemmas 11.3(a) and 13.1 are arguments of a fixed number of steps, each of which distinguishes polynomially many
cases or repeats itself along a chain. `Short S H Γ e` says that `Γ` has an outline of cost `breadth^O(e)`. Each rule below adds a
constant to `e`, so the arguments need no further bookkeeping.

It helps to read a goal `Γ` as "assume that every formula of `Γ` is false, and find a contradiction".
-/
namespace DepthHierarchy.Upper
open ProofSystems LK
variable {V : Type} {S : System V} {H H' : Set (Line V)} {Γ Γ' Δ Θ : Line V} {e : ℕ}

/-- The conjunction of the literals `t`. -/
def term (t : List (Literal V)) : Formula V := .and (t.map .lit)

/-- The line `t̄` of their negations. To add it to a goal is to assume that they are all true. -/
def bar (t : List (Literal V)) : Line V := t.map fun l => .lit (negate l)

@[simp] theorem lit_mem_bar {t : List (Literal V)} {l} : .lit l ∈ bar t ↔ negate l ∈ t := by
  simp only [bar, List.mem_map, Formula.lit.injEq]
  exact ⟨by rintro ⟨l, h, rfl⟩; simpa using h, fun h => ⟨_, h, negate_negate l⟩⟩

theorem neg_term (t : List (Literal V)) : (term t).neg = .or (bar t) := by simp [term, bar]

theorem size_term (t : List (Literal V)) : (term t).size = t.length + 1 := by simp [term, Function.comp_def]

/-- The line is short, and its formulas are allowed. -/
structure Fits (S : System V) (Δ : Line V) : Prop where
  length : Δ.length ≤ S.breadth
  allowed : ∀ φ ∈ Δ, S.Allowed φ

theorem Fits.literals {ι : Type} {is : List ι} (h : is.length ≤ S.breadth) (f : ι → Literal V) :
    Fits S (is.map fun i => .lit (f i)) :=
  ⟨by simpa using h, List.forall_mem_map.2 fun _ _ => S.allowed_lit _⟩

theorem Fits.single {φ} (h : S.Allowed φ) : Fits S [φ] := ⟨Nat.le_of_succ_le S.two_le, by simpa using h⟩

def System.budget (S : System V) (e : ℕ) : ℕ := ((S.breadth + 1) ^ 2) ^ e

theorem System.budget_pos (S : System V) (e : ℕ) : 0 < S.budget e := by unfold budget; positivity

theorem System.budget_succ (S : System V) (e : ℕ) : S.budget (e + 1) = (S.breadth + 1) ^ 2 * S.budget e := pow_succ' _ _

theorem System.budget_step (S : System V) (e : ℕ) {m w : ℕ} (hm : m ≤ S.breadth) (hw : w ≤ S.breadth) :
    S.budget e + m * (S.budget e + w) ≤ S.budget (e + 1) := by
  have h₁ := Nat.mul_le_mul hm (Nat.add_le_add_left (hw.trans (Nat.le_mul_of_pos_right _ (S.budget_pos e))) (S.budget e))
  rw [budget_succ]; nlinarith [Nat.zero_le (S.breadth * S.budget e)]

structure Short (S : System V) (H : Set (Line V)) (Γ : Line V) (e : ℕ) : Prop where
  proves : Proves S H Γ (S.budget e)

namespace Short

theorem weaken (h : Short S H Γ e) (hΓ : Γ ⊆ Γ') : Short S H Γ' e := ⟨h.proves.weaken (fun _ => id) hΓ le_rfl⟩

theorem moreLemmas (h : Short S H Γ e) (hH : H ⊆ H') : Short S H' Γ e := ⟨h.proves.weaken hH (fun _ => id) le_rfl⟩

theorem earlier (h : Δ ∈ H) : Short S H (Δ ++ Γ) e := ⟨.earlier h (by simp) (S.budget_pos e)⟩

theorem clause {C} (h : C ∈ S.clauses) (sub : ∀ j, .lit (C j) ∈ Γ) : Short S H Γ e := ⟨.clause h sub (S.budget_pos e)⟩

theorem excludedMiddle (l : Literal V) (h₁ : .lit l ∈ Γ) (h₂ : .lit (negate l) ∈ Γ) : Short S H Γ e :=
  ⟨.excludedMiddle l.1 (by rcases l with ⟨y, _ | _⟩ <;> rintro (_ | _) <;> assumption) (S.budget_pos e)⟩

theorem share (fits : Fits S Δ) (h : Short S H (Δ ++ Γ) e) (rest : Short S (insert Δ H) Γ e) : Short S H Γ (e + 1) :=
  ⟨.share Δ fits.allowed h.proves rest.proves (by have := S.budget_step e (Nat.le_of_succ_le S.two_le) fits.length; omega)⟩

theorem byCases (fits : Fits S Δ) (h : Short S H (Δ ++ Γ) e) (each : ∀ φ ∈ Δ, Short S (insert [φ] H) Γ e) :
    Short S H Γ (e + 1) :=
  ⟨(h.proves.byCases fits.allowed fun φ hφ => (each φ hφ).proves).mono
    (S.budget_step e fits.length (Nat.le_of_succ_le S.two_le))⟩

theorem succ (h : Short S H Γ e) : Short S H Γ (e + 1) := byCases (Δ := []) ⟨by simp, by simp⟩ h (by simp)

/-- A cut on each formula of `Δ`. -/
theorem cutAll (fits : Fits S Δ) (h : Short S H (Δ ++ Γ) e) (each : ∀ φ ∈ Δ, Short S H (φ.neg :: Γ) e) :
    Short S H Γ (e + 2) :=
  byCases fits h.succ fun φ hφ => share (.single (S.allowed_neg (fits.allowed φ hφ)))
    ((each φ hφ).moreLemmas (Set.subset_insert _ _)) ⟨.cut φ (by simp) (by simp) (S.budget_pos e)⟩

theorem orRule (h : .or Θ ∈ Γ) (sub : Δ ⊆ Θ) (fits : Fits S Δ) (rest : Short S H (Δ ++ Γ) e) : Short S H Γ (e + 1) :=
  byCases fits rest fun _ hφ => ⟨.or h (sub hφ) (Set.mem_insert _ _) (S.budget_pos e)⟩

theorem andRule (h : .and Θ ∈ Γ) (fits : Fits S Θ) (each : ∀ θ ∈ Θ, Short S H (θ :: Γ) e) : Short S H Γ (e + 1) :=
  ⟨(Proves.andRule h fits.allowed fun θ hθ => (each θ hθ).proves).mono
    (le_trans (Nat.add_le_add_right (S.budget_pos e) _) (S.budget_step e fits.length S.two_le))⟩

/-- Prove the literals `t` one by one, and then assume them. -/
theorem establish (t : List (Literal V)) (length : t.length ≤ S.breadth) (each : ∀ l ∈ t, Short S H (.lit l :: Γ) e)
    (rest : Short S H (bar t ++ Γ) e) : Short S H Γ (e + 2) :=
  cutAll (.literals length negate) rest (List.forall_mem_map.2 fun l hl => by simpa using each l hl)

/-- Induction along a chain. The lines `L i x` of one round are the lemmas of the next. -/
theorem rounds {ι : Type} [Fintype ι] {q : ℕ} (L : Fin (q + 1) → ι → Line V) (hq : q < S.breadth)
    (hι : Fintype.card ι ≤ S.breadth ^ 2) (fits : ∀ i x, Fits S (L i x)) (base : ∀ x, Short S H (L 0 x ++ Γ) e)
    (step : ∀ (i : Fin q) H', H ⊆ H' → (∀ x, L i.castSucc x ∈ H') → ∀ x, Short S H' (L i.succ x ++ Γ) e) (x : ι) :
    Short S H (L (Fin.last q) x ++ Γ) (e + 2) := by
  have round : ∀ i H n, (∀ z, Short S H (L i z ++ Γ) e) →
      (∀ H', H ⊆ H' → (∀ z, L i z ∈ H') → Proves S H' (L (Fin.last q) x ++ Γ) n) →
      Proves S H (L (Fin.last q) x ++ Γ) (n + Fintype.card ι * (S.budget e + S.breadth)) := fun i H n each rest => by
    simpa using Proves.shareAll (L i) Finset.univ.toList (fun z _ => (fits i z).allowed) (fun z _ => (fits i z).length)
      (fun z _ => ((each z).weaken fun φ => by simp only [List.mem_append]; tauto).proves)
      fun H' sub all => rest H' sub fun z => all z (by simp)
  have upTo : ∀ (i : Fin (q + 1)) n, (∀ H', H ⊆ H' → (∀ z, L i z ∈ H') → Proves S H' (L (Fin.last q) x ++ Γ) n) →
      Proves S H (L (Fin.last q) x ++ Γ) (n + (i + 1) * (Fintype.card ι * (S.budget e + S.breadth))) := fun i => by
    induction i using Fin.induction with
    | zero => exact fun n rest => by simpa using round 0 H n base rest
    | succ i ih =>
      refine fun n rest => (ih _ fun H' sub all =>
        round i.succ H' n (step i H' sub all) fun H'' sub' => rest H'' fun _ h => sub' (sub h)).mono (le_of_eq ?_)
      simp only [Fin.val_castSucc, Fin.val_succ]; ring
  refine ⟨(upTo (Fin.last q) 1 fun H' _ all => .earlier (all x) (by simp) Nat.one_pos).mono ?_⟩
  calc 1 + (q + 1) * (Fintype.card ι * (S.budget e + S.breadth))
      = 1 * 1 + Fintype.card ι * ((q + 1) * (S.budget e + S.breadth)) := by ring
    _ ≤ (S.breadth + 1) ^ 2 * S.budget e + (S.breadth + 1) ^ 2 * ((q + 1) * (S.budget e + S.breadth)) :=
      Nat.add_le_add (Nat.mul_le_mul (Nat.pow_pos (Nat.succ_pos _)) (S.budget_pos e))
        (Nat.mul_le_mul_right _ (hι.trans (Nat.pow_le_pow_left (Nat.le_succ _) 2)))
    _ ≤ S.budget (e + 2) := by
      rw [← Nat.mul_add, S.budget_succ]; exact Nat.mul_le_mul_left _ (S.budget_step e hq le_rfl)

/-- A split clause can be used as it was before it was split: one of its literals is true. -/
theorem splitCases {m : ℕ} {aux : Fin (m + 1) → V} {ℓ : Fin m → Literal V} (hm : m < S.breadth)
    (pieces : ∀ piece, split aux ℓ piece ∈ S.clauses) (each : ∀ j, Short S H (.lit (negate (ℓ j)) :: Γ) e) :
    Short S H Γ (e + 6) := by
  have none : Short S H (.lit (aux (Fin.last m), false) :: Γ) (e + 4) := by
    refine rounds (ι := Unit) (fun j _ => [.lit (aux j, false)]) hm (Nat.pow_pos (by omega))
      (fun _ _ => .single (S.allowed_lit _)) (fun _ => clause (pieces .first) (by simp [split])) (fun j H' sub all _ => ?_) ()
    refine establish [(aux j.castSucc, false), negate (ℓ j)] S.two_le ?_
      (clause (pieces (.step j)) (by simp [split, Fin.forall_fin_succ]))
    simp only [List.forall_mem_cons]
    exact ⟨earlier (all ()), ((each j).moreLemmas sub).weaken (List.cons_subset_cons _ (by simp)), by simp⟩
  exact establish [(aux (Fin.last m), false)] (Nat.le_of_succ_le S.two_le) (by simpa using none)
    (clause (pieces .last) (by simp [split]))

end Short
end DepthHierarchy.Upper
