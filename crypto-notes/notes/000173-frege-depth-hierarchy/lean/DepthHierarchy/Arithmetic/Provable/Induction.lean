import DepthHierarchy.Arithmetic.Provable.Definable
/-!
# Induction in a model of Tⁱ₂(α)

Induction holds for Πᵇᵢ(α) properties too. And if a new oracle has both a Σᵇ₂(α) and a Πᵇ₂(α) definition, then changing to it
costs one level of induction.
-/
namespace DepthHierarchy.Arithmetic.Provable
open FirstOrder
variable {M : Type} [Numbers M] {α β : M → Prop} {n i j : ℕ}

/-- `R` is definable, whichever variables are put for its argument and its parameters. -/
abbrev DefinablePredicate (i : ℕ) (p : Bool) (R : Predicate n) : Prop :=
  ∀ (m : ℕ) (r : Fin n → Fin m) (k : Fin m), Definable i p fun M _ α v => R M α (fun j => v (r j)) (v k)

theorem sigma_induction (T : Induction i α) (R : Predicate n) (v : Fin n → M)
    (hR : Definable (n := n + 1) i true fun M _ α v => R M α (fun k => v k.castSucc) (v (.last n)))
    (zero : R M α v 0) (step : ∀ x, R M α v x → R M α v (x + 1)) (x : M) : R M α v x := by
  obtain ⟨φ, hφ, e⟩ := hR
  have same : ∀ x, Sat α φ (Fin.snoc v x) ↔ R M α v x := fun x => by simp [e]
  exact (same x).1 (T n φ hφ v ((same 0).2 zero) (fun x h => (same _).2 (step x ((same x).1 h))) x)

theorem exists_pred (T : Induction 1 α) (x : M) : x = 0 ∨ ∃ y ≤ x, x = y + 1 :=
  sigma_induction T (fun _ _ _ _ x => x = 0 ∨ ∃ y ≤ x, x = y + 1) ![] (by definable) (.inl rfl)
    (fun x _ => .inr ⟨x, le_add x 1, rfl⟩) x

/-- Division with remainder. -/
theorem exists_remainder (T : Induction 1 α) {a : M} (pos : 0 < a) (r : M) : ∃ u ≤ r, ∃ w < a, r = a * u + w := by
  have zero : ∃ u ≤ (0 : M), ∃ w < a, 0 = a * u + w := ⟨0, le_rfl, 0, pos, by simp⟩
  have step : ∀ r : M, (∃ u ≤ r, ∃ w < a, r = a * u + w) → ∃ u ≤ r + 1, ∃ w < a, r + 1 = a * u + w := by
    rintro r ⟨u, hu, w, hw, e⟩
    obtain carry | small := (add_one_le_iff.2 hw).eq_or_lt
    · exact ⟨u + 1, by gcongr, 0, pos, by rw [e, add_assoc, carry, mul_add_one, add_zero]⟩
    · exact ⟨u, hu.trans (le_add r 1), w + 1, small, by rw [e, add_assoc]⟩
  exact sigma_induction T (fun _ _ _ v r => ∃ u ≤ r, ∃ w < v 0, r = v 0 * u + w) ![a] (by definable) zero step r

/-- Induction for a Σᵇᵢ(α) property, from 0 up to the first parameter. -/
theorem sigma_induction_to (T : Induction i α) (R : Predicate (n + 1)) (v : Fin (n + 1) → M) (hR : DefinablePredicate i true R)
    (zero : R M α v 0) (step : ∀ x < v 0, R M α v x → R M α v (x + 1)) : R M α v (v 0) :=
  sigma_induction T (fun M _ α v x => x ≤ v 0 → R M α v x) v
    ((Definable.le (.var _) (.var _)).implies (hR _ Fin.castSucc (.last _))) (fun _ => zero)
    (fun x h hx => have lt := add_one_le_iff.1 hx; step x lt (h lt.le)) (v 0) le_rfl

/-- The same for a Πᵇᵢ(α) property. If it failed at the end, its failure would travel down to 0. -/
theorem pi_induction_to (T : Induction (i + 1) α) (R : Predicate (n + 1)) (v : Fin (n + 1) → M)
    (hR : DefinablePredicate (i + 1) false R) (zero : R M α v 0) (step : ∀ x < v 0, R M α v x → R M α v (x + 1)) :
    R M α v (v 0) := by
  by_contra fails
  have down : ∀ x, ∃ y ≤ v 0, x + y = v 0 ∧ ¬R M α v y := by
    refine sigma_induction T (fun M _ α v x => ∃ y ≤ v 0, x + y = v 0 ∧ ¬R M α v y) v ?_ ⟨v 0, le_rfl, zero_add _, fails⟩ ?_
    · apply Definable.exists_le (.var _)
      exact .and (by definable) (hR _ (fun j => j.castSucc.castSucc) (.last _)).dual
    · rintro x ⟨y, hy, sum, bad⟩
      obtain rfl | ⟨z, -, rfl⟩ := exists_pred (T.mono (Nat.le_add_left 1 i)) y
      · exact (bad zero).elim
      · have lt := add_one_le_iff.1 hy
        exact ⟨z, lt.le, by rw [add_assoc, add_comm 1, sum], fun h => bad (step z lt h)⟩
  obtain ⟨y, -, sum, -⟩ := down (v 0 + 1)
  exact ((lt_succ _).trans_le (le_add _ y)).ne' sum

/-! ## Changing the oracle -/

/-- The same term, with a new first variable that it ignores. -/
def shift (t : Term n) : Term (n + 1) := t.relabel (Sum.map id Fin.succ)

@[simp] theorem eval_shift (v : Fin (n + 1) → M) (t : Term n) : eval v (shift t) = eval (fun k => v k.succ) t := by
  simp only [eval, shift, Language.Term.realize_relabel, Sum.elim_comp_map]
  rfl

theorem likeTerm_eval {m : ℕ} (t : Term n) (r : Fin n → Fin m) : LikeTerm fun _ _ v => eval (fun k => v (r k)) t := by
  simpa only [eval, Language.Term.realize_relabel, Sum.elim_comp_map] using! LikeTerm.term (t.relabel (Sum.map id r))

/-- With the parameter `a`, the oracle `β` has both a Σᵇ₂(α) and a Πᵇ₂(α) definition. -/
def DeltaTwo (α : M → Prop) (a : M) (β : M → Prop) : Prop :=
  ∀ (p : Bool) (n : ℕ) (t : Term n), ∃ ψ, InClass 2 p ψ ∧ ∀ v, Sat α ψ (Fin.cons a v) ↔ β (eval v t)

/-- Put for `β` whichever of its two definitions merges with the quantifier above it. This turns Σᵇⱼ(β) into Σᵇⱼ₊₁(α), for
`j ≥ 1`, and a sharply bounded formula into either Σᵇ₂(α) or Πᵇ₂(α). -/
theorem DeltaTwo.substitute {a : M} (hβ : DeltaTwo α a β) {p : Bool} {φ : Formula n} (hφ : InClass j p φ) :
    ∀ p', j = 0 ∨ p' = p → ∃ ψ, InClass (max j 1 + 1) p' ψ ∧ ∀ v, Sat α ψ (Fin.cons a v) ↔ Sat β φ v := by
  induction hφ with intro p' hp
  | bot => exact ⟨⊥, .bot, fun _ => .rfl⟩
  | atomic h =>
    obtain ⟨s, t⟩ | ⟨_ | _, ts⟩ := h
    · exact ⟨.equal (shift s) (shift t), .atomic (.equal _ _), by simp [Language.Term.bdEqual, sat_equal]⟩
    · obtain ⟨ψ, hψ, e⟩ := hβ p' _ (ts 0)
      exact ⟨ψ, hψ.mono (by omega), fun v => (e v).trans sat_oracle.symm⟩
    · exact ⟨.rel .le (shift ∘ ts), .atomic (.rel _ _), by simp [Language.Relations.boundedFormula, sat_le]⟩
  | imp _ _ ih ih' =>
    obtain ⟨ψ, hψ, e⟩ := ih (!p') (hp.imp id (congrArg _))
    obtain ⟨ψ', hψ', e'⟩ := ih' p' hp
    exact ⟨ψ ⟹ ψ', hψ.imp hψ', fun v => imp_congr (e v) (e' v)⟩
  | sharp t _ ih =>
    obtain ⟨ψ, hψ, e⟩ := ih p' hp
    exact ⟨_, hψ.sharp (shift t), by simp [eval_len, ← Fin.cons_snoc_eq_snoc_cons, e]⟩
  | all t _ ih =>
    obtain ⟨ψ, hψ, e⟩ := ih p' hp
    obtain rfl := hp.resolve_left (Nat.succ_ne_zero _)
    exact ⟨_, hψ.all (shift t), by simp [← Fin.cons_snoc_eq_snoc_cons, e]⟩
  | @up j p _ _ _ _ ih =>
    rcases j with _ | j
    · exact ih p' (.inl rfl)
    · obtain ⟨ψ, hψ, e⟩ := ih p (.inr rfl)
      exact ⟨ψ, hψ.up.mono (by omega), e⟩

/-- Changing to such an oracle costs one level of induction. -/
theorem DeltaTwo.induction {a : M} (hβ : DeltaTwo α a β) (T : Induction (i + 2) α) : Induction (i + 1) β := by
  intro n φ hφ v
  obtain ⟨ψ, hψ, e⟩ := hβ.substitute hφ true (.inr rfl)
  simpa only [← Fin.cons_snoc_eq_snoc_cons, e] using T _ ψ (hψ.mono (by omega)) (Fin.cons a v)

end DepthHierarchy.Arithmetic.Provable
