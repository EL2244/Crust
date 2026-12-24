import SmallMemory.Ideal.Programming

/-!
# The transcript gives a tower

Fix Alice's messages `m` and the ciphertexts `c`. The programmed hash is then built up level by level. The layout of level `t`
depends only on the secrets below `t`, and the layout of level `t + 1` arises from it and the fresh secrets of level `t`.
-/

noncomputable section
namespace SmallMemory
open Function Complexity
variable {n h : ℕ}

/-- The value of the hash that makes a row decrypt to the given name and token. -/
def Ciphertexts.mask (c : Ciphertexts n h) (t : ℕ) (ρ : Rows n h t) (a : ZMod (size n h (t + 1))) (y : Word n) : Output n :=
  if ht : t < h + 1 then c ⟨⟨t, ht⟩, ρ⟩ - (bin _ a.val, y) else 0

namespace Secrets
variable (S : Secrets n h) (m : Messages n h) (c : Ciphertexts n h)

/-- The values that the levels below `t` put into the hash. -/
def lower : ℕ → Input n → Option (Output n)
  | 0, _ => none
  | t + 1, x => (lower t x).or <|
    (partialInv (S.inputOf m t) x).map fun ρ => c.mask t ρ (S.name t ρ.1 ρ.2) (S.token t ρ.1 (S.name t ρ.1 ρ.2))

def layout (t : ℕ) : Layout (Input n) (Output n) (Rows n h t) := ⟨S.lower m c t, partialInv (S.inputOf m t)⟩

def rootLayout : Layout (Input n) (Output n) Unit := ⟨S.lower m c (h + 1), partialInv fun _ => S.rootInput m.2⟩

/-- The layout of a level depends only on the secrets below it. -/
theorem layout_congr {S S' : Secrets n h} {t : ℕ} (same : ∀ s < t, S.name s = S'.name s ∧ S.token s = S'.token s) :
    S.layout m c t = S'.layout m c t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    obtain ⟨lowers, rows⟩ := Layout.mk.inj (ih fun s hs => same s (by omega))
    obtain ⟨names, tokens⟩ := same t (by omega)
    have inputs : S.inputOf m (t + 1) = S'.inputOf m (t + 1) := funext fun ρ => by simp only [inputOf, validInput, tokens]
    exact Layout.ext (funext fun x => by simp only [layout, lower, lowers, rows, names, tokens]) (congrArg partialInv inputs)

variable (hn : 40 ≤ n) (hh : 20 * h ≤ n)
include hn hh

theorem lower_elsewhere {t : ℕ} (ht : t ≤ h + 1) {x : Input n} (other : ∀ s < t, ∀ ρ, S.inputOf m s ρ ≠ x) :
    S.lower m c t x = none := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have : partialInv (S.inputOf m t) x = none := Option.eq_none_iff_forall_ne_some.2 fun ρ e =>
      other t (by omega) ρ (((S.inputOf_injective hn hh m (by omega)).isPartialInv ρ x).1 e)
    rw [lower, ih (by omega) fun s hs => other s (by omega), this]
    rfl

theorem lower_inputOf (s : Fin (h + 1)) (ρ : Rows n h s) {t : ℕ} (above : s + 1 ≤ t) :
    S.lower m c t (S.inputOf m s ρ) = some (c ⟨s, ρ⟩ - S.content s ρ.1 ρ.2) := by
  induction t, above using Nat.le_induction with
  | base =>
    rw [lower, S.lower_elsewhere m c hn hh (by omega) fun r hr σ => S.inputOf_ne hn hh m (by omega) s.is_le hr.ne σ ρ,
      partialInv_left (S.inputOf_injective hn hh m s.is_le)]
    exact congrArg some (dite_eq_left s.2)
  | succ t _ ih => rw [lower, ih, Option.some_or]

/-- The programmed hash is the oracle of the root's level, with the key as its filling. -/
theorem oracle_rootLayout (J : Hash n) (K : Output n) :
    (S.rootLayout m c).oracle (fun x => some (J x)) (fun _ => K) {()} = fun x => some (programmed S m c J K x) := by
  funext x
  by_cases other : ∀ t ≤ h, ∀ ρ, S.inputOf m t ρ ≠ x
  · simp only [Layout.oracle, rootLayout, programmed_elsewhere c J K other,
      S.lower_elsewhere m c hn hh le_rfl fun t ht => other t (by omega)]
    by_cases root : S.rootInput m.2 = x <;> simp [partialInv, root, Ne.symm]
  · push Not at other
    obtain ⟨t, ht, ρ, rfl⟩ := other
    simp only [Layout.oracle, rootLayout, programmed_inputOf hn hh S m c J K ⟨t, Nat.lt_succ_of_le ht⟩ ρ,
      S.lower_inputOf m c hn hh ⟨t, Nat.lt_succ_of_le ht⟩ ρ (Nat.succ_le_succ ht), Option.some_or]

end Secrets

/-! ## The secrets of one level are fresh -/

namespace IdealSecrets
variable (ω : IdealSecrets n h) (m : Messages n h) (c : Ciphertexts n h) {t v : ℕ} (ht : t < h + 1)

theorem name_eq (hv : v < width n h t) (i) : ω.secrets.name t v i = (ω ⟨t, ht⟩).1 ⟨v, hv⟩ i := dite_eq_left ⟨ht, hv⟩

theorem token_eq (hv : v < width n h t) (a) : ω.secrets.token t v a = (ω ⟨t, ht⟩).2 (⟨v, hv⟩, a) := dite_eq_left ⟨ht, hv⟩

theorem layout_update (fresh) : (secrets (update ω ⟨t, ht⟩ fresh)).layout m c t = ω.secrets.layout m c t :=
  Secrets.layout_congr m c fun s hs => by
    have same (hs') : update ω ⟨t, ht⟩ fresh ⟨s, hs'⟩ = ω ⟨s, hs'⟩ := update_of_ne (Fin.ne_of_val_ne hs.ne) _ _
    simp only [secrets, same, and_self]

/-- If the inputs of some rows are wired to the tokens of level `t` by `W`, then their level is the one that follows level `t`. -/
theorem law_eq_next {Row : Type} {k : ℕ} (W : WiringAt n h t Row k) (value : W.value = c.mask t)
    {input : IdealSecrets n h → Row → Input n}
    (wired : ∀ ω ρ, input ω ρ = W.input (ρ, fun ℓ => (ω ⟨t, ht⟩).2 (W.needs ρ ℓ))) :
    (law fun ω : IdealSecrets n h => Layout.mk (ω.secrets.lower m c (t + 1)) (partialInv (input ω))) =
      W.next (law fun ω : IdealSecrets n h => ω.secrets.layout m c t) := by
  have climb (ω : IdealSecrets n h) : Layout.mk (ω.secrets.lower m c (t + 1)) (partialInv (input ω)) =
      W.climb (ω.secrets.layout m c t) (fun u => (ω ⟨t, ht⟩).1 u) (ω ⟨t, ht⟩).2 := by
    refine Layout.ext (funext fun x => ?_) (congrArg partialInv (funext (wired ω)))
    unfold Wiring.climb Wiring.filling
    simp only [Secrets.lower, Secrets.layout, value, ω.name_eq ht (Fin.is_lt _), ω.token_eq ht (Fin.is_lt _)]
  rw [law_congr climb, (isPart_update (⟨t, ht⟩ : Fin (h + 1))).law_eq]
  simp only [layout_update, update_self, Wiring.next, law_bind]

end IdealSecrets

/-! ## The tower -/

variable (hn : 40 ≤ n) (hh : 20 * h ≤ n) (m : Messages n h) (c : Ciphertexts n h)

/-- Row `i` of a vertex needs the tokens named `i + d ℓ` of its four children. -/
def tableWiring {t : ℕ} (ht : t < h) : WiringAt n h t (Rows n h (t + 1)) 4 where
  value := c.mask t
  needs ρ ℓ := (⟨4 * ρ.1 + ℓ, child_lt_width ht ρ.1.2 ℓ⟩, ρ.2 + m.offsets (t + 1) ρ.1 ℓ)
  needs_vertex_injective ρ ℓ ℓ' e := Fin.ext (Nat.add_left_cancel (Fin.mk.inj e))
  needs_injective := by
    rintro ⟨⟨v, i⟩, ℓ⟩ ⟨⟨v', i'⟩, ℓ'⟩ e
    simp only [Prod.mk.injEq, Fin.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ : v = v' ∧ ℓ = ℓ' := by omega
    rw [add_right_cancel e.2]
  input p := rowInput (t + 1) p.1.1 p.1.2.val (List.ofFn p.2)
  input_injective := by
    rintro ⟨ρ, y⟩ ⟨σ, y'⟩ e
    obtain rfl : ρ = σ := row_eq_of_rowInput_eq hn hh ht e
    exact congrArg _ (tokens_eq_of_rowInput_eq (Nat.le_add_left 4 n) e)

/-- The root needs the token that Alice named in each of the `n` trees. -/
def rootWiring : WiringAt n h h Unit n where
  value := c.mask h
  needs _ v := (⟨v, v.2.trans_eq width_top.symm⟩, m.2 v)
  needs_vertex_injective _ _ _ e := Fin.ext (Fin.mk.inj e)
  needs_injective _ _ e := Prod.ext rfl (Fin.ext (Fin.mk.inj (congrArg Prod.fst e)))
  input p := rowInput (h + 1) 0 0 (List.ofFn p.2)
  input_injective _ _ e := Prod.ext rfl (tokens_eq_of_rowInput_eq (Nat.le_add_right n 4) e)

/-- The levels of the ideal protocol, for a given transcript and uniform secrets. -/
def Tower.ofParts : Tower n h where
  level t := law fun ω : IdealSecrets n h => ω.secrets.layout m c t
  level_succ t ht := ⟨tableWiring hn hh m c ht, IdealSecrets.law_eq_next m c (by omega) _ rfl fun ω ρ => by
    simp only [Secrets.inputOf, Secrets.validInput, tableWiring, ω.token_eq (t := t) (by omega) (child_lt_width ht ρ.1.2 _)]⟩
  top := rootWiring m c

theorem Tower.root_ofParts : (Tower.ofParts hn hh m c).root = law fun ω : IdealSecrets n h => ω.secrets.rootLayout m c :=
  Eq.symm <| IdealSecrets.law_eq_next m c h.lt_succ_self _ rfl fun ω _ =>
    congrArg (fun y => rowInput (h + 1) 0 0 (List.ofFn y)) (funext fun v => ω.token_eq _ (v.2.trans_eq width_top.symm) _)

end SmallMemory
