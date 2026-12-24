import OneWayHelp.Inverter.Definition
import OneWayHelp.Inverter.Sensitivity

/-!
# Replacing two entries

The real oracle `Z¹` is an oracle `Z⁰` in which the two entries of an action have replaced two old ones. We compare what
is available in the two. Everything in `Z¹` is in `Z⁰` or is added by the action. Everything in `Z⁰` is in `Z¹`, unless
it uses one of two random addresses.
-/

noncomputable section
namespace OneWayHelp

section Session
variable {κ : Param}

/-- The record uses a key of Alice with the address `addr`. -/
def Record.UsesA (c : Record κ) (addr : AddressA κ) : Prop := ∃ a x, c.1 = some (a, x) ∧ a.1 = addr

/-- The record uses the key of Bob with the address `addr`. -/
def Record.UsesB (c : Record κ) (addr : AddressB κ) : Prop := ∃ y, c.2 = some (addr, y)

/-- The records that use one of the two addresses of an outcome. -/
def touched (o : Outcome κ) : Set (Record κ) := {c | c.UsesA o.1.1 ∨ c.UsesB o.2.1}

theorem pr_le_of_unique {X : Type} [Fintype X] [Nonempty X] {E : X → Prop} (h : ∀ x y, E x → E y → x = y) {n : ℕ}
    (many : 2 ^ n ≤ Fintype.card X) : (unif X).pr E ≤ 1 / 2 ^ n := by
  by_cases hx : ∃ x, E x
  · obtain ⟨x, hx⟩ := hx
    refine ((unif X).pr_mono fun y hy => h y x hy hx).trans ((pr_unif_eq x).trans_le ?_)
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast many)
  · rw [Law.pr_eq_zero _ (not_exists.1 hx)]; positivity

theorem pr_touched (c : Record κ) : ((unif (Outcome κ)).pr fun o => c ∈ touched o) ≤ 1 / 2 ^ κ.val / 2 := by
  have room (i : ℕ) : κ.val + 2 ≤ κ.val ^ (i + 1 + 1) - κ.val := by
    have := κ.pow_succ_ge (i + 1)
    have := Nat.le_self_pow (n := i + 1) (by omega) κ.val
    have := κ.large
    omega
  have alice : ((unif (Outcome κ)).pr fun o => c.UsesA o.1.1) ≤ 1 / 2 ^ (κ.val + 2) := by
    rw [pr_unif_fst fun p : AddressA κ × Word κ => c.UsesA p.1, pr_unif_fst c.UsesA]
    refine pr_le_of_unique ?_ (by rw [card_str]; exact Nat.pow_le_pow_right two_pos (room 8))
    rintro _ _ ⟨a, x, h, rfl⟩ ⟨a', x', h', rfl⟩
    rw [(Prod.mk.inj (Option.some.inj (h.symm.trans h'))).1]
  have bob : ((unif (Outcome κ)).pr fun o => c.UsesB o.2.1) ≤ 1 / 2 ^ (κ.val + 2) := by
    rw [pr_unif_snd fun p : AddressB κ × Positions κ => c.UsesB p.1, pr_unif_fst c.UsesB]
    refine pr_le_of_unique ?_ (by rw [card_addressB]; exact Nat.pow_le_pow_right two_pos (room 3))
    rintro _ _ ⟨y, h⟩ ⟨y', h'⟩
    exact (Prod.mk.inj (Option.some.inj (h.symm.trans h'))).1
  exact ((Law.pr_or_le _ _ _).trans (add_le_add alice bob)).trans_eq (by rw [pow_add]; ring)

namespace SessionData
variable {D : SessionData κ} {act : Action κ} {o : Outcome κ} {c : Record κ}

theorem mem_addedB {b : AddressB κ} {y : EntryB κ} : c ∈ D.addedB b y ↔ c.UsesB b ∧ c ∈ (D.putB b y).records := by
  have answer : (D.putB b y).answerB b = D.frame.answerB b y := by simp [answerB, putB]
  constructor
  · rintro ⟨hA, hB⟩
    refine ⟨⟨_, hB⟩, hA, fun b' y' h => ?_⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hB.symm.trans h))
    exact answer.symm
  · rintro ⟨⟨z, hz⟩, hA, hB⟩
    exact ⟨hA, by rw [hz, hB b z hz, answer]⟩

theorem new_subset_touched : D.newA act o ∪ D.newB act o ⊆ touched o := by
  rintro c (⟨-, a, y, h, addr, -⟩ | h)
  exacts [.inl ⟨a, y, h, addr⟩, .inr (mem_addedB.1 h.1).1]

theorem entryA_replace (h : ¬c.UsesA o.1.1) {a : SecretA κ} {x : AnswerA κ} (ha : c.1 = some (a, x)) :
    (D.replace act o).entryA a.1 = D.entryA a.1 :=
  Function.update_of_ne (fun e => h ⟨a, x, ha, e⟩) ..

theorem answerA_replace (h : ¬c.UsesA o.1.1) {a : SecretA κ} {x : AnswerA κ} (ha : c.1 = some (a, x)) :
    (D.replace act o).answerA a = D.answerA a :=
  congrArg (D.frame.answerA a) (entryA_replace h ha)

theorem mem_records_replace (h : c ∉ touched o) : c ∈ (D.replace act o).records ↔ c ∈ D.records := by
  refine and_congr (forall₃_congr fun a x ha => by rw [answerA_replace (fun e => h (.inl e)) ha])
    (forall₃_congr fun b y hb => ?_)
  have : b ≠ o.2.1 := fun e => h (.inr ⟨y, e ▸ hb⟩)
  rw [show (D.replace act o).answerB b = D.answerB b from congrArg (D.frame.answerB b) (Function.update_of_ne this ..)]

theorem mem_newB_replace (h : ¬c.UsesA o.1.1) {act' : Action κ} {o' : Outcome κ} :
    c ∈ (D.replace act o).newB act' o' ↔ c ∈ D.newB act' o' :=
  and_congr (and_congr (forall₃_congr fun a x ha => by rw [answerA_replace h ha]) .rfl)
    (forall₃_congr fun a x ha => by rw [entryA_replace h ha])

theorem mem_newA_of_usesA (h : c.UsesA o.1.1) (possible : ∃ D' : SessionData κ, c ∈ D'.records)
    (answer : ∀ a x, c.1 = some (a, x) → x = (D.replace act o).answerA a) : c ∈ D.newA act o := by
  obtain ⟨a, x, ha, addr⟩ := h
  refine ⟨possible, a, x, ha, addr, ?_⟩
  rw [answer a x ha]
  simp [answerA, Frame.answerA, replace, putA, putB, addr]

/-- Here we use that no old entry has the label of the action, so that there is no forbidden pair. -/
theorem records_replace_subset (fresh : D.Lacks act.1) :
    (D.replace act o).records ⊆ D.records ∪ (D.newA act o ∪ D.newB act o) := by
  intro c hc
  by_cases hA : c.UsesA o.1.1
  · exact .inr (.inl (mem_newA_of_usesA hA ⟨_, hc⟩ hc.1))
  by_cases hB : c.UsesB o.2.1
  · exact .inr (.inr ⟨mem_addedB.2 ⟨hB, fun a x ha => (hc.1 a x ha).trans (answerA_replace hA ha), hc.2⟩,
      fun a _ _ => fresh a.1⟩)
  · exact .inl ((mem_records_replace (not_or.2 ⟨hA, hB⟩)).1 hc)

end SessionData
end Session

namespace Sessions
open SessionData
variable {ι : Type} [DecidableEq ι] {κ : ι → Param} (D : Sessions κ) {σ : ι} (act : Action (κ σ)) (o : Outcome (κ σ))

/-- The paper's `Z¹`. -/
abbrev replace : Sessions κ := Function.update D σ ((D σ).replace act o)

theorem replace_within (fresh : (D σ).Lacks act.1) :
    (D.replace act o).rules.Within (D.replace act o).state D.rules D.state σ (D.rules.new σ act o) where
  price := rfl
  state τ := by
    by_cases e : τ = σ
    · subst e
      simp only [state, rules, State.only, Function.update_self]
      exact records_replace_subset fresh
    · simp only [state, Function.update_of_ne e]
      exact Set.subset_union_left
  new τ act' o' := by
    by_cases e : τ = σ
    · subst e
      simp only [rules, State.only, Function.update_self]
      rintro c (h | h)
      · exact .inl (.inl h)
      by_cases hA : c.UsesA o.1.1
      · exact .inr (.inl (mem_newA_of_usesA hA ⟨_, (mem_addedB.1 h.1).2⟩ h.1.1))
      · exact .inl (.inr ((mem_newB_replace hA).1 h))
    · simp only [rules, Function.update_of_ne e]
      exact Set.subset_union_left

theorem within_replace : D.rules.Within D.state (D.replace act o).rules (D.replace act o).state σ (touched o) where
  price := rfl
  state τ := by
    by_cases e : τ = σ
    · subst e
      simp only [state, State.only, Function.update_self]
      exact fun c hc => or_iff_not_imp_right.2 fun h => (mem_records_replace h).2 hc
    · simp only [state, Function.update_of_ne e]
      exact Set.subset_union_left
  new τ act' o' := by
    by_cases e : τ = σ
    · subst e
      simp only [rules, State.only, Function.update_self]
      exact fun c hc => or_iff_not_imp_right.2 fun h => Or.imp id (mem_newB_replace fun e => h (.inl e)).2 hc
    · simp only [rules, Function.update_of_ne e]
      exact Set.subset_union_left

end Sessions
end OneWayHelp
