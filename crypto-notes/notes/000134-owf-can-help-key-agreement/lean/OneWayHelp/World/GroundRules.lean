import OneWayHelp.World.Execution
import OneWayHelp.World.Visits

/-!
# The two ground rules

The inverter counts a preimage only if it uses at most one key of each party in a session, and does not call `dec`
(Section 4.1). To obey the first rule it is enough never to use two secret keys with the same public key. To obey the
second, we replace `dec` by a search among the keys of Bob that have already been used.
-/

noncomputable section
namespace OneWayHelp
open Complexity Function
variable {κ : Param} {α : Type}

/-- An element with the property `P`, if there is one. -/
def pickOne (P : α → Prop) : Option α := (Option.choice {a // P a}).map Subtype.val

theorem of_pickOne {P : α → Prop} {a : α} (h : pickOne P = some a) : P a := by
  obtain ⟨a, -, rfl⟩ := Option.map_eq_some_iff.1 h
  exact a.2

theorem pickOne_eq_some {P : α → Prop} {a : α} (h : P a) (unique : ∀ a', P a' → a' = a) : pickOne P = some a :=
  have : Subsingleton {a // P a} := subsingleton_of_forall_eq ⟨a, h⟩ fun a' => Subtype.ext (unique _ a'.2)
  congrArg (Option.map Subtype.val) (Option.choice_eq_some (⟨a, h⟩ : {a // P a}))

/-! ## One secret key for each public key -/

section Keys
variable {K S : Type}

/-- The secret keys in a list have different public keys. -/
abbrev NoCollision (π : K ≃ PublicKey κ × S) (used : List K) : Prop := Set.InjOn (fun a => (π a).1) {a | a ∈ used}

/-- The key `a` is new, but its public key is not. -/
def Collides (π : K ≃ PublicKey κ × S) (used : List K) (a : K) : Prop := a ∉ used ∧ ∃ a' ∈ used, (π a).1 = (π a').1

theorem NoCollision.cons {π : K ≃ PublicKey κ × S} {used : List K} {a : K} (h : NoCollision π used)
    (harmless : ¬Collides π used a) : NoCollision π (a :: used) := by
  simp only [Set.InjOn, Set.mem_ofPred, Collides] at h harmless ⊢
  grind

end Keys

/-- The secret keys of Alice in some visits. -/
def usedA (l : List (Visit κ)) : List (KeyA κ) := l.filterMap fun v => v.getLeft?.map Prod.fst

/-- The secret keys of Bob. -/
def usedB (l : List (Visit κ)) : List (KeyB κ) := l.filterMap fun v => v.getRight?.map Prod.fst

theorem mem_usedA {l : List (Visit κ)} {q} (h : .inl q ∈ l) : q.1 ∈ usedA l := List.mem_filterMap.2 ⟨_, h, rfl⟩

theorem mem_usedB {l : List (Visit κ)} {q} (h : .inr q ∈ l) : q.1 ∈ usedB l := List.mem_filterMap.2 ⟨_, h, rfl⟩

/-- No two secret keys of one party in these visits have the same public key. -/
structure Layer.Distinct (Z : Layer κ) (l : List (Visit κ)) : Prop where
  alice : NoCollision Z.keyA (usedA l)
  bob : NoCollision Z.keyB (usedB l)

namespace Layer.Distinct
variable {Z Z' : Layer κ} {l : List (Visit κ)}

theorem cons (h : Z.Distinct l) {v : Visit κ} (hA : ¬Collides Z.keyA (usedA l) (v.elim Prod.fst 0))
    (hB : ¬Collides Z.keyB (usedB l) (v.elim 0 Prod.fst)) : Z.Distinct (v :: l) := by
  cases v
  · exact ⟨h.alice.cons hA, h.bob⟩
  · exact ⟨h.alice, h.bob.cons hB⟩

theorem congr (h : Z.Distinct l) (same : ∀ v ∈ l, Z'.AgreeOn Z v) : Z'.Distinct l := by
  refine ⟨h.alice.congr fun a used => ?_, h.bob.congr fun b used => ?_⟩
  all_goals
    obtain ⟨q | q, hq, ⟨⟩⟩ := List.mem_filterMap.1 used
    exact congrArg Prod.fst (same _ hq).1.symm

end Layer.Distinct

/-! ## Reading a reply without `dec` -/

namespace Layer
variable (Z : Layer κ) (l : List (Visit κ))

/-- The key `b` is a possible answer to the query `q` of `dec`. -/
def Fits (q : KeyA κ × PublicKey κ × Reply κ) (b : KeyB κ) : Prop :=
  (Z.keyB b).1 = q.2.1 ∧ replyTo (Z.answerB b (Z.keyA q.1).1) (fun j => ((Z.answerA q.1 q.2.1).2 j).2) = q.2.2

/-- A substitute for `dec`, which tries only the keys of Bob that have visited the session. -/
def decAmong (q : KeyA κ × PublicKey κ × Reply κ) : Option (KeyB κ) :=
  pickOne fun b => .inr (b, (Z.keyA q.1).1) ∈ l ∧ Z.Fits q b

/-- The helper with this substitute. -/
def limited : Helper κ := Z.withDec (Z.decAmong l)

/-- After the visits `l`, the query `x` brings a second key with the same public key, or the substitute gets it
wrong. -/
def Surprise (x : Query (Helper κ)) : Prop :=
  Z.Distinct l ∧ ¬(Z.Distinct (visit x :: l) ∧ ask (Z.limited l) x = ask Z.toHelper x)

variable {Z l} {Z' : Layer κ} {q : KeyA κ × PublicKey κ × Reply κ}

/-- With the substitute, an answer depends only on the visits so far. -/
theorem ask_limited_congr {x : Query (Helper κ)} (same : ∀ v ∈ visit x :: l, Z'.AgreeOn Z v) :
    ask (Z'.limited l) x = ask (Z.limited l) x := by
  obtain ⟨m, determined⟩ := ask_congr x
  obtain ⟨now, before⟩ := List.forall_mem_cons.1 same
  refine determined _ _ _ _ now fun q hq => congrArg pickOne (funext fun b => propext ?_)
  obtain ⟨key, answer⟩ : Z'.AgreeOn Z (.inl q) := hq ▸ now
  simp only [Fits, key, answer]
  exact and_congr_right fun seen => by
    obtain ⟨key', answer'⟩ := before _ seen
    dsimp only at key' answer'
    rw [key', answer']

theorem fits_iff {b : KeyB κ} : Z.Fits q b ↔
    (Z.keyB b).1 = q.2.1 ∧ (Z.session ((Z.keyA q.1).1, q.2.1)).reply (Z.keyA q.1).2.1 (Z.keyB b).2 = q.2.2 :=
  and_congr_right fun h => by rw [answerB, answerA, h, SessionData.replyTo_answer]

/-- The substitute is right unless a key that has not visited the session fits. -/
theorem decAmong_eq (distinct : Z.Distinct l) (seen : ∀ b, Z.Fits q b → .inr (b, (Z.keyA q.1).1) ∈ l) :
    Z.decAmong l q = Z.toHelper.dec q := by
  simp only [toHelper]
  cases found : (Z.session ((Z.keyA q.1).1, q.2.1)).decode (Z.keyA q.1).2 q.2.2 with
  | none =>
    rw [SessionData.decode_eq, List.find?_eq_none] at found
    exact Option.eq_none_iff_forall_ne_some.2 fun b h =>
      found _ (mem_allOf _) (decide_eq_true (fits_iff.1 (of_pickOne h).2).2)
  | some b =>
    rw [SessionData.decode_eq] at found
    have fits : Z.Fits q (Z.keyB.symm (q.2.1, b)) := fits_iff.2 (by simpa using List.find?_some found)
    exact pickOne_eq_some ⟨seen _ fits, fits⟩ fun b' h =>
      distinct.bob (mem_usedB h.1) (mem_usedB (seen _ fits)) (h.2.1.trans fits.1.symm)

end Layer
end OneWayHelp
