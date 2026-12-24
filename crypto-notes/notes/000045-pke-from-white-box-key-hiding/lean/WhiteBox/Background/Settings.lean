import WhiteBox.Background.Advice

/-! # Each setting gives honest parties one power, and adversaries another -/

noncomputable section
namespace WhiteBox
open Complexity Cryptography

/-- No oracle. -/
def Power.plain : Power := .of fun _ => false

def Setting.honest : Setting → Power
  | .uniform | .nonuniform => .plain
  | .oracles O _ => .of O

def Setting.hostile : Setting → Power
  | .uniform => .plain
  | .nonuniform => .advice
  | .oracles O B => .of (O.join B)

section
variable {α : Type} {e : α → Tree} {X : α → Type} [∀ a, Coded (X a)] {O B : Oracle}

theorem Time.plain_iff {f : ∀ a, X a} : Time e f .plain ↔ PTime e f :=
  ⟨fun h => (Time.of_iff.1 h).ptime (.const false), .of_ptime⟩

theorem Sample.plain_iff {μ : ∀ a, Law (X a)} : Sample e μ .plain ↔ PSample e μ := by
  simp only [Sample, PSample, Time.plain_iff]

theorem Power.of_le_of (h : O.ReducesTo B) : Power.of O ≤ .of B := by rintro _ rfl; exact ⟨B, rfl, h⟩

theorem Power.le_join_left : Power.of O ≤ .of (O.join B) :=
  of_le_of (Oracle.reducesTo_of_ptime (false :: ·) (by ptime) fun _ => rfl)

theorem Power.le_join_right : Power.of B ≤ .of (O.join B) :=
  of_le_of (Oracle.reducesTo_of_ptime (true :: ·) (by ptime) fun _ => rfl)

/-- An adversary can do whatever an honest party can. -/
theorem Setting.honest_le : ∀ s : Setting, s.honest ≤ s.hostile
  | .uniform => Power.of_le_of (.refl _)
  | .nonuniform => by rintro _ rfl; exact ⟨_, ⟨fun _ => false, rfl⟩, .refl _⟩
  | .oracles _ _ => Power.le_join_left

end

variable {X Y : ℕ → Type} [∀ t, Coded (X t)] [∀ t, Coded (Y t)] {f : ∀ t, X t → Y t} {A : ∀ t, X t → Law (Y t)} {O : Oracle}

theorem efficientWith_iff : EfficientWith O f ↔ Time (ext enc X) (fun x => f x.1 x.2) (.of O) :=
  Iff.trans ⟨fun h => Time.of_iff.2 (PolyTimeWith.oTime h), fun h => OTime.polyTimeWith (Time.of_iff.1 h)⟩ Time.encode_iff

theorem pptWith_iff (short : Bounded enc X := by ptime) : PPTWith O A ↔ Sample (ext enc X) (fun x => A x.1 x.2) (.of O) := by
  constructor
  · rintro ⟨r, g, hr, hg, same⟩
    replace hr := hr.ptime
    rw [efficientWith_iff] at hg
    simp only [same]
    relative
  · intro h
    obtain ⟨r, g, hr, hg, same⟩ := h.common short
    exact ⟨r, fun t x => g t x.1 x.2, hr.polyTime, efficientWith_iff.2 (by relative), same⟩

namespace Setting
variable {s : Setting}

theorem deterministic_iff : s.Deterministic f ↔ Time (ext enc X) (fun x => f x.1 x.2) s.honest := by
  cases s
  exacts [efficient_iff.trans Time.plain_iff.symm, efficient_iff.trans Time.plain_iff.symm, efficientWith_iff]

theorem randomized_iff (short : Bounded enc X := by ptime) :
    s.Randomized A ↔ Sample (ext enc X) (fun x => A x.1 x.2) s.honest := by
  cases s
  exacts [ppt_iff.trans Sample.plain_iff.symm, ppt_iff.trans Sample.plain_iff.symm, pptWith_iff short]

theorem adversary_iff [∀ t, Bits (X t)] [∀ t, Coded (Idx (X t))] [∀ t, Bits (Y t)] [∀ t, Coded (Idx (Y t))]
    (hX : PSpace enc X := by ptime) (hY : PSpace enc Y := by ptime) (short : Bounded enc X := by ptime) :
    s.Adversary A ↔ Sample (ext enc X) (fun x => A x.1 x.2) s.hostile := by
  cases s
  exacts [ppt_iff.trans Sample.plain_iff.symm, (sample_advice_iff hX hY short).symm, pptWith_iff short]

end Setting

variable {s : Setting}

theorem Sample.randomized (h : Sample (ext enc X) (fun x => A x.1 x.2) s.honest) (short : Bounded enc X := by ptime) :
    s.Randomized A := (Setting.randomized_iff short).2 h

variable [∀ t, Bits (X t)] [∀ t, Coded (Idx (X t))] [∀ t, Bits (Y t)] [∀ t, Coded (Idx (Y t))]

theorem Sample.adversary (h : Sample (ext enc X) (fun x => A x.1 x.2) s.hostile) (hX : PSpace enc X := by ptime)
    (hY : PSpace enc Y := by ptime) (short : Bounded enc X := by ptime) : s.Adversary A :=
  (Setting.adversary_iff hX hY short).2 h

theorem Sample.of_adversary (h : s.Adversary A) (hX : PSpace enc X := by ptime) (hY : PSpace enc Y := by ptime)
    (short : Bounded enc X := by ptime) : Sample (ext enc X) (fun x => A x.1 x.2) s.hostile :=
  (Setting.adversary_iff hX hY short).1 h

end WhiteBox
