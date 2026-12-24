import ConcreteGap.Circuit.Coins
import ConcreteGap.Circuit.Switches
import Shared.Complexity.Circuit.Boolean

/-!
# What each party holds in a run

After the pass, each party has a sheet for each class. From the place that a visit names it takes a symbol and the settings
on its route. These are the symbol and the settings that the rules of the conversation ask for.
-/

noncomputable section
namespace ConcreteGap.Parameters
open Complexity Circuit Layout

/-- The coins and the conversation of one run of the protocol. -/
structure Run (p : Parameters) where
  coin : Name → F2
  talk : Conversation
  isConversation : p.IsConversationOf talk (p.secretsFrom coin)

namespace Run
variable {p : Parameters} (ω : p.Run) (X : Party)

/-- Its transcript. -/
def transcript : p.Transcript :=
  ((p.coinsOf ω.coin).1, (p.coinsOf ω.coin).2.1, p.masked (p.coinsOf ω.coin).1 (p.coinsOf ω.coin).2.1 ω.talk)

/-- Its seeds. -/
def seed (j : ℕ) : p.Seed j := p.seed (p.coinsOf ω.coin).1 (p.coinsOf ω.coin).2.1 ω.talk j

theorem follows {j β : ℕ} (hj : j < p.K) (hβ : β < p.buckets j) :
    p.Follows ω.talk (p.secretsFrom ω.coin) j β (ω.talk j β) := ω.isConversation j hj β hβ

/-- The settings of `X`, with the tiles numbered. -/
def settings (y : List F2) (β x : ℕ) : F2 := (p.secretsFrom ω.coin).setting X ((y, β), bin p.a x)

/-- The positions that `X` chooses for a class. -/
def classPositions (y : List F2) : Sheet := fun β x => pad (p.readsAt (p.secretsFrom ω.coin) X y β (bin p.a x))

/-- The positions, after they have travelled to the rows. -/
def rowPositions : Sheet := gathered p.forks (ω.settings X) (ω.classPositions X) (p.depth 0) []

/-- The symbols that `X` reads in its pass. -/
def rowSymbols : Sheet := fun ρ x => p.symbolAt ω.transcript.2.1 ρ (bin p.a x) fun i => ω.rowPositions X ρ x i

/-- The symbols and settings, after they have travelled to a class. -/
def sheet (y : List F2) : Sheet := dealt (ω.settings X) p.lam (ω.rowSymbols X) y

/-- What `X` takes from the bucket `β` in stage `j`. -/
def taken (j β : ℕ) : ℕ → F2 := ω.sheet X (p.word j) β (num (p.tile (ω.talk j β)))

theorem below_eq_route (x : Point p.a) (y : List F2) (β : ℕ) {n : ℕ} (hn : n ≤ y.length) :
    below (ω.settings X) (num x) y β n = (p.secretsFrom ω.coin).route X x y β n := by
  induction n generalizing y β with
  | zero => cases y <;> rfl
  | succ n ih =>
    obtain _ | ⟨b, y⟩ := y
    · cases hn
    rw [below, ih y _ (Nat.le_of_succ_le_succ hn), settings, bin_num]
    clear ih hn
    induction n with
    | zero => rfl
    | succ n ih => rw [Secrets.route, ih]; rfl

variable {j β : ℕ} (hj : j < p.K) (hβ : β < p.buckets j)
include hj hβ

/-- While the parties tell the truth, the settings that they have taken are those of the switches that the visit reaches. -/
theorem taken_setting {n : ℕ} (hn : n < p.depth j) (discloses : p.Discloses ω.talk j β (ω.talk j β) n) :
    ω.taken X j β (p.lam + (p.depth j - (n + 1))) = (p.secretsFrom ω.coin).setting X (p.switchAt j β (ω.talk j β) n) := by
  rw [taken, sheet, Layout.depth, dealt_setting _ _ hn, below_eq_route _ _ _ _ _ hn.le,
    (ω.follows hj hβ).route_eq X hn.le discloses.1 fun i hi => discloses.2 i hi.le, settings, bin_num, switchAt]

/-- After a successful visit, each party holds the symbol at the named position of the addressed row. -/
theorem taken_symbol (valid : p.Valid) (leaf : p.word j ∈ leaves p.forks (p.depth 0) [])
    (success : p.Successful ω.talk j β (ω.talk j β)) {i : ℕ} (hi : i < p.lam) : ω.taken X j β i =
      p.symbolAt ω.transcript.2.1 (p.column j β (ω.talk j β)) (p.tile (ω.talk j β)) (p.position (ω.talk j β)) i := by
  have position : p.readsAt (p.secretsFrom ω.coin) X (p.word j) β (p.tile (ω.talk j β)) = p.position (ω.talk j β) :=
    IsConversationOf.readsAt_eq ω.isConversation (secrets_order_affine drawOrder _) hj hβ valid success X
  rw [taken, sheet, dealt_symbol _ _ hi, rowSymbols,
    gathered_below (rows := ω.rowPositions X) (leaf := ω.classPositions X) leaf fun _ => rfl,
    below_eq_route _ _ _ _ _ le_rfl, ← Layout.depth, (ω.follows hj hβ).route_eq X le_rfl success.2.1 success.2.2]
  simp only [classPositions, bin_num, position, pad_val, Layout.column]

end Run

/-- The coins that Alice publishes are bits of the transcript. -/
theorem exists_isProj_of_published {p : Parameters} {c : Name} (h : c ∈ p.published) :
    ∃ g, IsProj g ∧ ∀ ω : p.Run, ω.coin c = g ω.transcript := by
  obtain ⟨X, kind, y, ρ, x, i⟩ := c
  simp only [published, box, Finset.mem_union, Finset.mem_product, Finset.mem_singleton, Finset.mem_range, Nat.lt_one_iff] at h
  rcases h with ((⟨rfl, rfl, rfl, rfl, rfl, hi⟩ | ⟨rfl, rfl, rfl, rfl, rfl, hi⟩) | ⟨rfl, rfl, rfl, rfl, rfl, hi⟩) |
    ⟨rfl, rfl, rfl, hρ, hx, hi⟩
  · exact ⟨fun τ => τ.1.1 ⟨i, hi⟩, (IsProj.apply _).comp IsProj.id.fst.fst, fun _ => rfl⟩
  · exact ⟨fun τ => τ.1.2.1 ⟨i, hi⟩, (IsProj.apply _).comp IsProj.id.fst.snd.fst, fun _ => rfl⟩
  · exact ⟨fun τ => τ.1.2.2 ⟨i, hi⟩, (IsProj.apply _).comp IsProj.id.fst.snd.snd, fun _ => rfl⟩
  · exact ⟨fun τ => τ.2.1 ((⟨ρ, hρ⟩, bin p.a x), ⟨_, (div_mod_lt hi).1⟩, ⟨_, (div_mod_lt hi).2⟩),
      (IsProj.apply _).comp IsProj.id.snd.fst, fun ω => by
        simp only [Run.transcript, coinsOf, assemble, Coin.name, num_bin hx, Nat.div_add_mod']⟩

end ConcreteGap.Parameters
