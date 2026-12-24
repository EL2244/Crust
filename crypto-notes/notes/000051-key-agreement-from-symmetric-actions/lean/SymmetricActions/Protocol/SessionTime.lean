import SymmetricActions.Protocol.Time
import SymmetricActions.Protocol.Security

/-! # Runs and simulated sessions take polynomial time -/

noncomputable section
namespace SymmetricActions.Cards
open Equiv Complexity Cryptography
set_option synthInstance.maxSize 2000

variable {α : Type} {e : α → Tree} {n m N d : α → ℕ} {I J O T X : α → Type} [∀ a, Coded (X a)] {x : ∀ a, X a}
  [∀ a, Fintype (I a)] [∀ a, DecidableEq (I a)] [∀ a, Coded (I a)] [∀ a, Fintype (J a)] [∀ a, DecidableEq (J a)] [∀ a, Coded (J a)]
  [∀ a, Fintype (O a)] [∀ a, DecidableEq (O a)] [∀ a, Coded (O a)] [∀ a, Fintype (T a)] [∀ a, DecidableEq (T a)] [∀ a, Coded (T a)]

/-! ## Messages -/

@[ptime] theorem ptime_write {msg : ∀ a, Message (n a) (O a) (T a) (X a)} (hn : PTime e n) (hO : Listed e O) (hT : Listed e T)
    (h : PTime e msg) : PTime e fun a => write (msg a) := by
  unfold write pack; polytime

@[ptime] theorem ptime_read {w : ∀ a, Written (n a) (O a) (T a) (X a)} (hn : PTime e n) (hO : Listed e O) (hT : Listed e T)
    (h : PTime e w) : PTime e fun a => read (w a) := by
  unfold read unpack; polytime

@[ptime] theorem ptime_script {exchanges : ∀ a, Fin (m a + 1) → (O a → Card (n a) (X a)) × (O a → Card (n a) (X a))}
    {bits : ∀ a, T a → F2} {turn : α → ℕ} (hn : PTime e n) (hm : PTime e m) (hO : Listed e O) (hT : Listed e T) (hx : PTime e x)
    (h : PTime e exchanges) (hb : PTime e bits) (ht : PTime e turn) :
    PTime e fun a => script (x a) (exchanges a) (bits a) (turn a) := by
  unfold script; polytime

@[ptime] theorem ptime_given {o : ∀ a, Option (Fin (m a))} (hn : PTime e n) (ho : PTime e o) :
    PTime e fun a => (Formal.given (o a) : Formal (n a) (m a)) :=
  PTime.pair (.permOne (.fin hn)) ho

@[ptime] theorem ptime_latest {t : ∀ a, List (Str (allOf (Position (n a) (O a) (T a))).length)} (hn : PTime e n) (hO : Listed e O)
    (hT : Listed e T) (ht : PTime e t) : PTime e fun a => latest (t a) := by
  unfold latest; polytime

@[ptime] theorem ptime_recipe {y : ∀ a, Formal (n a) (m a)} (h : PTime e y) : PTime e fun a => (y a).recipe := h

@[ptime] theorem relabels_formal : Relabels e n fun a => Formal (n a) (m a) := by
  have recipe : PTime (ext e fun a => Perm (Fin (n a)) × Formal (n a) (m a)) fun p => p.2.2.recipe := ptime_recipe PTime.var.snd
  exact (PTime.var.fst.permMul recipe.fst).pair recipe.snd

variable [∀ a, MulAction (Perm (Fin (n a))) (X a)] (hn : PTime e n) (hX : Relabels e n X)
include hn hX

/-! ## Reading -/

@[ptime] theorem ptime_unshuffle {ρ : ∀ a, Claim (n a)} {card : ∀ a, Card (n a) (X a)} {images : ∀ a, Fin (d a) → Fin (n a)}
    (hρ : PTime e ρ) (hc : PTime e card) (hi : PTime e images) : PTime e fun a => unshuffle (ρ a) (card a) (images a) := by
  have perm {f : ∀ a, Fin (n a) → Fin (n a)} (hf : PTime e f) : PTime e fun a => toPerm (f a) :=
    .equiv (by simp only [toPerm_apply]; polytime)
  have hd : PTime e d := .of_listed_fin hi.listed
  have free : PTime e fun a => freePoints (ρ a) := by polytime
  exact ptime_shuffle hn hX (perm (by polytime)).permInv hc

theorem pdec_trueIn {ρ : ∀ a, Claim (n a)} (hd : Listed e fun a => Fin (d a) → Fin (n a)) (hρ : PTime e ρ) (hx : PTime e x)
    (few : ∀ a, 0 < n a ∧ (freePoints (ρ a)).card ≤ d a) :
    PDec e fun a => (ρ a).TrueIn (MulAction.stabilizer (Perm (Fin (n a))) (x a)) :=
  PDec.congr (p := fun a => ∃ images : Fin (d a) → Fin (n a), unshuffle (ρ a) (face (x a) (ρ a) 1) images = face (x a) (ρ a) 0)
    (by polytime) fun a => (alike_face_iff ..).symm.trans (alike_face_zero_iff (few a).1 (few a).2 ..)

/-! ## Runs -/

variable (hm : PTime e m) (hI : Listed e I)
include hm hI

section
variable {P : ∀ a, Program (n a) (I a) (m a)} {s : α → F2} {u : ∀ a, Fin (m a + 1) → F2} {i : ∀ a, Fin (m a + 1)}
  {st : ∀ a, Strategy (m a)} {ω : ∀ a, GadgetCoins (n a) (I a) (m a)} (hP : PTime e P) (hx : PTime e x)
include hP hx

@[ptime] theorem ptime_ask {β : ∀ a, Fin (m a + 1) → RequestCoins (n a) (I a)} {reply : ∀ a, Pairs (n a) (I a) (X a)}
    (hst : PTime e st) (hβ : PTime e β) (hi : PTime e i) (hr : PTime e reply) :
    PTime e fun a => (P a).ask (x a) (st a) (β a) (i a) (reply a) := by
  unfold Program.ask; polytime

@[ptime] theorem ptime_dealt (hs : PTime e s) (hu : PTime e u) (hω : PTime e ω) :
    PTime e fun a => (P a).dealt (x a) (s a) (u a) (ω a) := by
  unfold Program.dealt; polytime

@[ptime] theorem ptime_relayed {deck : ∀ a, Deck (n a) (I a) (X a)} (hs : PTime e s) (hu : PTime e u) (hi : PTime e i)
    (hd : PTime e deck) (hω : PTime e ω) : PTime e fun a => (P a).relayed (x a) (s a) (u a) (i a) (deck a) (ω a) := by
  unfold Program.relayed; polytime

@[ptime] theorem ptime_run (hs : PTime e s) (hst : PTime e st) (hω : PTime e ω) :
    PTime e fun a => (P a).run (x a) (s a) (st a) (ω a) := by
  unfold Program.run Program.held upTo; polytime

end

/-! ## Sessions -/

variable {P : ∀ a, J a → Program (n a) (I a) (m a)} (hJ : Listed e J) (hN : PTime e N) (hP : PTime e P)
  (hd : Listed e fun a => Fin (d a) → Fin (n a))
include hJ hN hP hd

theorem ptime_simulate {hint : ∀ a, Hint (n a) (I a) (J a × Fin (N a + 1))} {challenge : ∀ a, Card (n a) (X a)}
    {coins : ∀ a, GadgetCoins (n a) (I a) (m a) × (J a → F2) × (J a × Fin (N a + 1) → RunCoins (n a) (I a) (m a))}
    (runnable : ∀ a, Runnable (P a) (d a)) (hh : PTime e hint) (hx : PTime e x) (hc : PTime e challenge) (hω : PTime e coins) :
    PTime e fun a => simulate (P a) (hint a) (x a) (challenge a) (coins a) := by
  have truth := pdec_trueIn (e := ext e J) (ρ := fun p => (P p.1 p.2).conclusion) hn.weaken (hX.pull _ ptree_ext)
    (hd.pull _ ptree_ext) (by polytime) hx.weaken fun p => ⟨(runnable p.1).pos, (runnable p.1).few p.2⟩
  have hactive : PTime e fun a => active (P a) (x a) := by unfold active; polytime
  have hpublish {w : ∀ a, J a × Fin (N a + 1) → Transcript (n a) (I a) (m a) (X a) × F2} (hw : PTime e w) :
      PTime e fun a => publish (P a) (x a) (w a) := by
    unfold publish; polytime
  refine .pair (hpublish ?_) (by unfold sumOfKeys; polytime)
  unfold planted session Program.challenged runOf
  polytime

end SymmetricActions.Cards
