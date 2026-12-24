import EkexMemory.Program.Slots
import EkexMemory.Program.Moves

/-! # What each party does in one dialogue

`dialogue` is defined from the secrets of both parties. Here we split it into Alice's moves and Bob's, each of which reads only that
party's secrets and coins, and the slots that have already been filled. -/

noncomputable section
namespace EkexMemory
open Complexity EKEX Dialogue
open Slots (time numberTime endTime)
set_option synthInstance.maxSize 4000
variable {last : ℕ}

/-! ## The coins -/

/-- Whether Alice would force with each probability, her errors for each γ, and her first number. -/
abbrev AliceCoins : Type := Dice × (Chance → Fin 66 → 𝔽) × 𝔽

namespace AliceCoins

def draw (f : Form) : Law AliceCoins :=
  dice.prod ((Law.pi fun γ : Chance => (forcingErrors f.T γ.value).map fun e (l : Fin 66) => e l).prod (unif 𝔽))

def forces (c : AliceCoins) (a : Bool) (Q : Topic) : Bool := c.1 (if a = Q.v then Q.γ else Q.φ)

def errors (c : AliceCoins) (a : Bool) (Q : Topic) (l : ℕ) : 𝔽 := if c.forces a Q then c.2.1 Q.γ (.ofNat 66 l) else 0

end AliceCoins

variable (last) (f : Form) (a : Bool) (A : AliceKnows 𝔽) (B : BobKnows 𝔽)

/-- A dialogue with these errors and this first number. -/
def heldWith (Q : Topic) (asks forced : Bool) (e : ℕ → 𝔽) (start : 𝔽) : (Bool × (Fin (last + 3) → 𝔽)) × Ending :=
  let g := Q.v ^^ f.j ^^ asks ^^ B.b
  let M := exchange (fun i => if aliceSends f Q.v i then alice f.T A g (a == Q.v) e else bob f.T B g asks) start
  ((g, fun k => if k.val < f.T + 2 then M k else 0), ending forced asks (M (f.T + 1) = 0))

/-- A dialogue with Bob's first number and Alice's coins. -/
def held (c : 𝔽 × AliceCoins) (Q : Topic) (asks : Bool) : (Bool × (Fin (last + 3) → 𝔽)) × Ending :=
  heldWith last f a A B Q asks (c.2.forces a Q) (c.2.errors a Q) (if aliceSends f Q.v 0 then c.2.2.2 else c.1)

/-- Only the first 66 errors matter. -/
theorem heldWith_first_errors (early : f.T ≤ 128) (Q asks forced) (e : ℕ → 𝔽) (start) :
    heldWith last f a A B Q asks forced (fun l => e (Fin.ofNat 66 l)) start = heldWith last f a A B Q asks forced e start := by
  have same (g) (k) (lt : k < f.T + 2) :
      exchange (fun i => if aliceSends f Q.v i then alice f.T A g (a == Q.v) fun l => e (Fin.ofNat 66 l) else bob f.T B g asks) start k =
        exchange (fun i => if aliceSends f Q.v i then alice f.T A g (a == Q.v) e else bob f.T B g asks) start k := by
    induction k with
    | zero => simp only [exchange]; cases aliceSends f Q.v 0 <;> rfl
    | succ k ih =>
      simp only [exchange, ih (by omega)]
      cases aliceSends f Q.v (k + 1)
      · rfl
      simp only [ite_true, alice, val_ofNat_of_le (show (k + 1) / 2 + 1 ≤ 65 by omega)]
  simp +contextual only [heldWith, same, Nat.lt_add_one]

theorem dialogue_eq_held (early : f.T ≤ 128) (Q asks) :
    ((dialogue f a A B Q asks).map fun d => ((d.1.1, fun k : Fin (last + 3) => d.1.2.getD k 0), d.2)) =
      ((unif 𝔽).prod (AliceCoins.draw f)).map (held last f a A B · Q asks) := by
  refine Law.ext' fun φ => ?_
  let mean (forced e) := (unif 𝔽).ex fun start => φ (heldWith last f a A B Q asks forced e start)
  have listed (M : ℕ → 𝔽) (n k : ℕ) : ((List.range n).map M).getD k 0 = if k < n then M k else 0 := by by_cases h : k < n <;> simp [h]
  calc _ = (coin (Q.force a)).ex fun forced => (if forced then forcingErrors f.T Q.γ.value else .pure 0).ex (mean forced) := by
        simp only [dialogue, mean, heldWith, ← listed]; rfl
    _ = dice.ex fun u => (Law.pi fun γ : Chance => (forcingErrors f.T γ.value).map fun e (l : Fin 66) => e l).ex fun e =>
          mean (AliceCoins.forces (u, e, 0) a Q) (AliceCoins.errors (u, e, 0) a Q) := by
        refine (Law.ex_pi_apply (fun c : Chance => coin c.value) _ _).symm.trans (Law.ex_congr _ fun u => ?_)
        unfold AliceCoins.errors AliceCoins.forces
        rcases (u (if a = Q.v then Q.γ else Q.φ)).eq_false_or_eq_true.symm with forced | forced <;> simp only [forced]
        · exact (Law.ex_const _ _).symm
        · exact (Law.ex_congr _ fun e => by simp only [mean, Law.ex_pure, heldWith_first_errors last f a A B early]).trans
            (Law.ex_pi_apply (fun γ : Chance => (forcingErrors f.T γ.value).map fun e (l : Fin 66) => e l) Q.γ
              fun e => mean true fun l => e (.ofNat 66 l)).symm
    _ = _ := by
        simp only [Law.ex_map, Law.ex_prod, AliceCoins.draw, held]
        refine .trans (Law.ex_congr _ fun u => .trans (Law.ex_congr _ fun e => ?_) (Law.ex_comm ..)) (Law.ex_comm ..)
        by_cases begins : aliceSends f Q.v 0
        · simp only [ite_eq_left begins]; exact (Law.ex_const _ (mean _ _)).symm
        · simp only [ite_eq_right begins]; exact Law.ex_congr _ fun _ => (Law.ex_const _ _).symm

/-! ## The moves -/

variable {last}

/-- The slots that are filled before the time `t`. -/
def Slots.upTo (t : ℕ) (x : Slots last) : Slots last :=
  ⟨if 0 < t then x.held else false, if 0 < t then x.g else false, fun alice k => if numberTime alice k < t then x.number alice k else 0,
    if endTime last < t then x.opened else false, if endTime last + 1 < t then x.asked else false,
    if endTime last + 2 < t then x.discard else false⟩

/-- A party's slot for number `k`, from the other party's slot for the number before. -/
def Dialogue.Speaker.fills (s : Speaker 𝔽) (start : 𝔽) (v alice : Bool) (x : Slots last) (k : Fin (last + 3)) : 𝔽 :=
  if aliceSends f v k = alice ∧ k.val < f.T + 2 then
    if s.copies then (if k.val = 0 then start else x.number (!alice) (.ofNat _ (k.val - 1)) + s.step (k.val - 1)) else s.value k
  else 0

/-- The slots that are not a party's own are ignored. -/
def aliceMoves (c : AliceCoins) (Q : Topic) (x : Slots last) : Slots last :=
  let own := (alice f.T A x.g (a == Q.v) (c.errors a Q)).fills f c.2.2 Q.v true x
  { held := false
    g := false
    number _ := own
    opened := c.forces a Q || own (.ofNat _ (f.T + 1)) + x.number false (.ofNat _ (f.T + 1)) ≠ 0
    asked := false
    discard := x.opened && !c.forces a Q && !x.asked }

@[inherit_doc aliceMoves] def bobMoves (start : 𝔽) (Q : Topic) (asks : Bool) (x : Slots last) : Slots last :=
  let g := Q.v ^^ f.j ^^ asks ^^ B.b
  { held := true
    g
    number _ := (bob f.T B g asks).fills f start Q.v false x
    opened := false
    asked := x.opened && asks
    discard := false }

theorem Dialogue.Speaker.fills_eq {s : Speaker 𝔽} {sender : ℕ → Speaker 𝔽} {own start : 𝔽} {v alice g : Bool} {d : Ending} {t : ℕ}
    (mine : ∀ i, aliceSends f v i = alice → sender i = s ∧ (i = 0 → start = own)) {k : Fin (last + 3)} (due : numberTime alice k ≤ t) :
    letI x : Slots last := .of f v ((g, fun k => if k.val < f.T + 2 then exchange sender start k else 0), d)
    s.fills f own v alice (x.upTo t) k = x.number alice k := by
  obtain ⟨k, lt⟩ := k
  simp only [fills, Slots.of, Slots.upTo, ← ite_and]
  refine if_ctx_congr Iff.rfl (fun ⟨sends, inside⟩ => ?_) fun _ => rfl
  obtain ⟨rfl, first⟩ := mine k sends
  obtain _ | k := k
  · simp [exchange, first rfl]
  have heard : numberTime (!alice) k < t ∧ aliceSends f v k = (!alice) ∧ k < f.T + 2 :=
    ⟨by cases alice <;> simp [numberTime] at due ⊢ <;> omega, by simp [← sends, aliceSends_succ], by omega⟩
  simp only [exchange, Nat.add_sub_cancel, val_ofNat_of_le (show k ≤ last + 2 by omega), ite_eq_left heard, Nat.succ_ne_zero, ite_false]

/-- Each of the three bits of the ending follows from what its sender knows. -/
theorem ending_bits (inside : f.T ≤ last + 1) (v g forced asks : Bool) (M : ℕ → 𝔽) :
    letI x : Slots last := .of f v ((g, fun k => if k.val < f.T + 2 then M k else 0), ending forced asks (M (f.T + 1) = 0))
    x.opened = (forced || x.number true (.ofNat _ (f.T + 1)) + x.number false (.ofNat _ (f.T + 1)) ≠ 0) ∧
      x.asked = (x.opened && asks) ∧ x.discard = (x.opened && !forced && !x.asked) := by
  simp only [Slots.of, val_ofNat_of_le (show f.T + 1 ≤ last + 2 by omega), Nat.lt_add_one, ite_true]
  by_cases zero : M (f.T + 1) = 0 <;> by_cases sends : aliceSends f v (f.T + 1) <;> cases forced <;> cases asks <;> simp [ending, zero, sends]

/-- **The two parties' moves make the dialogue.** -/
theorem moves_eq (inside : f.T ≤ last + 1) (c : 𝔽 × AliceCoins) (Q asks) (j : Idx (Slots last)) :
    letI x := Slots.of f Q.v (held last f a A B c Q asks)
    if time j % 2 = 0 then bit j x = bit j (bobMoves f B c.1 Q asks (x.upTo (time j)))
    else bit j x = bit j (aliceMoves f a A c.2 Q (x.upTo (time j))) := by
  obtain ⟨x, same⟩ : ∃ x, x = Slots.of f Q.v (held last f a A B c Q asks) := ⟨_, rfl⟩
  have hers {t k} (due : numberTime true (k : Fin (last + 3)) ≤ t) :
      (alice f.T A (x.upTo t).g (a == Q.v) (c.2.errors a Q)).fills f c.2.2.2 Q.v true (x.upTo t) k = x.number true k := by
    rw [show (x.upTo t).g = x.g from ite_eq_left (by simp [numberTime] at due; omega), same]
    exact Speaker.fills_eq f (fun i sends => ⟨ite_eq_left sends, fun zero => ite_eq_left (zero ▸ sends)⟩) due
  have his (k : Fin (last + 3)) : (bob f.T B (Q.v ^^ f.j ^^ asks ^^ B.b) asks).fills f c.1 Q.v false (x.upTo (numberTime false k)) k =
      x.number false k :=
    same ▸ Speaker.fills_eq f (fun i sends => ⟨by simp [sends], fun zero => by simp [zero ▸ sends]⟩) le_rfl
  have bits : (x.held, x.g) = (true, Q.v ^^ f.j ^^ asks ^^ B.b) ∧
      x.opened = (c.2.forces a Q || x.number true (.ofNat _ (f.T + 1)) + x.number false (.ofNat _ (f.T + 1)) ≠ 0) ∧
      x.asked = (x.opened && asks) ∧ x.discard = (x.opened && !c.2.forces a Q && !x.asked) := by
    subst same
    exact ⟨rfl, ending_bits f inside ..⟩
  have odd : endTime last % 2 = 1 := by simp [endTime]
  rw [← same]
  have due : numberTime true (Fin.ofNat (last + 3) (f.T + 1)) ≤ endTime last ∧ numberTime false (Fin.ofNat (last + 3) (f.T + 1)) < endTime last := by
    generalize Fin.ofNat (last + 3) (f.T + 1) = k
    simp [numberTime, endTime]; omega
  have opened : x.opened = (aliceMoves f a A c.2 Q (x.upTo (endTime last))).opened := by
    simp only [aliceMoves, hers due.1]
    simp only [bits.2.1, Slots.upTo, ite_eq_left due.2]
  have asked : x.asked = (bobMoves f B c.1 Q asks (x.upTo (endTime last + 1))).asked := bits.2.2.1.trans (by simp [bobMoves, Slots.upTo])
  have discard : x.discard = (aliceMoves f a A c.2 Q (x.upTo (endTime last + 2))).discard := bits.2.2.2.trans (by simp [aliceMoves, Slots.upTo])
  rcases j with j | ⟨_ | _, k, j⟩ | j | j | j
  · exact (ite_eq_left (Nat.zero_mod 2)).mpr (congrArg (bit j) bits.1)
  · exact (ite_eq_left (Nat.mul_mod_right 2 _)).mpr (congrArg (bit j) (his k).symm)
  · exact (ite_eq_right (by omega : (2 * (k.val / 2) + 1) % 2 ≠ 0)).mpr (congrArg (bit j) (hers le_rfl).symm)
  · exact (ite_eq_right (by omega : endTime last % 2 ≠ 0)).mpr (congrArg (bit j) opened)
  · exact (ite_eq_left (by omega : (endTime last + 1) % 2 = 0)).mpr (congrArg (bit j) asked)
  · exact (ite_eq_right (by omega : (endTime last + 2) % 2 ≠ 0)).mpr (congrArg (bit j) discard)

/-! ## Their circuits -/

variable (few : last ≤ 127) (i : Fin 8)
include few

theorem samples_aliceCoins : Samples (fun _ : Unit => AliceCoins.draw (form (last + 1) i)) (2 ^ 60) := by
  have errors := Samples.pi (Fintype.card_fin 4097).le fun γ : Chance => samples_forcing few i γ.value
  have tossed : Samples (fun _ : Unit => dice) (2 ^ 40) := by circuit [dice]
  exact (tossed.prod (errors.prod (t := 2 ^ 40) (by circuit))).mono (by norm_num)

theorem circuit_aliceMoves (a : Bool) : HasCirc (fun x : AliceSecrets last × (Fin 4 → 𝔽) × AliceCoins × Topic × Slots last =>
    aliceMoves (form (last + 1) i) a (x.1.knows x.2.1 i) x.2.2.1 x.2.2.2.1 x.2.2.2.2) (2 ^ 72) := by
  obtain ⟨number, same⟩ : ∃ number : _ → _ → _ → _ → 𝔽, ∀ G (s : AliceSecrets last) decoded g,
    PowerSeries.coeff (form (last + 1) i).T (G * aliceSeries (s.knows decoded i) g) = number G s decoded g := ⟨_, fun _ _ _ _ => rfl⟩
  have each (G) : HasCirc (fun x : (_ × _) × _ => number G x.1.1 x.1.2 x.2) (2 ^ 62) :=
    ((Circuit.cases (n := 2) (l := 100) Circuit.snd (by simp) (by circuit) fun g =>
      Circuit.after (circuit_aliceNumber few i g G) _ Circuit.fst).mono (by norm_num)).congr fun _ => (same ..).symm
  circuit [aliceMoves, Speaker.fills.eq_unfold, alice, same, AliceCoins.errors, AliceCoins.forces]

theorem circuit_bobMoves : HasCirc (fun x : BobSecrets last × 𝔽 × Topic × Bool × Slots last =>
    bobMoves (form (last + 1) i) (x.1.knows i) x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) (2 ^ 72) := by
  obtain ⟨number, same⟩ : ∃ number : _ → _ → _ → 𝔽, ∀ G (s : BobSecrets last) g,
    PowerSeries.coeff (form (last + 1) i).T (G * bobSeries (s.knows i) g) = number G s g := ⟨_, fun _ _ _ => rfl⟩
  have each (G) : HasCirc (fun x : _ × _ => number G x.1 x.2) (2 ^ 62) :=
    ((Circuit.cases (n := 2) (l := 100) Circuit.snd (by simp) (by circuit) fun g =>
      Circuit.after (circuit_bobNumber few i g G) _ Circuit.fst).mono (by norm_num)).congr fun _ => (same ..).symm
  have own (s : BobSecrets last) : (s.knows i).b = (s i).1 := rfl
  circuit [bobMoves, Speaker.fills.eq_unfold, bob, same, own]

end EkexMemory
