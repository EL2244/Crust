import Vrf.Vole.Quantum.Witness.Cipher
import Vrf.Vole.Endings.Witness.One
import Vrf.Vole.Endings.Witness.Two
import Vrf.Vole.QuantumHide.Endings
import Vrf.Qrom.Witness.Trees
/-! # The endings against quantum queries: instances, a broken form, and pins -/
noncomputable section
namespace Vrf.Vole.QWitness
open Classical Common Gadget Fintype Select Vrf.Math

/-! ## Degree 2 at 9 trees, 112 bits, 17-byte commitments and one hash of 64 + 112 bits -/
@[reducible] def gate₀ : LeanForm :=
  { G := Crt.even 9 112, Tail := Fin 128, Pad := Empty, Com := Bits (Fin 136), dm := 0, ln := 4, z := Real.sizes 1 1,
    co := .derived (), t := 1, Head := Fin 128, R := Real.low (.inl 0), sa := .hashed }
abbrev Text := Script (S := gate₀.S) gate₀.R (Gf 128 × Unit)
instance : Fintype gate₀.S.First := haveI : Fintype gate₀.S.Fix := inferInstance; inferInstance
set_option synthInstance.maxSize 512 in
instance : Fintype Text := inferInstanceAs (Fintype ((Gf 128 × (Gf 128 × Unit) × gate₀.S.First × Unit) ×
  Option ((Fin 4 → Gf 128) × (Fin 4 → Gf 128) × Unit) × (Fin 1 → Option Unit) × Option ((Fin 0 → Gf 128) × Gf 128)))
def text (s s' : Gf 128) : Text := ((s, (s', ()), (0, 0, 0), ()), none, fun _ => none, none)
instance : Nonempty Text := ⟨text 0 0⟩
/-- The salt is the statement, the coins have a key, and the points hold whole transcripts. -/
@[reducible] def gate : LeanForm := { gate₀ with
  z := ⟨Gf 128 × Unit, Unit, Text, Real.Long, 2 ^ 32, 2 ^ 48 / 2 * 2 ^ 112, 2 ^ (64 + 112), true, true⟩, co := .keyed () 0, sa := .direct (.refl _) }
theorem gate_page : gate.toForm.Page 112 := Real.page (by decide) _ rfl rfl (le_trans (by rw [card_prod, Real.card_gf, ← pow_add])
  (card_le_of_injective (fun x : Gf 128 × Gf 128 => text x.1 x.2) fun _ _ e => Prod.ext (congrArg (·.1.1) e) (congrArg (·.1.2.1.1) e)))
/-- With no third hash and one hash for the ground bits and Δ, the error is W/2^128. -/
theorem least : ∃ e : Fin gate.z.num ≃ Fin (2 ^ 48 / 2) × gate.G.Chal, let μ : Ending gate.X := .least _ e
    μ.QSound (S := gate.S) (gate.runsAt μ (.refl _)) (.random Pt.law) (gate.R.flatDoom rfl (2 ^ (-128 : ℤ)))
      fun q d h => work gate.S gate.R q d h / 2 ^ 128 :=
  let ⟨g, ⟨e⟩⟩ := leanEndQuantum.2.2.2 gate 112 (by norm_num) gate_page.bits rfl rfl
  ⟨e, (leanEndQuantum.2.2.1 gate (.least _ e) 112 _ ⟨⟨nofun⟩, rfl⟩ gate_page g (card_fin _) (Real.low_graded _) (9, 112, 17)
    (by decide +kernel) ⟨rfl, Real.card_bits _, by decide⟩).1 _⟩
/-- Degree 9 on a running transcript, with a hashed salt and a key for the coins. -/
@[reducible] def nine : LeanForm := { F with
  z := ⟨Real.Long, Unit, Whole, Real.Long, 2 ^ 32, 2 ^ 48 / 9 * 2 ^ 112, 2 ^ (64 + 112), true, true⟩, co := .keyed () 0, sa := .hashed }
theorem joint : ∃ e : Fin nine.z.num ≃ Fin (2 ^ 48 / 9) × nine.G.Chal, let μ : Ending nine.X := .joint _ e
    (μ.QSound (S := nine.S) (nine.runsAt μ (.refl _)) (.random Pt.law) doom fun q d h => work nine.S nine.R q d h / 2 ^ 128) ∧
    μ.QHides (S := nine.S) (nine.runFakerAt μ (.refl _)) (nine.tells _ _) true fun stuck W n W' =>
      salted (2 ^ card nine.Head) (nine.spread 128) (nine.fibre 128) nine.co.load stuck W n (meet nine.sa nine.co n W') :=
  have p := Real.lean_page 136
  have P : nine.toForm.Page 112 := ⟨p.field, rfl, p.bits,
    (Real.card_bits 256).ge.trans (card_le_of_injective script fun _ _ e => congrArg (·.1.2.1) e), p.inj⟩
  let ⟨g, ⟨e⟩⟩ := leanEndQuantum.2.2.2 nine 112 (by norm_num) P.bits rfl rfl
  ⟨e, (leanEndQuantum.2.2.1 nine (.joint _ e) 112 _ trivial P g (card_fin _) (Real.graded _) (9, 112, 17)
    (by decide +kernel) ⟨rfl, Real.card_bits _, by decide⟩).1 _,
    (leanEndSalted nine (.joint _ e) 128 ⟨Crt.exact_9_112, Real.graded _, @Qrom.Normal.Trees.Witness.finite_pt _ _ _
      (inferInstanceAs (Finite (Gf 128))) (inferInstanceAs (Finite Unit)) (inferInstanceAs (Finite Unit)) inferInstance
      (inferInstanceAs (Finite (Option _))), trivial⟩ trivial rfl (by simp [ZMod.card])).1 _⟩
/-- lean.py at degree 2, with digests. -/
theorem two : (Real.gate.opsAt .two).QSound (.random Pt.law) (Real.gate.R.flatDoom rfl (2 ^ (-128 : ℤ))) fun q d h =>
    work Real.gate.S Real.gate.R q d h / 2 ^ 134 + chainBound (work Real.gate.S Real.gate.R q d h) (1 / 2 ^ 128) (2 ^ 256) 4 :=
  (leanEndQuantum.2.2.1 Real.gate .two 110 _ ⟨⟨nofun⟩, rfl⟩ Real.gate_page (grinds _ _ (by norm_num) rfl rfl) (card_fin _) (Real.low_graded _)
    (8, 110, 17) (by decide +kernel) ⟨rfl, Real.card_bits _, by decide⟩).2 (.inr Real.room)
open Witness in
/-- ref.py's set for Ascon on one tree, where Δ = 0 is taken. -/
theorem one : refEnd.QSound (S := ref.S) (ref.opsAt refEnd) (.random Pt.law) (ref.R.flatDoom rfl (2 ^ (-128 : ℤ))) fun q d h =>
    work ref.S ref.R q d h / 2 ^ 129 + chainBound (work ref.S ref.R q d h) (9 / 2 ^ 130) (2 ^ 256) 4 := by
  refine ((wholeEndQuantum.2 ref refEnd 121 9 _ ref_ok ⟨Real.card_gf, rfl, ref_bits, (Real.card_bits 256).ge, exact₁.1.inj⟩
    (pow_add 2 128 9).ge (Real.high_graded _)).2.1 (.inl rfl)).mono fun q d h => le_of_eq ?_
  have l : leafErr ref.S = 1 / 2 ^ 129 := by simp [leafErr, ZMod.card]; norm_num
  rw [l, mul_one_div, show ref.toForm.d = 9 from rfl]
  congr 2; norm_num

open Toy
/-- With no third hash and constraints in the degree check, no bound is below 1 - 2^-20 at 68 calls. -/
theorem needs_ok (b : ℕ → ℕ → ℕ → ℝ) (h : (Ending.two).QSound (X := F₄.X) (F₄.opsAt .two) (.random Pt.law) (R.flatDoom rfl 0) b) :
    1 - 1 / 2 ^ 20 ≤ b 0 0 68 :=
  noThird.2.trans ((endGames.2.1 _ _ _ _ _ _ _ _ .two _ _ _ _ _ _ _ b _ _ .closed Qrom.all _ 0 0 68
    (fixed_dooms (S := F₄.S) (plain_flat _ _) say _ boolean) ((Quantum.Lifting.mixtures.1 _ _ _).1 _)
    ((Qrom.Counted.classical (Nizk.calls_own noThird.1.2.law)).mono (Nat.zero_le 1) le_rfl le_rfl le_rfl)).2 _ h)
@[reducible] def zo (num den : ℕ) [NeZero den] : Sizes := ⟨Bits (Fin 96), Bits (Fin 96), Long, Unit, 1, num, den, false, true⟩
theorem one_ok {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)} {k e} (h : 2 * max 2 (S.dm + 1) < card S.K) :
    (Ending.one (X := X) k e).Ok R := h
theorem cut_one {α : Type} [Fintype α] {n : ℕ} (h : card α = n) : Nonempty (Fin n ≃ Fin 1 × α) := ⟨equivOfCardEq (by simp [h])⟩
/-- The premises for leaves from a cipher hold together with one hash of den values, which gives a challenge of 32 bits if it is below 2^32. -/
theorem cipherOne (num den : ℕ) [NeZero den] (hn : num = 2 ^ 32) : ∃ (b : Pos ⊕ Pos ↪ Blk) (e : Fin num ≃ Fin 1 × Sc.Chal) (n : ℕ), n = 2 ^ 32 ∧
    let μ : Ending ((zo num den).space Sc Unit Unit (Sc.Leaves Blk)) := .one 1 e
    μ.QSound (ciphered (X := (zo num den).space Sc Unit Unit (Sc.Leaves Blk)) (flat _) (.refl _) (leaf b) (μ.chain Rc) (.bare (.refl _)) .fresh)
      (Core.beside (Core.idealCipher (Unit × Blk) Blk) (.random Pt.law)) (Rc.flatDoom rfl 0)
      fun q d h => let W := Core.work q d (h + (136 : ℕ) + nv Sc Rc)
        W * ((1 : ℕ) / card Blk) + chainBound W (roundErr Sc (zo num den) n 0) (2 ^ 256) 4 := by
  obtain ⟨b⟩ : Nonempty (Pos ⊕ Pos ↪ Blk) := Function.Embedding.nonempty_of_card_le (by simp [ZMod.card])
  obtain ⟨e⟩ : Nonempty (Fin num ≃ Fin 1 × Sc.Chal) := cut_one (card_Ch'.trans hn.symm)
  refine ⟨b, e, _, card_Ch', Ending.QSound.mono ((cipherEndLeaves Sc Rc (zo num den) Unit Unit (Sc.Leaves Blk) Unit (Unit × Blk) Blk (flat _) (.refl _) (leaf b)
    (.bare (.refl _)) .fresh (.one 1 e) 0 (Rc.flatDoom rfl 0) (.refl _) (fun _ => ()) (b ∘ .inl) (b ∘ .inr) (.refl _) 1 136
    (one_ok (by rw [show @card Sc.K Sc.finK = 2 ^ 32 from Subsingleton.elim (Sc.finK) _ ▸ card_K]; exact (by norm_num : 2 * max 2 (0 + 1) < 2 ^ 32))) iso.injective
    ⟨fun s _ _ _ _ => ⟨.C (s : K), (Polynomial.natDegree_C _).trans_le (Nat.zero_le _), fun _ => Polynomial.eval_C.symm⟩,
      fun _ _ _ _ _ _ => ⟨0, Nat.zero_le _, fun _ => Polynomial.eval_zero.symm⟩⟩
    (card_congr (.refl _)).le (card_room _ _) (fun x e => nomatch b.injective e) le_rfl (fun _ y => (Set.ncard_le_one (Set.toFinite _)).2
      fun p ⟨_, a⟩ p' ⟨_, a'⟩ => ?_) (fun _ _ _ _ _ => rfl) fun C s π hC => ?_).2 (2 ^ 256) (by positivity) (.inl rfl)
      (Real.room.trans_eq (congrArg _ (card_congr (.refl _))))) fun q d h => le_rfl⟩
  · rcases a with a | a <;> rcases a' with a' | a' <;> cases b.injective (a.trans a'.symm) <;> rfl
  have sm : (hashed (X := (zo num den).space Sc Unit Unit _) (flat _) (.refl _) (Vole.digests Rc _) (.bare (.refl _)) .fresh).Small :=
    small_digests (fun _ _ _ => .pure _ _) (fun _ _ _ _ => .pure _ _) (fun _ _ _ _ => .inr (Option.some_ne_none _)) fun _ _ _ => .pure _ _
  have sC : (hashed (X := (zo num den).space Sc Unit Unit _) (flat _) (.refl _) C (.bare (.refl _)) .fresh).Small := by
    rcases hC with rfl | ⟨c, rfl⟩
    exacts [Ending.small_chain _ sm, Ending.small_running _ c sm]
  have lf (σ i j s) : Brief (leaf b σ i j s) 2 := (Brief.call _).bind fun _ => (Brief.call _).bind fun _ => .pure _ 0
  have := (brief_cipheredAt (z := zo num den) (μ := .one 1 e) (T := flat _) (e := .refl _) (sa := .bare (.refl _)) (co := .fresh) (a := 0) (c := 5)
    (fun _ _ _ => .pure _ _) lf s (fun _ _ _ _ => sC.replay ..) sC.last π).mono (show _ ≤ 136 by simp [Shape.width])
  exact ⟨this.1, this.2.law⟩

/-! ## Pins -/
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)}
/-- On a running transcript, `least` tries its counters at the transcript of the rounds and `joint` at the transcript with the last
message. A counter is one call, and gives c exactly if its answer is below num and cuts to c. -/
theorem pin_running (e : Script R X.Salt ↪ X.D) (g : (z : Pt R X) → z.Ans) (k) (t : Fin X.num ≃ Fin k × S.Chal) :
    (∀ s σ f q π, ((Ending.least k t).running R e).h₃ g s σ f q π = (((Ending.least k t).running R e).stage g s σ f q π R.more).1) ∧
    (∀ h a b, (val g (((Ending.joint k t).running R e).third h a b)).2.2.2 = some (a, b)) ∧
    (∀ h, ((Ending.least k t).running R e).chi h = pure 0 ∧ ((Ending.joint k t).running R e).chi h = at' (.chi (e h))) ∧
    ∀ μ ∈ [Ending.one k t, .joint k t, .least k t], ∀ h i, ((μ.running R e).last h i).Calls (fun _ => true) 1 ∧
      ∀ c, val g ((μ.running R e).last h i) = some c ↔ ∃ p : (g (.grind (e h) i)).val < X.num, (t ⟨_, p⟩).2 = c := by
  refine ⟨fun _ _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ => ⟨rfl, rfl⟩, fun μ m h i => ?_⟩
  have := (pin_chains g).2 k t (e h) i
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl <;> exact this
end Vrf.Vole.QWitness
