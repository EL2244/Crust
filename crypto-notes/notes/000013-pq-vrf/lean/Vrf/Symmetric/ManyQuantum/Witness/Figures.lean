import Vrf.Symmetric.ManyQuantum.Main
import Vrf.Symmetric.Quantum.Witness.Figures
import Vrf.Qrom.Witness.Counted
import Vrf.Qrom.Proof.Normal.InnerClash
/-! # Figures for many owners at Ascon's sets of trees, with commitments of 136 bits and inputs of 256 bits -/
noncomputable section
namespace Vrf.Symmetric.ManyQuantum.Witness
open Classical Vole Qrom AsconVrf AsconVrf.Many Quantum.Witness
open Vrf.Core hiding Played
open Common hiding right PK Block
open Nizk (rom)

/-- The errors of keys are about m/2^128, for up to 2^64 owners. -/
def KeyErr : Prop := ∀ m : ℕ, m ≤ 2 ^ 64 → m / 2 ^ 128 ≤ keyErr m ∧ keyErr m ≤ 1.25 * m / 2 ^ 128 + 1 / 2 ^ 320
/-- The counts are those of Played and Sends. A player that calls the permutation and asks the second owner for a proof meets them
with one classical call and one request, and not with fewer. A player with one slot in one layer on H′ meets them too. -/
def Spent : Prop := let a {Q M M' : Type} : (Q ⊕ M) ⊕ M' → Bool := Sum.elim Sum.isLeft all
  (∀ (Q : Type) (R : Q → Type) (S : System Q R) (A : Calling S) q d h n, Many.Meets A q d h n ↔ Played a a 1 q d h A ∧ ∀ k, Law.Calls (!a ·) (A k) n) ∧
  let S := (named Input trees 136 sent .fresh).outputsAny 2 Cipher.Dg
  let A : Calling S := fun _ => right (call (true, 0)) >>= fun _ => (·.1.isSome) <$> left (right (call (R := S.Reply) (.act (.prove 1 0 ()))))
  Many.Meets A 0 0 1 1 ∧ (∀ q n, ¬ Many.Meets A q 0 0 n) ∧ (∀ q d h, ¬ Many.Meets A q d h 0) ∧
  ∃ B : Quantum.Attacker S.Pub _ _ Prop, B.Caps a 1 1 1 1 ∧ ¬ B.Caps a 1 0 0 1 ∧ Many.Meets (S := S) B.shadow 1 1 1 0
/-- The attacker that computes Ascon's permutation answers its call of P by Ascon.P, and passes a request on. -/
def Computes : Prop := ∀ (S : Quantum.Regs) ψ (x : Block) (y : Input) (w : Block → Prop), let N := named Input trees 136 sizes (.derived ())
  let ask := Sum.inr (Asks.output ((1 : Fin 2), y))
  computing (⟨S, ψ, fun _ => .ask (.inr (true, x)) fun r => .ask (.inl ask) fun _ => .ret (w r)⟩ : N.Caller Cipher.Dg 2 fun _ : Bool × Block => Block) =
    fun _ => .ask ask fun _ => .ret (w (Ascon.P x))
/-- At most 2^64 requests and owners, and the work 2^100 with each request as a layer, or with the reduction's hashes. -/
def Within (q d h n m : ℕ) : Prop :=
  n + m ≤ 2 ^ 64 ∧ work q (max d (n + 1)) h ≤ 2 ^ 100 ∧ work q d (h + 2 * n + 3 * m + 1 : ℕ) ≤ 2 ^ 100
/-- δ is at most 2^-13 and the advantage of B at Ascon's permutation, which is at most 2^-12 at an ideal one. -/
def Level {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (m : ℕ) (δ : ℝ) (B : Calling ((hashFrame Input V).keyed.testedAny m)) : Prop :=
  let C := keyedOn (V := V) direct Input (·.elim)
  δ ≤ 1 / 2 ^ 13 + C.tellingAny m (beside (rom (.random (law direct Input)) ν) (.fixed (both Ascon.P))) (unif _) (unif _) (Many.ordered m B) ∧
    C.tellingAny m (idealWorld direct Input (.random ν)) (unif _) (unif _) (Many.ordered m B) ≤ 1 / 2 ^ 12
/-- The same for each player against D within these counts. -/
def Levels {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (D : Told (Ans direct Input) V) (ω : PMF D.F.PK) (η : PMF D.F.Val)
    (B : (m : ℕ) → PMF Cipher.Dg → Calling (D.outputsAny m Cipher.Dg) → Calling ((hashFrame Input V).keyed.testedAny m)) : Prop :=
  ∀ m μ (A : Calling (D.outputsAny m Cipher.Dg)) q d h n, Many.Meets A q d h n → Within q d h n m →
    Level ν m ((D.tells.simulator m _ ω η).delta (Normal.world (rom (.random (law direct Input)) ν) _ μ) (fun _ => μ) A.real) (B m μ A)
/-- The counts admit 2^32 quantum queries in sequence, 2^64 classical ones, 2^63 requests and 2^63 owners. Those for derived
coins admit 2^32 quantum queries in 2^20 layers, 2^64 classical ones, 2^32 requests and 2^28 owners. -/
def Counts : Prop := Within (2 ^ 32) (2 ^ 32) (2 ^ 64) (2 ^ 63) (2 ^ 63) ∧
  (4 * (2 ^ 20 : ℕ) + 1) * work (2 ^ 32 : ℕ) (max (2 ^ 20 : ℕ) (2 ^ 32 + 2 : ℕ)) (2 ^ 64 + 2 ^ 32 + 2 ^ 28 + 1 : ℕ) ≤ 2 ^ 119
/-- **Digests,** with a hashed salt and a key of 256 bits for the coins of each owner. -/
def DigestsAt : Prop := EachSet fun Γ b => let L := AsconVrf.form Input Γ 136 (sizesAt b) (.keyed () 0) .hashed
  let D := withKey Input Γ 136 (sizesAt b) (.keyed () 0) .hashed (digests (S := L.S) L.R L.X) id rfl
  Levels Pt.law D (unif _) (unif _) fun m => Many.passed m D.tells
/-- **Runs,** where the salt is the statement. Statements and transcripts are finitely many. -/
def RunsAt : Prop := EachSet fun Γ b => Finite (St In) ∧ Finite (RecordAt Γ) ∧ ∀ [Fintype (St In)] [Fintype (RecordAt Γ)],
  let L := AsconVrf.form In Γ 136 (longAt Γ b) (.keyed () 0) (.direct (.refl _))
  let D := withKey In Γ 136 (longAt Γ b) (.keyed () 0) (.direct (.refl _)) (running (S := L.S) L.R L.X (.refl _)) id rfl
  Levels Pt.law D (unif _) (unif _) fun m => Many.passed m D.tells
/-- **Named hashes,** with fresh coins and 256 sent bits. -/
def NamedAt : Prop := EachSet fun Γ b => let z := sentAt b; let N := named Input Γ 136 z .fresh; let X := (whole Input Γ 136 z .fresh).tells
  ∀ m μ (A : Calling (N.outputsAny m Cipher.Dg)) q d h n, Many.Meets A q d h n → Within q d h n m →
    Level Pt.law m ((N.simulatorAny X m _ (unif _) (unif _)).delta (Normal.world (hashWorld Input Γ 136 z) _ μ) (fun _ => μ) A.real)
      ((passing _ (X.teller m)).run ((passing _ (N.renamerAny m)).run ((passingLayer _ (Normal.toValues id Normal.named μ)).run A)))
/-- **Derived coins,** for up to 2^28 owners. δ is at most 2^-99 and the main term at the predictor's chance on Ascon's permutation.
At its chance on an ideal one, the main term is at most 1/2 up to W = 2^119/(4 d + 1). -/
def DerivedAt : Prop := EachSet fun Γ b => let z := sizesAt b; let N := named Input Γ 136 z (.derived ()); let E := hashWorld Input Γ 136 z
  ∀ m (A : N.Caller Cipher.Dg m fun _ : Bool × Block => Block) (q d h n : ℕ), A.Caps (Sum.elim Sum.isLeft all) 1 q d h →
    (∀ k, Law.Calls (Sum.elim Sum.isRight fun _ => false) (A.tree k).skel n) → m ≤ 2 ^ 28 → n ≤ 2 ^ 63 → 4 * d + 1 ≤ 2 ^ 28 →
    (4 * d + 1) * work q (max d (n + 2 : ℕ)) (h + n + m + 1 : ℕ) ≤ 2 ^ 119 →
    let S := probedOn Input (Hashes Input Γ 136 z (.derived ()) .hashed) m
    let main (E') := √(4 * d + 1) * (√(S.chance E' (S.predicts (q + 1)) (predictorOn A) + (14 * (h * n / 2 ^ 256 + n ^ 2 / 2 ^ 256) +
      2 * n * (lean Input Γ 136 z (.derived ()) 0).faker.stuck)) + 28 * √(q * d * n / 2 ^ 256))
    (N.honestly Cipher.Dg m).delta (Normal.world E _ (unif _)) (fun _ => unif _) (computing A) ≤ main (beside E (.fixed (both Ascon.P))) + 1 / 2 ^ 99 ∧
    main (idealWorld direct Input (.random Pt.law)) ≤ 1 / 2

theorem choose_le {m : ℕ} {M : ℝ} (h : (m : ℝ) ≤ M) : (m.choose 2 : ℝ) ≤ m * M := by
  have : (m.choose 2 : ℝ) ≤ m ^ 2 := by exact_mod_cast Nat.choose_le_pow m 2
  nlinarith [m.cast_nonneg (α := ℝ)]
theorem keyErrs : KeyErr := fun m h => by
  have h : (m : ℝ) ≤ 2 ^ 64 := by exact_mod_cast h
  have c := choose_le h; have c0 := (m.choose 2).cast_nonneg (α := ℝ); have m0 := m.cast_nonneg (α := ℝ)
  have a : (m.choose 2 : ℝ) / 2 ^ 448 ≤ 1 / 2 ^ 320 := by
    rw [show (2 : ℝ) ^ 448 = 2 ^ 128 * 2 ^ 320 from pow_add 2 128 320, ← div_div]
    exact div_le_div_of_nonneg_right ((div_le_one (by positivity)).2 (by nlinarith)) (by positivity)
  have b : (m.choose 2 : ℝ) / 2 ^ 264 ≤ m * 2 ^ 64 / 2 ^ 256 := by
    rw [show (2 : ℝ) ^ 264 = 2 ^ 8 * 2 ^ 256 from pow_add 2 8 256, ← div_div]
    exact div_le_div_of_nonneg_right ((div_le_self c0 (by norm_num)).trans c) (by positivity)
  have a0 : 0 ≤ (m.choose 2 : ℝ) / 2 ^ 448 := div_nonneg c0 (pow_nonneg zero_le_two _)
  have b0 : 0 ≤ (m.choose 2 : ℝ) / 2 ^ 264 := div_nonneg c0 (pow_nonneg zero_le_two _)
  unfold keyErr twinErr
  generalize (m.choose 2 : ℝ) / 2 ^ 448 = x at a a0 ⊢; generalize (m.choose 2 : ℝ) / 2 ^ 264 = y at b b0 ⊢; generalize (1 : ℝ) / 2 ^ 320 = t at a ⊢
  constructor <;> linarith
theorem spent : Spent := by
  let S : Quantum.Regs := { X := Unit, V := Cipher.Dg, W := Unit, K := 1 }
  refine ⟨fun _ _ _ _ _ _ _ _ => Iff.rfl, ⟨(playing.1 ..).2.2.1 _ fun _ => by exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩,
    fun _ => ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩, fun q n c => ?_, fun q d h c => absurd ((c.2 fun _ => (0 : PK)).2 0).1 (by decide), ?_⟩
  · obtain ⟨p', u, e⟩ := Qrom.Witness.no_layer (((playing.1 ..).2.2.2.2 _ c.1).1 fun _ => (0 : PK))
    refine absurd (@calls_same _ _ _ ?_ _ _ _ e.symm _ u).1 (Nat.not_succ_le_zero 0)
    rintro ((((c | c) | c) | e | (_ | _) | p) | c)
    exacts [inferInstance, inferInstance, ⟨(0 : Cipher.Dg)⟩, ⟨none⟩, ⟨(none, ())⟩, ⟨none⟩, ⟨()⟩, ⟨(0 : Block)⟩]
  · refine ⟨⟨S, Pi.single 0 1, fun k => .layer {0} (fun _ => .ask (.inl (.inl (.inr ((k 1, 0), 0)))) .ret) (.ask (.inr (true, 0)) fun _ => .ret True)⟩,
      ?c, fun h => absurd (h.2 fun _ => (0 : PK)).2.1 (by simp), (playing.1 ..).1 _ _ ?c (fun _ => id) fun _ => id,
      fun k => Normal.Rows.calls_shadow (w := (!Sum.elim Sum.isLeft all ·)) (q := 1) (d := 1)
        (by exact ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, le_rfl, le_rfl, le_rfl, fun _ => trivial⟩) (fun _ h => by simpa using h) _⟩
    refine ⟨?_, fun k => ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, le_rfl, le_rfl, le_rfl, fun _ => trivial⟩⟩
    rw [Quantum.mass, Finset.sum_eq_single 0 (fun b _ h => by simp [Pi.single_eq_of_ne h]) (by simp)]; simp
theorem computes : Computes := fun _ _ _ _ _ => rfl
theorem counts : Counts := by
  have r {x a : ℝ} (ha : 0 ≤ a) (h : x ≤ a ^ 2) : √x ≤ a := Real.sqrt_le_iff.2 ⟨ha, h⟩
  have w {q d c : ℝ} (a : q * d ≤ (2 ^ 48 + 1) ^ 2) (b : c ≤ (2 ^ 33) ^ 2) : work q d c ≤ 2 ^ 100 :=
    (pow_le_pow_left₀ (by positivity) (add_le_add (r (by positivity) b) (mul_le_mul_of_nonneg_left (r (by positivity) a) zero_le_two)) 2).trans (by norm_num)
  refine ⟨⟨by norm_num, w (by norm_num) (by norm_num), w (by norm_num) (by norm_num)⟩, le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (add_le_add (r (a := 2 ^ 33) (by positivity) (by norm_num)) (mul_le_mul_of_nonneg_left (r (a := 2 ^ 33) (by positivity) (by norm_num)) zero_le_two)) 2) (by positivity)) (by norm_num)⟩
section
variable {q d h n m : ℕ} (w : Within q d h n m)
include w
theorem Within.work {c : ℝ} (hc : c ≤ h + 2 * n + 1) : work q d c ≤ 2 ^ 100 :=
  le_trans (by unfold Core.work; push_cast; gcongr; linarith [m.cast_nonneg (α := ℝ)]) w.2.2
theorem Within.few : (n : ℝ) ≤ 2 ^ 64 := by exact_mod_cast (n.le_add_right m).trans w.1
theorem Within.level {Z : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {μ : PMF Cipher.Dg} {S M law A B₀ B ε u} (hu : u ≤ h + 2 * n + 2 * m)
    (l : Many.Lands (In := Input) ν m μ (S := S) M law A B₀ B ε q d h u n)
    (e : ε (Core.work q d h) n (Core.work q d (h + n + 1)) ≤ 1 / 2 ^ 14 + 1 / 2 ^ 15) :
    Level ν m (M.delta (Normal.world (rom (.random (AsconVrf.law direct Input)) ν) _ μ) law A) B := by
  have hu : (u : ℝ) ≤ h + 2 * n + 2 * m := by exact_mod_cast hu
  have hm := (m.le_add_left n).trans w.1
  have k := (keyErrs m hm).2
  have hm : (m : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hm
  have t : (1 : ℝ) / 2 ^ 320 ≤ 1 / 2 ^ 64 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by omega))
  have s := root 78 (x := Core.work q d h / 2 ^ 320) ((div_le_div₀ (by positivity) (w.work (by linarith [n.cast_nonneg (α := ℝ)])) (by positivity)
    (pow_le_pow_right₀ one_le_two (by omega : 256 ≤ 320))).trans (by norm_num))
  obtain ⟨-, a, b, -, -, c⟩ := l
  generalize √(Core.work q d h / 2 ^ 320) = x at s a
  generalize (1 : ℝ) / 2 ^ 320 = y at k t
  refine ⟨b ▸ a.trans (by linarith), (c (2 ^ 100) w.1 w.2.1 (le_trans ?_ w.2.2) (by norm_num)).trans ?_⟩
  · unfold Core.work; push_cast; gcongr (√?_ + _) ^ 2; linarith
  · have : √(8.19 * (2 : ℝ) ^ 100 / 2 ^ 128) ≤ 3 / 2 ^ 14 := Real.sqrt_le_iff.2 ⟨by positivity, by norm_num⟩
    norm_num at this ⊢; linarith
end
theorem digestsAt : DigestsAt := eachSet fun Γ b v => by
  intro L D m μ A q d h n hA w
  have s := leanSizes L (Fintype.card_fin _) v.trees v.turns (Real.card_bits 256)
  have n0 := n.cast_nonneg (α := ℝ)
  refine w.level (by omega) ((Main.digests In Γ 136 (sizesAt b) (.keyed () 0) .hashed v.exact (finite_at ..) trivial rfl (by omega) 128 m _ μ q d h n).1 A hA) ?_
  refine salted_le card_bits s.1 s.2 (le_of_eq (congrArg (1 / ·) card_bits)) (stuck_nonneg _) (v.stuck (sizesAt b) rfl rfl rfl ..) (sq_nonneg _)
    (w.work (c := h) (by linarith)) n0 w.few ?_
  show 0 + _ / (Fintype.card (Bits (Fin 256)) : ℝ) ≤ _
  rw [card_bits, zero_add]
  exact (square_le (sq_nonneg _) (w.work (by linarith))).trans (by norm_num)
theorem runsAt : RunsAt := eachSet fun Γ b v => ⟨finite_st, finite_record Γ, by
  intro _ _ L D m μ A q d h n hA w
  have n0 := n.cast_nonneg (α := ℝ)
  refine w.level (by omega) ((Main.runs In Γ 136 (longAt Γ b) (.keyed () 0) (.direct (.refl _)) v.exact (finite_at ..) trivial rfl (.refl _) m _ μ q d h n).1 A hA) ?_
  exact running_le v.trees card_bits (stuck_nonneg _) (v.stuck (longAt Γ b) rfl rfl rfl ..) (sq_nonneg _) (w.work (c := h) (by linarith)) w.few⟩
theorem namedAt : NamedAt := eachSet fun Γ b v => by
  intro z N X m μ A q d h n hA w
  have s := leanSizes (lean Input Γ 136 z .fresh 0) (Fintype.card_fin _) v.trees v.turns (Real.card_bits 256)
  have n0 := n.cast_nonneg (α := ℝ)
  refine w.level le_rfl ((Main.named In Γ 136 z .fresh trivial).2 rfl v.exact (finite_at Γ z .fresh .hashed) rfl (by omega) 128 m μ A q d h n hA) ?_
  refine salted_le card_bits s.1 s.2 (by positivity) (stuck_nonneg _) (v.stuck z rfl rfl rfl ..) (sq_nonneg _)
    (w.work (c := h) (by linarith)) n0 w.few ?_
  show _ / (Fintype.card (Bits (Fin 256)) : ℝ) + _ / (Fintype.card (Bits (Fin 256)) : ℝ) ≤ _
  have := square_le (W := work q d (h + n + 1)) (sq_nonneg _) (w.work (c := h + n + 1) (by linarith))
  have f : (n : ℝ) ^ 2 ≤ (2 ^ 64) ^ 2 := pow_le_pow_left₀ n0 w.few 2
  rw [card_bits]; norm_num at this f ⊢; linarith
theorem derivedAt : DerivedAt := eachSet fun Γ b v => by
  intro z N E m A q d h n hA hn hm h₁ h₂ h₃
  have m' : (m : ℝ) ≤ 2 ^ 28 := by exact_mod_cast hm
  have W0 : 0 ≤ work q (max d (n + 2 : ℕ)) (h + n + m + 1 : ℕ) := sq_nonneg _
  refine ⟨(Main.derived Input Γ 136 z () m A q d h n hA hn (2 ^ 256) v.exact (finite_at Γ z _ .hashed) (by positivity) card_bits.ge card_bits.ge).2.2.trans ?_,
    (Main.derivedIdeal Input Γ 136 z () m A q d h n hA hn (by omega) (by nlinarith [d.cast_nonneg (α := ℝ)])).2 _
      ((v.stuck z rfl rfl rfl ..).trans (by norm_num)) ?_ h₂ h₃⟩
  · have k := (keyErrs m (by omega)).2
    have t : (1 : ℝ) / 2 ^ 320 ≤ 1 / 2 ^ 128 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by omega))
    have : 0 ≤ (m.choose 2 : ℝ) / 2 ^ 448 := by positivity
    unfold keyErr at k
    generalize (1 : ℝ) / 2 ^ 320 = y at k t; generalize (m.choose 2 : ℝ) / 2 ^ 448 = x at k this
    rw [add_assoc]; exact add_le_add le_rfl (by linarith)
  · rw [Real.card_bits, show 284 = 28 + 256 from rfl, pow_add]; exact Nat.mul_le_mul_right _ hm
end Vrf.Symmetric.ManyQuantum.Witness
