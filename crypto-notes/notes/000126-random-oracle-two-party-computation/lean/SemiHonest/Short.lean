import Shared.Cryptography.Asymptotics
import Shared.LinearAlgebra.Growth
import SemiHonest.Background.Diagonal
import SemiHonest.Interactive.Basic
import SemiHonest.Background.Relabel
import SemiHonest.Short.Parameters
import SemiHonest.Short.Translation

/-!
# The oracle never helps on short inputs (Section 9)

The parties imitate the given protocol message by message, and each sender makes up the answers that are about to become public.

1. `Phase/` has Eve's rules, and shows that one learning phase loses little weight and learns little about the receiver.
2. `Stumble` and `Reading` show that the points which she defers do no harm, and `Good` adds up the losses (`good_ge`).
3. `Imitation` compares the imitation with the real execution (`Suit.close`).
4. Either party could have run Eve, so the imitation of a secure protocol is secure. That is the step in this file. It works as well
   for simulators that answer queries one by one.
-/

namespace SemiHonest
open Classical Cryptography Shared Filter

theorem imitation : Imitation := by
  refine ⟨101 ^ 17, fun X Y OA OB _ _ _ _ P k w L ε hk hw few narrow hX hY pos le => ?_⟩
  have hL : 1 ≤ L := Nat.card_pos.trans_le hX
  have : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  have : Nonempty P.Message := ⟨(P.alice.say (Classical.arbitrary X) P.alice.tape.nonempty.some []).run fun _ _ => false⟩
  have := Fintype.ofFinite P.Bit
  have := Fintype.ofFinite P.Tapes
  have := Fintype.ofFinite P.Message
  -- Put the protocol in normal form, and choose Eve's thresholds to suit it.
  have nameA : X ↪ Fin L := (Finite.equivFin X).toEmbedding.trans (Fin.castLEEmb hX)
  have nameB : Y ↪ Fin L := (Finite.equivFin Y).toEmbedding.trans (Fin.castLEEmb hY)
  obtain ⟨inA, eA⟩ := nameA.injective.hasLeftInverse
  obtain ⟨inB, eB⟩ := nameB.injective.hasLeftInverse
  obtain ⟨c, γ, phase, rounds, q_small, long, error, steps⟩ := Short.exists_params (Nat.mul_pos hk hw) P.messages_pos hL pos le
  have suit : (P.normalForm inA inB c).Suit P.messages (k * w) γ :=
    ⟨P.normalForm_queriesAtMost inA inB c few narrow, by rwa [Fintype.card_fin], rounds, q_small, long⟩
  -- Eve asks one query in each step of each phase.
  have budget : P.messages * c.steps * 1 ≤ ⌊(101 ^ 17 : ℕ) * (k * w * P.messages * L / ε) ^ 21⌋₊ := by
    have one : 1 ≤ k * w * P.messages * L / ε := by
      grw [one_le_div pos, le]
      exact_mod_cast Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hk hw) P.messages_pos) hL
    rw [mul_one]
    refine Nat.le_floor (steps.trans ?_)
    rw [mul_pow, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]
    grw [pow_le_pow_right₀ one (by omega : 17 ≤ 21)]
  have cheap (t) := ((P.normalForm inA inB c).cheap_eve t).comp (c := 1) (C := fun H : P.Oracle => H.uncurry)
    fun z => (HasQueries.query z.1).map fun answer : Word P.width => answer z.2
  choose eve asks runs using cheap
  replace runs : ∀ t (H : P.Oracle), (P.normalForm inA inB c).eve H.uncurry t = (eve t).map (·.run H) := runs
  refine ⟨P.imitator inA inB c nameA nameB, Prod.fst, eve, Protocol.noOracle_ofRules .., rfl,
    fun t len E mem => ⟨(asks t E mem).mono (by rw [len]; exact budget), fun H => ?_⟩, fun x y => ?_⟩
  · refine (P.normalForm inA inB c).messages_of_mem_eve (H := H.uncurry) ?_
    rw [runs]
    exact Law.mem_support_map.2 ⟨E, mem, rfl⟩
  · -- The imitation is close to what she overhears.
    have close := ((suit.close (cond · (nameB y) (nameA x))).map fun o => (o.1, P.views inA inB o.1 o.2.1 o.2.2)).mono
      (by rwa [Fintype.card_fin] : _ ≤ ε)
    rw [P.overheard_normalForm, ← P.execute_imitator] at close
    simp only [Bool.cond_false, Bool.cond_true, eA x, eB y, runs] at close
    exact close

/-- Corollary 9.3, for simulators that may answer queries one by one. -/
theorem Interactive.secure_imitation : ∃ C : ℕ, ∀ (X Y OA OB : Type) [Finite X] [Finite Y] [Nonempty X] [Nonempty Y]
    (P : Protocol X Y OA OB) (k w L : ℕ) (ε : ℝ), 1 ≤ k → 1 ≤ w → P.QueriesAtMost k → P.width ≤ w → Nat.card X ≤ L → Nat.card Y ≤ L →
    0 < ε → ε ≤ 1 → ∀ (F : Task X Y OA OB) (δ : ℝ), Interactive.Secure P F ⌊C * (k * w * P.messages * L / ε) ^ 21⌋₊ δ →
      ∃ Q : Protocol X Y OA OB, Q.NoOracle ∧ Q.messages = P.messages ∧ Q.Secure F 0 (δ + ε) := by
  obtain ⟨C, imitation⟩ := imitation
  refine ⟨C, fun X Y OA OB _ _ _ _ P k w L ε hk hw few narrow hX hY pos le F δ ⟨σ, G, simA, simB, secure⟩ => ?_⟩
  obtain ⟨Q, _, eve, no, messages, asks, close⟩ := imitation X Y OA OB P k w L ε hk hw few narrow hX hY pos le
  generalize ⌊C * (k * w * P.messages * L / ε) ^ 21⌋₊ = T at asks secure
  -- The new simulators run the old ones, and then run Eve on the result.
  let listen (t : List P.Message) := if t.length = P.messages then eve t else .pure (.ret [])
  have cheap (t) : ∀ E ∈ (listen t).support, E.AtMost T := by
    by_cases len : t.length = P.messages
    · exact fun E mem => (asks t len E (by simpa only [listen, ite_eq_left len] using mem)).1
    · simp [listen, len, QueryAlg.AtMost]
  let Q' := relabel Q (fun _ => P.alice.outputOf) fun _ => P.bob.outputOf
  have real (x y) : Close ε ((Q'.execute x y).map fun e => (e.transcript, e.outputs))
      ((P.execute x y).bind fun e => (listen e.transcript).map fun E => (E.run e.oracle, e.outputs)) := by
    have := ((close x y).map fun o => (o.1, P.alice.outputOf o.2.1, P.bob.outputOf o.2.2)).symm
    refine (congrArg₂ (Close ε) ?_ ?_).mp this
    · simp only [Q', execute_relabel]; rfl
    · simp [Protocol.execute, listen, Party.outputOf_view]; rfl
  -- A distinguisher can run Eve too.
  have ideal {V : Type} (transcript : V → List P.Message) {μ : Law (P.Oracle × V × OA × OB)} {ν : Law (σ × V × OA × OB)}
      (h : LookAlike T δ μ G ν) :
      Close δ (μ.bind fun e => (listen (transcript e.2.1)).map fun E => (E.run e.1, e.2.2))
        (ν.bind fun e => ((listen (transcript e.2.1)).bind (play G · e.1)).map fun t => (t, e.2.2)) := fun E => by
    have := h.coins (A := fun a => (listen (transcript a.1)).map (QueryAlg.map fun t => decide (E (t, a.2)))) fun a d mem => by
      obtain ⟨d', mem', rfl⟩ := Law.mem_support_map.1 mem
      exact (cheap _ d' mem').map _
    simpa [Law.pr_map, Law.pr_bind, play_map] using this
  rw [add_comm]
  exact ⟨Q', no, messages, Protocol.NoOracle.secure_of_transcript (P := Q') no
    (fun x o => (simA x o).bind fun s => (listen s.2.transcript).bind (play G · s.1))
    (fun y o => (simB y o).bind fun s => (listen s.2.transcript).bind (play G · s.1))
    (fun x y => (real x y).trans (ideal Party.View.transcript (secure x y).1))
    fun x y => (real x y).trans (ideal Party.View.transcript (secure x y).2)⟩

theorem secure_imitation : SecureImitation :=
  let ⟨C, h⟩ := Interactive.secure_imitation
  ⟨C, fun X Y OA OB _ _ _ _ P k w L ε hk hw few narrow hX hY pos le F δ secure =>
    h X Y OA OB P k w L ε hk hw few narrow hX hY pos le F δ (.of_secure secure)⟩

/-- Theorem 9.1, for simulators that may answer queries one by one. -/
theorem Interactive.short_inputs {X Y OA OB : ℕ → Type} {F : ∀ κ, Task (X κ) (Y κ) (OA κ) (OB κ)} (hX : Short X) (hY : Short Y)
    {P : ∀ κ, Protocol (X κ) (Y κ) (OA κ) (OB κ)} (cost : PolynomialCost P)
    (secure : ∀ T, PolyBounded T → ∃ δ, Negligible δ ∧ ∀ κ, Interactive.Secure (P κ) (F κ) (T κ) (δ κ)) :
    ∃ (Q : ∀ κ, Protocol (X κ) (Y κ) (OA κ) (OB κ)) (δ : ℕ → ℝ), Negligible δ ∧
      ∀ κ, (Q κ).NoOracle ∧ (Q κ).messages = (P κ).messages ∧ (Q κ).Secure (F κ) 0 (δ κ) := by
  obtain ⟨finiteX, shortX⟩ := hX
  obtain ⟨finiteY, shortY⟩ := hY
  obtain ⟨messages, width, k, hk, few⟩ := cost
  obtain ⟨C, imitate⟩ := Interactive.secure_imitation
  let Achieves (κ : ℕ) (δ : ℝ) := ∃ Q : Protocol (X κ) (Y κ) (OA κ) (OB κ),
    Q.NoOracle ∧ Q.messages = (P κ).messages ∧ Q.Secure (F κ) 0 δ
  -- An error `1 / N` in the imitation calls for security against only polynomially many queries.
  have within {N : ℕ → ℕ} (hN : PolyBounded N) : ∃ δ, Negligible δ ∧ ∀ κ, ∀ δ' ≥ δ κ + 1 / (N κ + 1), Achieves κ δ' := by
    obtain ⟨δ, small, secure⟩ := secure (fun κ =>
      C * ((k κ + 1) * ((P κ).width + 1) * (P κ).messages * (Nat.card (X κ) + Nat.card (Y κ)) * (N κ + 1)) ^ 21) (by fun_prop)
    refine ⟨δ, small, fun κ δ' le => ?_⟩
    obtain ⟨_, _⟩ := finiteX κ
    obtain ⟨_, _⟩ := finiteY κ
    obtain ⟨Q, no, same, secure⟩ := imitate _ _ _ _ (P κ) (k κ + 1) ((P κ).width + 1) (Nat.card (X κ) + Nat.card (Y κ))
      (1 / (N κ + 1)) (by omega) (by omega) ((few κ).mono (by omega)) (by omega) (by omega) (by omega) (by positivity)
      ((div_le_one (by positivity)).2 (by simp)) (F κ) (δ κ)
      ((secure κ).mono (Nat.floor_le_of_le (by simp)) le_rfl)
    exact ⟨Q, no, same, secure.mono le_rfl le⟩
  obtain ⟨δ, small, achieves⟩ : ∃ δ, Negligible δ ∧ ∀ κ, Achieves κ (δ κ) := by
    refine exists_negligible (fun κ => ?_) fun c => ?_
    · obtain ⟨δ, -, h⟩ := within (.const 0)
      exact ⟨_, abs_nonneg _, h κ _ (le_abs_self _)⟩
    · obtain ⟨δ, small, h⟩ := within (PolyBounded.id.pow (c + 2))
      filter_upwards [small.abs_le_inv_pow (c + 2), eventually_ge_atTop 2] with κ small large
      have two : (2 : ℝ) ≤ κ := by exact_mod_cast large
      refine h κ _ ?_
      calc δ κ + 1 / ((κ ^ (c + 2) : ℕ) + 1) ≤ 1 / κ ^ (c + 2) + 1 / κ ^ (c + 2) := by
            gcongr
            exacts [le_of_abs_le small, by simp]
        _ = 2 / κ ^ (c + 2) := by ring
        _ ≤ κ / κ ^ (c + 2) := by gcongr
        _ = 1 / κ ^ (c + 1) := by field
  choose Q h using achieves
  exact ⟨Q, δ, small, h⟩

theorem short_inputs : ShortInputs := fun _ _ _ _ _ hX hY _ performs =>
  Interactive.short_inputs hX hY performs.1 fun T hT => (performs.2 T hT).imp fun _ h => ⟨h.1, fun κ => .of_secure (h.2 κ)⟩

theorem never_if_short : NeverIfShort := by
  rintro X Y OA OB F hX hY ⟨P, performs⟩
  obtain ⟨Q, δ, small, h⟩ := short_inputs X Y OA OB F hX hY P performs
  exact ⟨Q, δ, performs.1.1.mono fun κ => (h κ).2.1.le, small, fun κ => ⟨(h κ).1, (h κ).2.2⟩⟩

end SemiHonest
