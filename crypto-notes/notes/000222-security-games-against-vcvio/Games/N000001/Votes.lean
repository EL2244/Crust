import Games.N000001.Delivery
import Common.Threshold.Proof.MldsaVotes
/-! The list of votes over ML-DSA-65, for any committee: the network of note 000001, with new runs for each message, makes a standard signer. -/
open Sylvanite Common Common.Threshold Common.Threshold.Witness Classical
namespace Games.N000001
variable {Q : Type} {R : Q → Type} {N : ℕ} {Γ : SigScheme Q R} (code : Ballot N → Bytes) (C : Finset (Fin N)) (h : Holding (VoteTypes N Γ)) (D : Finset (Fin N)) (i : Fin N)

/-- Party `i` coordinates the signers `D`, for the message number `n` in its run `2 n`. -/
noncomputable def votesRelay : Relay (votes (Γ := Γ) code fair) where
  Memory := ((Fin N → Γ.PK) × (Fin N → Option (Desk N Γ))) × ℕ
  start x := pure (x, 0)
  named _ := h
  session m x := (·, x.1, x.2 + 1) <$> helping code fair C ⟨h, D, m, i, 2 * x.2⟩ x.1

theorem votes_plain : (votesRelay code C h D i).Plain fun _ _ => False := by
  refine ⟨fun _ => trivial, fun m x => Asks.bind ?_ fun _ => trivial, fun m x => ?_⟩
  · have one {P : Move (votes (Γ := Γ) code fair) → Prop} {x} (h : P x) : Asks P (call (R := Move.Reply) x) := ⟨h, fun _ => trivial⟩
    refine (one ⟨trivial, by rintro _ _ _ ⟨⟩; simp [votesRelay]⟩).bind fun _ => Asks.bind ?_ fun _ => Asks.bind ?_ fun _ =>
      (one ⟨trivial, by rintro _ _ _ ⟨⟩; simp⟩).bind fun _ => trivial
    · generalize Finset.toList _ = l
      induction l with
      | nil => trivial
      | cons j l ih =>
        refine Asks.bind ((one ⟨rfl, by rintro _ _ _ ⟨⟩; simp⟩).bind fun y => ?_) fun _ => ih
        split
        exacts [(one ⟨trivial, by rintro _ _ _ ⟨⟩; simp⟩).bind fun _ => trivial, trivial]
    · generalize Finset.toList _ = l
      induction l with
      | nil => trivial
      | cons j l ih =>
        refine Asks.bind ?_ fun _ => ih
        unfold Witness.cast; split
        · refine (asks_oracle (fun _ => ⟨trivial, nofun⟩) _).bind fun s => ?_
          split
          exacts [(one ⟨trivial, by rintro _ _ _ ⟨⟩; simp⟩).bind fun _ => trivial, trivial]
        · trivial
  · have all {α β} {P : β → Prop} (p : Prog _ (Move.Reply (S := votes (Γ := Γ) code fair)) α) (k : α → Prog _ _ β) (h : ∀ a, Leaves P (k a)) : Leaves P (p >>= k) := by
      induction p with
      | ret a => exact h a
      | draw _ _ ih => exact ih
      | ask _ _ ih => exact ih
    simp only [votesRelay, helping, map_bind]
    exact all _ _ fun _ => all _ _ fun _ => all _ _ fun _ => all _ _ fun _ => ⟨id, rfl⟩

theorem votes_once (m) : (votesRelay code C h D i).once m = helping code fair C ⟨h, D, m, i, 0⟩ := by
  funext x; simp [Relay.once, votesRelay]

theorem votes_noDraw (hD : DetVerifier Γ) (pub k m s) : NoDraw ((votes (Γ := Γ) code fair).verify pub k m s) := by
  have all (n) (f : Fin n → Prog Q R Prop) (h : ∀ c, NoDraw (f c)) : NoDraw (each n f) := by
    induction n with
    | zero => trivial
    | succ n ih => exact noDraw_seq (h 0) fun _ => noDraw_seq (ih _ fun _ => h _) fun _ => trivial
  refine noDraw_seq (all _ _ fun c => ?_) fun _ => trivial
  cases s c
  exacts [trivial, hD ..]

theorem votes_single : Single (votes (Γ := Γ) code fair) := by
  have all {α β Q} {R : Q → Type} {P : β → Prop} (g : α → β) (h : ∀ a, P (g a)) (p : Prog Q R α) : Leaves P (g <$> p) := by
    induction p with
    | ret a => exact h a
    | draw _ _ ih => exact ih
    | ask _ _ ih => exact ih
  have notes (d : Desk N Γ) (n b σ) : .signature σ ∈ d.notes fair n b → d.notes fair n b = [.signature σ] := by
    unfold Desk.notes fair
    repeat' split
    all_goals simp
    rintro rfl; rfl
  intro i n x c d
  dsimp only
  repeat' split
  all_goals first | exact notes _ _ _ | exact all _ (fun _ => notes _ _ _) _ | exact all _ (by simp) _ | exact nofun

/-- If each algorithm of the members makes at most `c` calls, a signature takes at most `2 N + 2` steps and `c N` calls, and `c N` calls to check each step. -/
theorem votes_calls {c} (hc : Costs Γ c) (o m x) : ((votesRelay code C h D i).network.sign m x).Calls o (2 * N + 2 + c * N + c * N * (2 * N + 2)) := by
  have mono {Q α} {R : Q → Type} {w} {p : Comp Q R α} {n n'} (h : p.Cost w n) (le : n ≤ n') : p.Cost w n' := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
    exact bind_pure p ▸ cost_bind h fun _ => .pure _ _
  have session (o : Move (votes (Γ := Γ) code fair) → Bool) (e) (sign : ∀ sk m, (up ((Γ.sign sk m).via fun x => call (R := Move.Reply) (.oracle x))).Cost (fun x => (o x).toNat) e) (m x) :
      ((votesRelay code C h D i).session m x).Calls o (2 * N + 2 + e * N) := by
    have one (x) : (up (call (R := Move.Reply) x)).Cost (fun x => (o x).toNat) 1 := (calls_iff ..).1 ⟨Bool.toNat_le _, fun _ => trivial⟩
    have a (r l) : (up (carryAll code fair r l)).Cost (fun x => (o x).toNat) (2 * l.length) := by
      induction l with
      | nil => exact .pure _ _
      | cons j l ih =>
        refine mono (up_bind .. ▸ cost_bind (n := 1 + 1) (up_bind .. ▸ cost_bind (one _) fun y => ?_) fun _ => ih) (show 1 + 1 + 2 * l.length ≤ 2 * (l.length + 1) by omega)
        split
        exacts [up_map .. ▸ (cost_map ..).2 (one _), .pure _ _]
    have b (r st l) : (up (castAll code fair r st l)).Cost (fun x => (o x).toNat) ((e + 1) * l.length) := by
      induction l with
      | nil => exact .pure _ _
      | cons j l ih =>
        refine mono (up_bind .. ▸ cost_bind (n := e + 1) ?_ fun _ => ih) (by simp [mul_add]; omega)
        unfold Witness.cast; split
        · refine up_bind .. ▸ cost_bind (sign ..) fun s => ?_
          split
          exacts [up_map .. ▸ (cost_map ..).2 (one _), .pure _ _]
        · exact .pure _ _
    refine calls_map _ ((calls_iff ..).2 ?_)
    simp only [helping, up_bind]
    refine mono (cost_bind (one _) fun _ => cost_bind (a ..) fun _ => cost_bind (b ..) fun _ => cost_bind (one _) fun _ => .pure _ 0) ?_
    have := Finset.card_sdiff_add_card_inter D C
    have : D.card ≤ N := by simpa using D.card_le_univ
    simp only [Finset.length_toList]
    nlinarith [Nat.mul_le_mul_left e (show (D ∩ C).card ≤ N by omega)]
  refine (network_calls (votesRelay code C h D i) o (a := 0) (fun _ => trivial) (session o c fun _ _ => (calls_iff ..).1 (calls_oracle o (hc.2.1 ..)))
    (fun m x => (show 2 * N + 2 + 0 * N = 2 * N + 2 by omega) ▸ session _ 0 ?_ m x) fun pub k m s => ?_).2 m x
  swap
  · intro sk m
    generalize Γ.sign sk m = p
    induction p with
    | ret => exact .pure _ _
    | draw _ _ ih => exact .sample _ _ _ ih
    | ask x _ ih => exact cost_query.2 ⟨le_rfl, ih⟩
  · have all (n) (f : Fin n → Prog Q R Prop) (h : ∀ j, (up (f j)).Cost (fun _ => 1) c) : (up (each n f)).Cost (fun _ => 1) (c * n) := by
      induction n with
      | zero => exact .pure _ _
      | succ n ih =>
        simp only [each, up_bind]
        exact mono (cost_bind (h 0) fun _ => cost_bind (ih _ fun _ => h _) fun _ => .pure _ 0) (by simp [mul_add]; omega)
    refine (calls_iff ..).2 ?_
    erw [up_bind]
    refine cost_bind (m := 0) (all _ _ fun j => ?_) fun _ => .pure _ _
    cases s j
    exacts [.pure _ _, (calls_iff ..).1 (hc.2.2 ..)]

theorem votes_bear : Bears (voteModel (Γ := Γ) code fair) := (bears (S := votes code fair) fun c => c.T - 1).1

/-- Over ML-DSA-65 the network is honest, the first signature verifies but for the failures of the signers, and, if `code` is injective, a standard forger wins at most
the sum over honest parties of EUF-CMA of ML-DSA-65. -/
theorem votes_mldsa (full : Bool) (L : ℕ) (hL : L ≤ 2 ^ 64) (h : Holding (VoteTypes N (World.rom.mldsa full Stock.key L 55))) :
    let Z := (votesRelay code C h D i).network; let M := voteModel (Γ := World.rom.mldsa full Stock.key L 55) code fair
    Z.Honest ∧ (∀ m, Drivable C ⟨h, D, m, i, 0⟩ → 1 - D.card * (0.98 ^ L + 1 / 2 ^ 204 : ℝ) ≤ (law World.rom.env ((Z.scheme M C).first m) true).toReal) ∧
      (code.Injective → ∀ s₀ A, (law World.rom.env ((Z.scheme M C).euf A) true).toReal ≤
        ∑ j ∈ Finset.univ \ C, World.rom.euf65 full L (votesToEuf M C (Z.plays s₀ A) j)) := by
  intro Z M
  have : ∀ x, Countable (World.rom.R x) := fun _ => inferInstanceAs (Countable Out)
  refine ⟨(votes_plain ..).honest, fun m d => (votes_plain ..).signs M id (votes_single code) (votes_noDraw code fun _ _ _ _ _ _ _ => trivial) (fun _ => Common.unif Out) C m _ ?_, fun inj s₀ A => ?_⟩
  · rw [votes_once]
    exact (mldsa_votes_reach full L N code C _ hL d).1
  · have := ((mldsa_votes_meet full L).1 N code C).2.2 inj (Z.plays s₀ A)
    exact (committee_le (M := M) C (votes_plain code C h D i).honest (votes_bear code) _ 1 s₀ A _ (.tail _ (.head _))).trans this

end Games.N000001
