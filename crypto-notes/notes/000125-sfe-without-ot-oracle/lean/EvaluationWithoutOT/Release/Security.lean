import EvaluationWithoutOT.Release.Protocol
import EvaluationWithoutOT.Release.Privacy
import EvaluationWithoutOT.OneOracle.Distinguishing

/-!
# The protocol is efficient, correct and private (Section 7.2)

The curious party does not find the honest party's secret key, so all that it can use is their one session, in its own
role. There `exchange_private` applies.
-/

noncomputable section
namespace EvaluationWithoutOT.Release
open Complexity Shared Filter
open Cryptography (QueryAlg)

variable {Z : Type} {S : ℕ → Service Word Request (Reply Z)} {κ : ℕ} (input : Party → BitString → ℕ) {value : Z → ℕ}

/-- A party makes two queries for each message. -/
theorem runs {E : ℕ → Release Z} (hB : PolyBounded fun κ => (E κ).B) (hn : PolyBounded fun κ => (E κ).n)
    (bounded : ∃ c, ∀ z, value z ≤ c) :
    (sessionsOracle fun κ => (E κ).service).Runs Set.univ fun κ => (E κ).protocol κ input value := by
  obtain ⟨c, hc⟩ := bounded
  obtain ⟨b, hb, large⟩ : ∃ b, PolyBounded b ∧ ∀ κ, b κ = 9 * ((E κ).B * (E κ).n + (E κ).B + (E κ).n + κ + (c + 1)) :=
    ⟨_, by fun_prop, fun _ => rfl⟩
  refine ⟨b, hb, fun κ => ?_⟩
  have large := large κ
  have two (p v r) :
      ((E κ).call κ p v r).AsksWithin (Set.univ ∩ (sessionsOracle fun κ => (E κ).service).cheap (b κ)) (b κ) := by
    refine QueryAlg.AsksWithin.mono (m := 2) ?_ subset_rfl (by omega)
    exact ⟨⟨trivial, show κ ≤ b κ by omega⟩, fun _ =>
      ⟨⟨trivial, show κ + 0 ≤ b κ by omega⟩, fun _ => QueryAlg.asksWithin_ret _⟩⟩
  refine ⟨⟨show 2 * (E κ).n + 3 ≤ _ by omega, by simp only [protocol, width]; omega, fun _ _ => (two ..).map _,
    fun _ _ => (two ..).map _⟩, fun o p v => ⟨?_, ?_⟩⟩
  · simp only [protocol, QueryAlg.run_map, message, List.length_append, length_writeNumber, width]
    omega
  · have small (a : Reply Z) : outputOf value a ≤ c := by unfold outputOf; split; exacts [hc _, Nat.zero_le _]
    simp only [protocol, QueryAlg.run_map, codeLength_unary]
    exact le_trans (Nat.succ_le_succ (Nat.mul_le_mul_left 2 (small _))) (by omega)

/-- Both parties output the value of their tile. -/
theorem correct {E : Release Z} (offers : S κ = E.service) {O : Tables Word} (typical : Typical S O) {x y : BitString}
    (hx : input alice x < 2 ^ E.B) (hy : input bob y < 2 ^ E.B) :
    ((E.protocol κ input value).run (oracle S O)).outputs x y =
      .pure (value (E.tile (input alice x) (input bob y)), value (E.tile (input alice x) (input bob y))) := by
  rw [Protocol.outputs, Protocol.views, Law.map_map]
  refine (Law.map_congr _ fun r => ?_).trans (Law.map_const _ _)
  let sk (j : Role) := readNumber (E.B * E.n) (side r j)
  have valid (j : Role) : sk j < (S κ).keys := offers ▸ readNumber_lt ..
  have keyed : E.Keyed κ S O (side r) fun j => O (.gen ⟨κ, j, sk j⟩) :=
    ⟨offers, fun _ => rfl, fun j => offers ▸ typical.gen_lt ⟨κ, j, sk j⟩⟩
  -- There is no collision, so the two public keys lead to the session of the two secret keys.
  have found : sessionOf S O ⟨κ, fun j => O (.gen ⟨κ, j, sk j⟩)⟩ = some (session O κ sk) :=
    congrArg (Option.map _) ((typical.collisionFree κ).resolve_eq valid)
  have complete := E.complete_exchange (fun j => input j (side (x, y) j)) (session O κ sk)
  -- On the honest exchange `eval` returns the right tile, and that exchange is what the messages carry.
  have output (p : Party) (z : BitString) : ((E.protocol κ input value).run (oracle S O)).output p ⟨z, side r p,
      E.talk κ (fun j => O (.gen ⟨κ, j, sk j⟩)) (E.exchange (fun j => input j (side (x, y) j)) (session O κ sk))⟩ =
      value (E.tile (input alice x) (input bob y)) := by
    simp only [QueryProtocol.run, protocol, QueryAlg.run_map]
    rw [keyed.run_call _ _ fun e => by simpa [e] using complete.1, found, E.heard_talk κ _ complete.2]
    exact congrArg (outputOf value) (E.verdict_exchange (inp := fun j => input j (side (x, y) j))
      (E.lt_of_mem_support (offers ▸ typical.session_mem valid)) (Bool.rec hx hy))
  have messages := keyed.transcript input value (side (x, y))
  rw [found] at messages
  exact (congrArg (fun t => (((E.protocol κ input value).run (oracle S O)).output alice ⟨x, r.1, t⟩,
    ((E.protocol κ input value).run (oracle S O)).output bob ⟨y, r.2, t⟩)) messages).trans
      (congrArg₂ Prod.mk (output alice x) (output bob y))

/-! ## Privacy -/

/-- The tape of `p` and the two keys, drawn in another order. -/
theorem pr_tapes (n m : ℕ) (p : Party) (Φ : BitString → (Role → ℕ) → Prop) :
    (((randomString (m + n)).prod (randomString (m + n))).pr fun r => Φ (side r p) fun j => readNumber n (side r j)) =
      (randomString m).ex fun rest => (uniformBelow (2 ^ n)).ex fun own => (uniformBelow (2 ^ n)).pr fun other =>
        Φ (writeNumber n own ++ rest) fun j => if j = p then own else other := by
  refine Eq.trans (b := (randomString (m + n)).ex fun a => (randomString (m + n)).pr fun b =>
    Φ a fun j => if j = p then readNumber n a else readNumber n b) ?_ ?_
  · cases p
    case' false => rw [Law.pr_prod]
    case' true => rw [Law.pr_prod']
    all_goals exact Law.ex_congr _ fun a => Law.pr_congr _ fun b =>
      (congrArg (Φ a) (funext fun j => by cases j <;> rfl)).to_iff
  · rw [ex_randomString_split]
    refine Law.ex_congr _ fun rest => Law.ex_congr_support _ fun own valid => ?_
    rw [readNumber_writeNumber_append ((mem_support_uniformBelow (Nat.two_pow_pos n)).1 valid),
      ← randomString_map_readNumber (Nat.le_add_left n m), Law.pr_map]

variable {μ : Law (Tables Word)} {p : Party} {xy xy' : BitString × BitString}

/-- A party's view, from its tape, the public keys and the session. -/
def viewFrom (E : Release Z) (κ : ℕ) (p : Party) (xy : BitString × BitString) (rest : BitString) (pk : Role → ℕ)
    (own : ℕ) (s : Option (Word → ℕ)) : View :=
  ⟨side xy p, writeNumber (E.B * E.n) own ++ rest,
    E.talk κ pk (grow (E.nextEntry (fun j => input j (side xy j)) s) (2 * E.n + 2))⟩

/-- Once the unused part of the tape is fixed, a party's view has the form that `IsSource.accepts_le` asks for. -/
theorem pr_view_eq {E : Release Z} (offers : S κ = E.service)
    (range : ∀ O ∈ μ.support, ∀ k, O (.gen k) < (S k.κ).publicKeys k.κ)
    (A : View → QueryAlg (Query Request) (Answer (Reply Z)) Bool) :
    (μ.ex fun O => (((E.protocol κ input value).run (oracle S O)).viewOf p xy).pr fun v =>
        (A v).run (oracle S O) = true) =
      (randomString (E.width κ + E.B)).ex fun rest => accepts S μ κ p (viewFrom input E κ p xy rest) A := by
  unfold accepts
  rw [Law.ex_comm (randomString _) μ, offers]
  refine Law.ex_congr_support _ fun O hO => Eq.trans ?_ (pr_tapes (E.B * E.n) (E.width κ + E.B) p fun tape sk =>
    (A ⟨side xy p, tape, E.talk κ (fun j => O (.gen ⟨κ, j, sk j⟩)) (grow (E.nextEntry (fun j => input j (side xy j))
      (sessionOf S O ⟨κ, fun j => O (.gen ⟨κ, j, sk j⟩)⟩)) (2 * E.n + 2))⟩).run (oracle S O) = true)
  rw [Protocol.viewOf, Protocol.views, Law.pr_map, Law.pr_map]
  refine Law.pr_congr _ fun r => ?_
  have keyed : E.Keyed κ S O (side r) fun j => O (.gen ⟨κ, j, readNumber (E.B * E.n) (side r j)⟩) :=
    ⟨offers, fun _ => rfl, fun j => offers ▸ range O hO ⟨κ, j, _⟩⟩
  have messages := keyed.transcript input value (side xy)
  dsimp only at messages ⊢
  rw [← messages]
  cases p <;> rfl

/-- **Lemma 7.3.** Two pairs of inputs with the same tile, which agree in the input of `p`, give `p` views that look
alike. -/
theorem hard {E : ℕ → Release Z} {T : ℕ → ℕ} (hB : PolyBounded fun κ => (E κ).B) (hn : PolyBounded fun κ => (E κ).n)
    (bounded : ∃ c, ∀ z, value z ≤ c) (wide : ∀ κ, κ < 2 ^ (E κ).B)
    (long : ∀ᶠ κ in atTop, 0 < T κ ∧ T κ ^ 2 ≤ 2 ^ ((E κ).B * (E κ).n)) (own : side xy p = side xy' p)
    (tile : ∀ κ, (E κ).tile (input alice xy.1) (input bob xy.2) = (E κ).tile (input alice xy'.1) (input bob xy'.2)) :
    (distinguishing (fun κ => (E κ).protocol κ input value) p xy xy').HardUnderSources (fun κ => (E κ).service) T := by
  have fits (xy : BitString × BitString) : ∀ᶠ κ in atTop, ∀ j, input j (side xy j) < 2 ^ (E κ).B := by
    filter_upwards [eventually_ge_atTop (input alice xy.1), eventually_ge_atTop (input bob xy.2)] with κ h h'
    exact Bool.rec (h.trans_lt (wide κ)) (h'.trans_lt (wide κ))
  refine distinguishing_hard (runs input hB hn bounded) ⟨fun t => 5 * t + 4, by fun_prop, ?_⟩
  filter_upwards [long, fits xy, fits xy'] with κ long fit fit'
  refine ⟨long.1, fun t _ A few μ known source range => ?_⟩
  have real (xy) := pr_view_eq (S := fun κ => (E κ).service) (E := E κ) (κ := κ) (value := value) (p := p) (xy := xy)
    input rfl range A
  rw [real, real, ← Law.ex_const (randomString ((E κ).width κ + (E κ).B)) (_ / _),
    ← Law.ex_add]
  refine Law.ex_mono _ fun rest => (source.accepts_le (ε := t / 2 ^ ((E κ).B * (E κ).n))
    (v' := viewFrom input (E κ) κ p xy' rest) le_rfl (Nat.two_pow_pos _) p (by positivity)
    (fun _ _ => by simp only [viewFrom, own]; rfl) (fun pk key D hD => ?_) few).trans ?_
  · -- Within their one session, the curious party must guess all the tags.
    simp only [viewFrom, own]
    exact (E κ).exchange_private (j := p) fit fit' (congrArg (input p) own) (tile κ)
      (D := fun w => D ⟨side xy' p, writeNumber ((E κ).B * (E κ).n) key ++ rest, (E κ).talk κ pk w⟩) fun _ => hD _
  · -- Both that and finding the key take `T²` guesses.
    have keys : (((E κ).service.keys : ℕ) : ℝ) = 2 ^ ((E κ).B * (E κ).n) := by simp [service]
    rw [add_assoc, keys, ← add_div]
    refine add_le_add le_rfl
      (div_le_div₀ (by positivity) ?_ (pow_pos (Nat.cast_pos.2 long.1) 2) (by exact_mod_cast long.2))
    have : (0 : ℝ) ≤ t * known.card := by positivity
    push_cast
    linarith

end EvaluationWithoutOT.Release
