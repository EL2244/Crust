import PlantedXor.ChosenCiphertexts.Circuits
import PlantedXor.Definitions

/-! # The two tests run in polynomial time when the attacker does -/

noncomputable section
namespace PlantedXor
open Complexity Cryptography Filter Shared

section
variable {X Y : Type} {c n : ℕ} (M : OracleAlgorithm X (List F2) (Option (List F2)) Y)

/-- The ciphertexts about which an oracle algorithm asks. -/
def questions (dec : Str c → Option (Str n)) (x : X) : List (Str c) :=
  (List.range (M.rounds x)).map fun i => readStr c (M.query x (M.answers (onLists dec) x i))

theorem asks_questions : Asks (fun (dec : Str c → Option (Str n)) x => M.run (onLists dec) x) (questions M) := by
  intro dec dec' x agree
  have same : ∀ k ≤ M.rounds x, M.answers (onLists dec') x k = M.answers (onLists dec) x k := by
    intro k le
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [OracleAlgorithm.answers, OracleAlgorithm.answers, ih (by omega), onLists, onLists,
        agree _ (List.mem_map.2 ⟨k, List.mem_range.2 le, rfl⟩)]
  exact congrArg (M.output x) (same _ le_rfl)

end

section
variable {α X Y : Type} [Coded X] [Coded Y] {e : α → Tree} {c n k : α → ℕ}
  {M : OracleAlgorithm X (List F2) (Option (List F2)) Y} {dec : ∀ a, Str (c a) → Option (Str (n a))} {x : α → X}

theorem ptime_answers (h : M.IsPolyTime) (hc : PTime e c) (hn : PTime e n)
    (hdec : PTime (ext e fun a => Str (c a)) fun p => dec p.1 p.2) (hx : PTime e x) (hk : PTime e k) :
    PTime e fun a => M.answers (onLists (dec a)) (x a) (k a) := by
  have answer : PTime (ext e fun a => Str (c a)) fun p => (dec p.1 p.2).map fun m => List.ofFn m := by ptime
  have query : PTime (ext e fun _ => X × List (Option (List F2))) fun p => M.query p.2.1 p.2.2 := h.query.onVar e
  obtain ⟨b, hb, short⟩ := PBound.exists_forall_le answer.size (by ptime)
  have small (a : α) (i : ℕ) : (enc (M.answers (onLists (dec a)) (x a) i)).size ≤ i * (b a + 1) + 1 := by
    induction i with
    | zero => exact Nat.le_add_left _ _
    | succ i ih =>
      have append := size_enc_append (M.answers (onLists (dec a)) (x a) i)
        [onLists (dec a) (M.query (x a) (M.answers (onLists (dec a)) (x a) i))]
      have last : (enc (onLists (dec a) (M.query (x a) (M.answers (onLists (dec a)) (x a) i)))).size ≤ b a := short ⟨a, _⟩
      have nil : (enc ([] : List (Option (List F2)))).size = 1 := rfl
      rw [size_enc_cons] at append
      rw [OracleAlgorithm.answers, Nat.succ_mul]
      omega
  exact PTime.recurrence_of_small (σ := fun a => M.answers (onLists (dec a)) (x a))
    (f := fun a _ l => l ++ [onLists (dec a) (M.query (x a) l)]) (fun _ _ _ => rfl) hk .nil (hf := by polytime)
    (hb := (hk.pbound.mul (hb.add (.const 1))).add (.const 1))
    fun a i le => (small a i).trans (Nat.succ_le_succ (Nat.mul_le_mul_right _ le))

/-- With an efficient oracle, the output and the questions are computed in polynomial time. -/
theorem ptime_stage (h : M.IsPolyTime) (hx : PTime e x) (dec : ∀ a, Str (c a) → Option (Str (n a))) (hc : PTime e c)
    (hn : PTime e n) (hdec : PTime (ext e fun a => Str (c a)) fun p => dec p.1 p.2) :
    (PTime e fun a => M.run (onLists (dec a)) (x a)) ∧ PTime e fun a => questions M (dec a) (x a) := by
  have rounds : PTime e fun a => M.rounds (x a) := h.rounds.call hx
  refine ⟨h.output.call (hx.pair (ptime_answers (dec := dec) h hc hn hdec hx rounds)), ?_⟩
  have query : PTime (ext e fun _ => ℕ) fun p => M.query (x p.1) (M.answers (onLists (dec p.1)) (x p.1) p.2) :=
    h.query.call (hx.weaken.pair (ptime_answers (dec := fun p : Σ _ : α, ℕ => dec p.1) h hc.weaken hn.weaken (by ptime)
      hx.weaken .var))
  unfold questions readStr
  ptime

end

/-- **Security against algorithms without advice.** -/
theorem uniformlyCCA_of_simulates {V : ℕ → Type} [∀ n, Coded (V n)] {p s c : ℕ → ℕ}
    {S : ∀ n, Player (V n) (Str (p n)) (Str n) (Str (c n))} {E : ∀ n, Encryption (Str (p n)) (Str (s n)) (Str n) (Str (c n))}
    {real ideal : ∀ n, Law (V n)} (h : ∀ n, (S n).Simulates (E n) (real n) (ideal n) (1 / 2 ^ n))
    (hS : Player.IsEfficient S) (hV : Bounded enc V) (alike : UniformlyIndistinguishable real ideal) : UniformlyCCA E := by
  intro coins first second hcoins hfirst hsecond
  have hcoins := hcoins.ptime
  obtain ⟨keyLength, length, hkey, hdecrypt, hchallenge, hauthentic⟩ := hS
  let A (n : ℕ) (ρ : Str (coins n)) : Attacker (Str (p n)) (Str n) (Str (c n)) (List F2) :=
    { choose dec pk := (first.run (onLists dec) (n, List.ofFn pk, List.ofFn ρ)).map (fun m b => readStr n (m b)) id
      guess dec x := second.run (onLists dec) (x.1, List.ofFn x.2)
      early dec pk := questions first dec (n, List.ofFn pk, List.ofFn ρ)
      late dec x := questions second dec (x.1, List.ofFn x.2)
      asks_early dec dec' _ agree := congrArg _ (asks_questions first dec dec' _ agree)
      asks_late dec dec' _ agree := asks_questions second dec dec' _ agree }
  -- Everything is computed from `n`, the view, the coins and the challenge bit.
  obtain ⟨output, alarm, Q, hQ, few⟩ :
      (PTime (ext enc fun n => V n × Str (coins n) × F2) fun x => (S x.1).output (A x.1 x.2.2.1) x.2.2.2 x.2.1) ∧
      (PTime (ext enc fun n => V n × Str (coins n) × F2) fun x => (S x.1).alarm (A x.1 x.2.2.1) x.2.2.2 x.2.1) ∧
      ∃ Q, PolyBounded Q ∧ ∀ n ρ, (S n).AtMost (A n ρ) (Q n) := by
    have start : PTime (ext enc fun n => V n × Str (coins n) × F2)
      fun x => (x.1, List.ofFn ((S x.1).publicKey x.2.1), List.ofFn x.2.2.1) := by ptime
    obtain ⟨chosen, early⟩ :=
      ptime_stage hfirst start (fun x => (S x.1).decrypt x.2.1) length.weaken PTime.self.weaken (by ptime)
    have input : PTime (ext enc fun n => V n × Str (coins n) × F2)
        fun x => (S x.1).secondInput (A x.1 x.2.2.1) x.2.2.2 x.2.1 := by
      simp only [Player.secondInput, A, Prod.map_fst, Prod.map_snd, id]
      unfold readStr
      ptime
    have challenge := PTime.ofFn (f := fun x : Σ n, V n × Str (coins n) × F2 =>
      ((S x.1).secondInput (A x.1 x.2.2.1) x.2.2.2 x.2.1).2) length.weaken input.snd.unlam
    obtain ⟨guessed, late⟩ := ptime_stage hsecond (input.fst.pair challenge)
      (fun x => (S x.1).decrypt x.2.1) length.weaken PTime.self.weaken (by ptime)
    have forgery : PTime (ext enc fun n => V n × Str (c n) × List (Str (c n)) × List (Str (c n)))
      fun x => (S x.1).forgery x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := by polytime
    obtain ⟨Q, hQ, few⟩ := (early.length.pbound.add late.length.pbound).exists_forall_le (by ptime)
    have view : PTime (ext enc fun n => V n × Str (coins n) × F2) fun x => x.2.1 := PTime.var.fst
    have alarm := PTime.substAlong (f := fun n (y : V n × Str (c n) × List (Str (c n)) × List (Str (c n))) =>
      (S n).forgery y.1 y.2.1 y.2.2.1 y.2.2.2) forgery Sigma.fst ptree_ext (view.pair (input.snd.pair (early.pair late)))
    exact ⟨guessed, alarm, Q, polyBounded_of_pbound hQ,
      fun n ρ b v => ⟨le_of_add_le_left (few ⟨n, v, ρ, b⟩), le_of_add_le_right (few ⟨n, v, ρ, b⟩)⟩⟩
  exact negligible_of_simulates h (fun n => unif (Str (coins n))) A hQ few (fun b => alike _ (ppt_iff.2 (by ptime)))
    fun b => alike _ (ppt_iff.2 (by ptime))

end PlantedXor
