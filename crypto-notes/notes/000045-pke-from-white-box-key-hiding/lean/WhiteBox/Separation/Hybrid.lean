import WhiteBox.Separation.OneWay

/-!
# The helper cannot tell two obfuscations apart (Lemma 8.6, Step 2)

Fix the length `ν` of the circuits. Draw the nonce `u` of the challenge first, and then plant it in the oracle, at random
coins `r` and with a fresh pad and fresh tags. In the hybrid game nothing is planted, and every program with the nonce `u`
is rejected, except the challenge once it has been issued. The two games differ only where `r` or an unseen tag has to be
guessed. In the hybrid game the pad hides the circuit perfectly, and running the challenge shows only its function.
-/

noncomputable section
namespace WhiteBox.Separation
open Complexity Cryptography Filter Function

/-! ## The game -/

/-- Both circuits have length `ν`, and they are functionally equivalent. -/
def Equivalent (ν : ℕ) (Γ : Answers) (C : Bool → OracleCircuit) : Prop :=
  ∀ β, codeLength (C β) = ν ∧ (C β).run Γ = (C false).run Γ

/-- What an adversary has decided before it sees the challenge. For Step 3 we let it stake any amount between -1 and 1, and
let the amount depend on which pairs of circuits are equivalent. -/
structure Bet (K : ℕ) where
  circuit : Bool → OracleCircuit
  guess : BitString → Answers → Law Bool
  stake : ((Bool → OracleCircuit) → Prop) → ℝ
  insensitive : ∀ h, Insensitive (guess h) K
  bounded : ∀ equivalent, |stake equivalent| ≤ 1
  fair : ∀ equivalent, ¬equivalent circuit → stake equivalent = 0

/-- A correct guess wins 1, and a wrong one loses 1. -/
def reward (β β' : Bool) : ℝ := if β' = β then 1 else -1

@[simp] theorem abs_reward (β β' : Bool) : |reward β β'| = 1 := by unfold reward; split_ifs <;> simp

/-- The expected winnings, when the obfuscator uses the coins `r`. -/
def Bet.winnings {K : ℕ} (bet : Bet K) (ν : ℕ) (Γ : Answers) (r : BitString) : ℝ :=
  (unif Bool).ex fun β => (bet.guess (Γ (.obf (encode (bet.circuit β)) r)) Γ).ex fun β' =>
    bet.stake (Equivalent ν Γ) * reward β β'

theorem Bet.abs_winnings_le {K : ℕ} (bet : Bet K) (ν : ℕ) (Γ : Answers) (r : BitString) : |bet.winnings ν Γ r| ≤ 1 :=
  Law.abs_ex_le_const _ fun _ => Law.abs_ex_le_const _ fun _ => by simpa [abs_mul] using bet.bounded _

/-! ## The two triples -/

/-- An oracle `V`, and a nonce `u` that it never uses for circuits of length `ν`. -/
structure Unused (t ν : ℕ) where
  V : Values
  u : BitString
  length : u.length = 2 * t
  new : ¬∃ r, r.length = t ∧ V (.nonce ν r) = u

/-- The pad and the tags that belong to a nonce. -/
def BelongsTo (t ν : ℕ) (u : BitString) : Name → Prop
  | .pad t' ν' u' => t' = t ∧ ν' = ν ∧ u' = u
  | .tag t' u' e => t' = t ∧ e.length = ν ∧ u' = u
  | _ => False

open Classical in
/-- The oracle `V`, with the nonce `u` planted at the coins `r`, and with its pad and tags taken from `fresh`. -/
def plant (t ν : ℕ) (V : Values) (u r : BitString) (fresh : Values) : Values :=
  update (fun name => if BelongsTo t ν u name then fresh name else V name) (.nonce ν r) u

namespace Unused
variable {t ν K : ℕ} (x : Unused t ν) {r : BitString} {fresh : Values} {μ : Law Values}

/-- The triple of the real game. -/
def real (r : BitString) (fresh : Values) : Triple := triple (plant t ν x.V x.u r fresh)

/-- The triple of the hybrid game, before the challenge. -/
def hybrid : Triple
  | .dec h => if (unpack h).2.2.length = t ∧ (unpack h).2.1.length = ν ∧ (unpack h).1 = x.u then [] else triple x.V (.dec h)
  | s => triple x.V s

/-- The sites at which they can differ: obfuscations with the coins `r`, and programs with the nonce `u` and a correct
tag. -/
def Exposed (r : BitString) (fresh : Values) : Site → Prop
  | .f _ => False
  | .obf C r' => C.length = ν ∧ r' = r
  | .dec h => (unpack h).2.1.length = ν ∧ h = pack x.u (unpack h).2.1 (fresh (.tag t x.u (unpack h).2.1))

theorem real_eq_hybrid {s : Site} (hidden : ¬x.Exposed r fresh s) : x.real r fresh s = x.hybrid s := by
  rcases s with _ | ⟨C, r'⟩ | h
  · simp [real, hybrid, triple, plant, BelongsTo]
  · have other : Name.nonce C.length r' ≠ .nonce ν r := fun same => hidden (Name.nonce.inj same)
    have old : ¬(r'.length = t ∧ C.length = ν ∧ x.V (.nonce C.length r') = x.u) := fun h => x.new ⟨r', h.1, h.2.1 ▸ h.2.2⟩
    simp [real, hybrid, triple, plant, BelongsTo, update_of_ne other, old]
  · by_cases own : (unpack h).2.2.length = t ∧ (unpack h).2.1.length = ν ∧ (unpack h).1 = x.u
    · have wrong : h ≠ pack x.u (unpack h).2.1 (fresh (.tag t x.u (unpack h).2.1)) := fun same => hidden ⟨own.2.1, same⟩
      simp [real, hybrid, triple, plant, BelongsTo, own, wrong]
    · simp [real, hybrid, triple, plant, BelongsTo, own]

/-- A circuit of length `ν` is too short to reach these sites. -/
theorem equivalent_real : Equivalent ν (answersOf (x.real r fresh)) = Equivalent ν (answersOf x.hybrid) := by
  have large : ∀ s, x.Exposed r fresh s → ν < s.size := by
    rintro (_ | _ | h) ⟨length, same⟩
    · simp only [Site.size]; omega
    · have := congrArg List.length same
      rw [length_pack] at this
      simp only [Site.size]; omega
  have runs {C : OracleCircuit} (length : codeLength C = ν) :
      C.run (answersOf (x.real r fresh)) = C.run (answersOf x.hybrid) :=
    OracleCircuit.run_congr fun _ => answersOf_congr fun s small => x.real_eq_hybrid fun h => by have := large s h; omega
  refine funext fun C => propext ⟨fun h β => ⟨(h β).1, ?_⟩, fun h β => ⟨(h β).1, ?_⟩⟩
  · rw [← runs (h β).1, ← runs (h false).1, (h β).2]
  · rw [runs (h β).1, runs (h false).1, (h β).2]

/-- The pad and the tags of the nonce are independent and uniform. -/
structure IsFresh (μ : Law Values) : Prop where
  product : IsProduct μ
  pad : UniformAt μ (.pad t ν x.u)
  tag : ∀ e, e.length = ν → UniformAt μ (.tag t x.u e)

theorem pr_exposed_le (random : x.IsFresh μ) (s : Site) :
    ((μ.prod (randomString t)).pr fun ω => x.Exposed ω.2 ω.1 s) ≤ 1 / 2 ^ t := by
  rcases s with _ | ⟨C, r'⟩ | h
  · exact μ.ex_le_const fun _ => pr_randomString_le [] fun _ => False.elim
  · exact μ.ex_le_const fun _ => pr_randomString_le r' fun _ h => h.2.symm
  rw [Law.pr_prod']
  refine Law.ex_le_const _ fun r => ?_
  by_cases length : (unpack h).2.1.length = ν
  · refine (congrArg (·.pr fun z => (unpack h).2.1.length = ν ∧ h = pack x.u (unpack h).2.1 z)
      (random.tag _ length)).trans_le (pr_randomString_le (unpack h).2.2 fun z hz => ?_)
    rw [hz.2, unpack_pack]
  · exact (μ.pr_eq_zero fun _ h => length h.1).trans_le (by positivity)

/-! ## After the challenge -/

/-- The second stage goes as it would with a random challenge that decrypts to `C`. -/
theorem ex_challenge_le {α : Type} (random : x.IsFresh μ) {C : BitString} (length : C.length = ν)
    {guess : BitString → Answers → Law α} (insensitive : ∀ h, Insensitive (guess h) K)
    (score : α → ℝ) (bounded : ∀ a, |score a| ≤ 1) :
    (μ.ex fun fresh => (randomString t).ex fun r =>
        (guess (x.real r fresh (.obf C r)) (answersOf (x.real r fresh))).ex score) ≤
      ((randomString ν).ex fun e => (randomString t).ex fun z =>
        (guess (pack x.u e z) (answersOf (update x.hybrid (.dec (pack x.u e z)) C))).ex score) + 2 * (K * (1 / 2 ^ t)) := by
  have oneTimePad := randomString_map_mask C
  rw [length] at oneTimePad
  rw [← oneTimePad, Law.ex_map, random.pad.ex_update random.product]
  refine ex_le_ex_add fun pad _ => ?_
  rw [(random.tag (mask C pad) (by simpa)).ex_update random.product]
  refine ex_le_ex_add fun z hz => ?_
  replace hz : z.length = t := mem_support_randomString.1 hz
  let issue (fresh : Values) : Values := update (update fresh (.tag t x.u (mask C pad)) z) (.pad t ν x.u) pad
  have challenge (fresh r) (hr : r.length = t) : x.real r (issue fresh) (.obf C r) = pack x.u (mask C pad) z := by
    simp [real, triple, plant, BelongsTo, issue, length, hr]
  have agree (fresh r s) (hidden : ¬x.Exposed r fresh s) :
      x.real r (issue fresh) s = update x.hybrid (.dec (pack x.u (mask C pad) z)) C s := by
    by_cases issued : s = .dec (pack x.u (mask C pad) z)
    · simp [issued, real, triple, unpack_pack, plant, BelongsTo, issue, length, hz, ← x.length]
    refine (x.real_eq_hybrid fun exposed => ?_).trans (update_of_ne issued ..).symm
    rcases s with _ | _ | h
    · exact exposed
    · exact hidden exposed
    by_cases same : (unpack h).2.1 = mask C pad
    · exact issued (congrArg _ (by simpa [issue, same] using exposed.2))
    · exact hidden ⟨exposed.1, by simpa [issue, same] using exposed.2⟩
  refine le_trans (μ.ex_congr fun fresh => Law.ex_congr_support _ fun r hr => ?_).le
    (((insensitive (pack x.u (mask C pad) z)).ex_le _ (μ.prod (randomString t)) (fun ω => x.real ω.2 (issue ω.1))
      (fun s => le_trans (Law.pr_mono _ fun ω => Not.imp_symm (agree ω.1 ω.2 s)) (x.pr_exposed_le random s))
      (fun _ => score) fun _ => bounded).trans_eq (by rw [Law.ex_const]))
  exact congrArg (fun h => (guess h _).ex score) (challenge fresh r (mem_support_randomString.1 hr))

/-- So a fixed bet wins almost nothing. -/
theorem fixed_bet_wins_little (random : x.IsFresh μ) (bet : Bet K) :
    ((μ.prod (randomString t)).ex fun ω => bet.winnings ν (answersOf (x.real ω.2 ω.1)) ω.2) ≤ 2 * (K * (1 / 2 ^ t)) := by
  simp only [Bet.winnings, x.equivalent_real, answersOf_obf]
  by_cases equivalent : Equivalent ν (answersOf x.hybrid) bet.circuit
  swap
  · simp only [bet.fair _ equivalent, zero_mul, Law.ex_const]
    positivity
  rw [Law.ex_comm]
  refine (ex_le_ex_add fun β _ => x.ex_challenge_le random (equivalent β).1 bet.insensitive _
    fun _ => by simpa [abs_mul] using bet.bounded _).trans (add_le_of_nonpos_left ?_)
  refine ((unif Bool).ex_comm (randomString ν) _).trans_le (Law.ex_le_const_support _ fun e he => ?_)
  refine ((unif Bool).ex_comm (randomString t) _).trans_le (Law.ex_le_const _ fun z => ?_)
  have short (β : Bool) : codeLength (bet.circuit β) ≤ (pack x.u e z).length := by
    rw [(equivalent β).1, length_pack, mem_support_randomString.1 he]
    omega
  rw [ex_unif_bool, answersOf_update (short false) (short true) (equivalent true).2, ← Law.ex_add, ← Law.ex_div_const]
  exact Law.ex_le_const _ fun β' => by cases β' <;> simp [reward]

/-! ## Before the challenge -/

/-- The first stage goes as in the hybrid game, where the bet does not depend on what is planted. -/
theorem chosen_bet_wins_little (random : x.IsFresh μ) {choose : Answers → Law (Bet K)} (insensitive : Insensitive choose K) :
    ((μ.prod (randomString t)).ex fun ω =>
      (choose (answersOf (x.real ω.2 ω.1))).ex fun bet => bet.winnings ν (answersOf (x.real ω.2 ω.1)) ω.2) ≤
        4 * (K * (1 / 2 ^ t)) := by
  have first := insensitive.ex_le x.hybrid (μ.prod (randomString t)) (fun ω => x.real ω.2 ω.1)
    (fun s => le_trans (Law.pr_mono _ fun _ => Not.imp_symm x.real_eq_hybrid) (x.pr_exposed_le random s))
    (fun ω bet => bet.winnings ν (answersOf (x.real ω.2 ω.1)) ω.2) fun _ bet => bet.abs_winnings_le ..
  rw [Law.ex_comm _ (choose (answersOf x.hybrid))] at first
  linarith [(choose (answersOf x.hybrid)).ex_le_const (x.fixed_bet_wins_little random)]

end Unused

/-- **Lemma 8.6, Step 2.** On average over the oracle, an insensitive adversary wins almost nothing. -/
theorem every_bet_wins_little (t ν K : ℕ) : ∀ᶠ N in atTop, ∀ choose : Answers → Law (Bet K), Insensitive choose K →
    ((hashLaw N).ex fun H => (randomString t).ex fun r => (choose (gamma H)).ex fun bet => bet.winnings ν (gamma H) r) ≤
      (4 * K + 1 : ℕ) * (1 / 2 ^ t) := by
  classical
  filter_upwards [eventually_forall_length t fun r => eventually_uniformAt (.nonce ν r),
    eventually_forall_length (2 * t) fun u => (eventually_uniformAt (.pad t ν u)).and
      (eventually_forall_length ν fun e => eventually_uniformAt (.tag t u e))] with N nonce rest choose insensitive
  have product := isProduct_values N
  let μ := (hashLaw N).map values
  let result (V : Values) (r : BitString) : ℝ :=
    (choose (answersOf (triple V))).ex fun bet => bet.winnings ν (answersOf (triple V)) r
  have planted : (μ.ex fun V => (randomString t).ex (result V)) = μ.ex fun V => (randomString (2 * t)).ex fun u =>
      μ.ex fun fresh => (randomString t).ex fun r => result (plant t ν V u r fresh) r := by
    simp only [Law.ex_comm _ (randomString t)]
    refine Law.ex_congr_support _ fun r hr => ?_
    rw [mem_support_randomString] at hr
    rw [(nonce r hr).ex_update product, Name.length, hr, Law.ex_comm μ (randomString _)]
    exact Law.ex_congr _ fun u => (product.ex_eq (BelongsTo t ν u) _).trans (Law.ex_comm ..)
  simp only [gamma_eq]
  refine planted.trans_le (μ.ex_le_const fun V => (Law.ex_le_add_pr _ (c := 4 * (K * (1 / 2 ^ t)))
    (bad := fun u => u.length = 2 * t → ∃ r, r.length = t ∧ V (.nonce ν r) = u)
    (by positivity) (fun u => ?_) fun u good => ?_).trans ?_)
  · exact Law.ex_le_const _ fun _ => Law.ex_le_const _ fun _ => Law.ex_le_const _ fun bet =>
      (abs_le.1 (bet.abs_winnings_le ..)).2
  · obtain ⟨length, new⟩ := Classical.not_imp.1 good
    exact Unused.chosen_bet_wins_little ⟨V, u, length, new⟩ ⟨product, (rest u length).1, (rest u length).2⟩ insensitive
  · have := ((randomString (2 * t)).pr_mono_support fun u hu (h : u.length = 2 * t → _) =>
      h (mem_support_randomString.1 hu)).trans (pr_in_image_le t fun r => V (.nonce ν r))
    push_cast
    linarith

end WhiteBox.Separation
