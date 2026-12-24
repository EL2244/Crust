import Vrf.Hash.Audit.Main
/-! # Forks at each position of each kind, both halves of the bound on bias, and the claims at the byte map -/
noncomputable section
namespace Vrf.Hash.Audit.Witness
open Classical Common Quantum Quantum.Textbook Vrf.Core Vrf.Hash.Bias.Witness
variable {k : Kind} {Salt : Type}

/-- A hash that is zero, except that an output is f of its secret. -/
def tells (f : Str k.size → Node) : Pt k Salt Unit → Node | .wide (.output _ _ _ x _) => f x | _ => 0
/-- Two secrets under a path of zeros. -/
def pair (p : k.Pos) (x y : Str k.size) : Fork k := (p, (x, .replicate k.h 0), (y, .replicate k.h 0))
/-- Under that hash two secrets are a fork at each position of a table or a chain tree, with either salt. They give two
outputs just if f tells them apart. -/
def Anywhere : Prop := ∀ (k : Kind) p x y (f : Str k.size → Node), let e := Function.Embedding.refl (Pt k Half Unit)
  (x ≠ y → forks (oracle e) (.fixed (tells f)) (fun _ => .ask (.inr (0, 0)) fun _ => pure (pair p x y)) = 1 ∧
    forksHashed (.refl (Pt k Node Unit)) (.fixed (tells f)) (pure (0, 0, pair p x y)) = 1) ∧
  (Env.fixed (tells f)).Pr ((desk (oracle e) (splits (drawn e).verify)).run
    (fun _ => .ask (.inr (0, 0)) fun _ => pure (pair p x y, ())) ()) = if f x = f y then 0 else 1
/-- The claim on bias is both of its halves. A tag that names a salt and a root gives the output of the key with them.
Both kinds reach 2^31 heads. -/
def Joined : Prop := (∀ (X Msg : Type) [Fintype Msg] k (e : Pt k Half Msg ↪ X) V, Fair e V ↔ ∀ b, Fair e V (half b)) ∧
  (∀ h ≤ 31, ∀ L, 0 < L → L < 2 ^ 32 → (∃ k : Kind, k.h = h ∧ k.own = 16) ∧ ∃ k : Kind, k.h = h ∧ k.L = L ∧ k.own = 0) ∧
  ∀ (X Salt Msg T : Type) k (e : Pt k Salt Msg ↪ X) draw (pick : T → Salt × Half → Salt × Half) pk s t x,
    let pk' := (pk.1.1, pick t pk.1.2)
    (published e draw pick).eval pk s (t, x) = (scheme e draw).eval pk' s x ∧
    (published e draw pick).verify pk (t, x) = (scheme e draw).verify pk' x
/-- The two keys of 2^20 slots. -/
def pages : List Kind := [.table 20 (by decide), .chains ⟨10, 1024, by decide, by decide⟩ (by decide)]
/-- The claims on honest keys, forks and two outputs at the byte map. The checks of two proofs take n calls, at most 2^12. -/
def Forks : Prop := ∀ k ∈ pages, ∃ (e : Pt k Half Bytes ↪ Bytes) (e' : Pt k Node Bytes ↪ Bytes),
  (∀ p, e p = p.bytes) ∧ (∀ p, e' p = p.bytes) ∧
  (∀ x, (drawn e).gapAt (rom Bytes) x () = 0 ∧ (scheme e' fun v => oracle e' (.heads v)).gapAt (rom Bytes) x () = 0) ∧
  (∀ A, forks (oracle e) (rom Bytes) A ≤ collision (rom Bytes) (oracle e) ((toCollision e).run A ()) +
    smtcr (rom Bytes) (th (oracle e)) ((toTarget e).run A) ∧ Targets ((toTarget e).run A) (2 ^ (k.h + 1) - 1)) ∧
  Played (desk (oracle e) (forked (oracle e))) Sum.isLeft 1 ∧ Played (challenge (th (oracle e))) Sum.isLeft 1 ∧
  Adds (toCollision e) Sum.isLeft All (2 * k.L) ∧ Adds (toTarget e) Sum.isLeft Sum.isLeft (2 * (k.L + k.h + 1)) ∧
  ∀ q : ℕ, let N : ℝ := q + 2 ^ 12; let n : ℝ := 2 * (k.L + k.h + 1) + 1
    (∀ A, Law.Calls Sum.isLeft (A ()) q → forks (oracle e) (rom Bytes) A ≤ N / 2 ^ 128 + N ^ 2 / 2 ^ 257) ∧
    (∀ A, Law.Calls All A q → forksHashed e' (rom Bytes) A ≤ N / 2 ^ 128 + 2 * N ^ 2 / 2 ^ 256) ∧
    (∀ A : Owner Bytes k Half (Fork k × Bytes), Law.Calls Sum.isLeft (A ()) q →
      (rom Bytes).Pr ((desk (oracle e) (splits (drawn e).verify)).run A ()) ≤ N / 2 ^ 128 + N ^ 2 / 2 ^ 257) ∧
    (∀ draw (A : Prog _ _ (Str k.own × k.Heads × Fork k × Bytes)), Law.Calls All A q → (rom Bytes).Pr (do
      let (ρ, v, f) ← A; let salt ← oracle e' (.heads v); splits (scheme e' draw).verify (← audit (oracle e') ρ v salt) f) ≤
        N / 2 ^ 128 + 2 * N ^ 2 / 2 ^ 256) ∧
    ∀ (A : Attacker ..) (d c : ℕ), A.Caps Sum.isLeft 1 q d c → d ≤ q →
      forks (oracle e) (rom Bytes) A.shadow ≤ work q d (c + n) / 2 ^ 128 + cubic q d (c + n) ∧
      forks (oracle e) (rom Bytes) A.shadow ≤ 4 * (N + c) ^ 2 / 2 ^ 128 + 8 * (N + c) ^ 3 / 2 ^ 256
/-- The figures for bias bind the game, for any number n of outputs whose checks count in the total. At a depth d
the first term is the work of a search. -/
def Steered : Prop := ∀ k ∈ pages, ∀ (X Msg : Type) [Fintype Msg] (e : Pt k Half Msg ↪ X) (n : ℕ) W,
  (∀ pk, pr (unif (k.Pos × Msg → Node)) (Bias.Meets (W pk)) ≤ 1 / 2 ^ 40) → let P := shows e (drawn e).verify W (n := n) (rom X)
  (∀ A q, Law.Calls Sum.isLeft (A ()) q → q + n * 2 ^ 11 + 1 ≤ 2 ^ 100 → P A < 1 / 2 ^ 26) ∧
  (∀ (A : Attacker ..) q h, A.Caps Sum.isLeft 1 q q h → q + h + n * 2 ^ 11 + 1 ≤ 2 ^ 60 → P A.shadow < 1 / 2 ^ 5) ∧
  ∀ (A : Attacker ..) (q d h : ℕ), A.Caps Sum.isLeft 1 q d h → let c : ℝ := n * (k.L + k.h + 2) + 1; let N := q + h + c
    P A.shadow ≤ work q d (h + c) / 2 ^ 128 + (√(1 / 2 ^ 40) + N * √(30 * (N + 2 ^ k.h) / 2 ^ 256) + 2 * √(N / 2 ^ 128)) ^ 2
/-- The figures for secrecy at 2^40 keys, its terms for each kind and up to 2^65 keys, and the figures for the deadline. -/
def Figured : Prop := BothSalts (.table 20 (by decide)) (2 ^ 40) (Secrecy.Figures · (1 / 2 ^ 48)) ∧
  BothSalts (.chains ⟨10, 1024, by decide, by decide⟩ (by decide)) (2 ^ 40) (Secrecy.Figures · (1 / 2 ^ 135)) ∧
  (∀ k, ∀ n ≤ 2 ^ 65, BothSalts k n (Secrecy.Secret · (1 / 2 ^ 128)
    ((n * (2 ^ k.h * (k.L + 3) + 4)) ^ 2 / 2 ^ 257 + if k.own = 0 then 0 else (n : ℝ) ^ 2 / 2 ^ 129))) ∧
  ∀ (Acc : Type) A (q : ℕ), Law.Calls Sum.isLeft (A ()) q → (rom ((Acc × Node) × Addr × (Half ⊕ Str 24 × Str 24))).Pr
    ((deadline (fun s a x => (cut 24 ·) <$> call (s, a, x)) .inl .inr (unif Node) 20 (2 ^ 80)).run A ()) ≤
      1 / 2 ^ 33 + (q + 42) / 2 ^ 192

theorem opens_zero (f : Str k.size → Node) (s : Salt) (p x) :
    opens (M := Id) (tells f) (audit (M := Id) (tells f) 0 0 s) p (x, .replicate k.h 0) = true := by
  have c (l : List Half) : ∀ a b, climb (M := Id) (fun _ _ _ _ => (0 : Half)) a b 0 l = (0 : Half) := by
    induction l with
    | nil => exact fun _ _ => rfl
    | cons z l ih => intro a b; rw [climb]; split <;> exact ih ..
  have r (h i) : node (M := Id) (fun _ _ _ _ => (0 : Half)) (fun _ => (0 : Half)) h i = (0 : Half) := by cases h <;> rfl
  exact (opens_iff ..).2 ⟨List.length_replicate, (c ..).trans (r ..).symm⟩
theorem anywhere : Anywhere := fun k p x y f => by
  have d {S : Type} (s : S) (h : x ≠ y) : forked (M := Id) (tells f) (audit (M := Id) (tells f) 0 0 s) (pair p x y) :=
    ⟨opens_zero .., opens_zero .., fun t => h (congrArg Prod.fst t)⟩
  refine ⟨fun h => ⟨(pr_eq _ (a := True) ?_).1 trivial, (pr_eq _ (a := True) ?_).1 trivial⟩, ?_⟩
  · refine (fixed_first ..).trans ((congrArg _ (funext fun s => ?_)).trans (PMF.bind_const ..))
    exact (sim_forked _ (sim_oracle (.refl _) (tells f)) _ _).trans (congrArg _ (eq_true (d s h)))
  · have H := sim_oracle (.refl (Pt k Node Unit)) (tells f)
    refine (fixed_bind _ (audit (oracle (.refl _)) 0 0 0) _).trans ?_
    rw [sim_audit _ H, PMF.pure_bind, sim_forked _ H]; exact congrArg _ (eq_true (d _ h))
  · have : fixed (tells f) ((desk (oracle (.refl (Pt k Half Unit))) (splits (drawn (.refl _)).verify)).run
        (fun _ => .ask (.inr (0, 0)) fun _ => pure (pair p x y, ())) ()) = .pure (f x ≠ f y) := by
      refine (fixed_first ..).trans ((congrArg _ (funext fun s => ?_)).trans (PMF.bind_const ..))
      rw [splits, fixed_bind, fixed_verify, PMF.pure_bind, fixed_bind, fixed_verify, PMF.pure_bind]
      erw [if_pos (opens_zero ..), if_pos (opens_zero ..)]
      exact congrArg PMF.pure (propext ⟨fun h t => h.2.2 (congrArg some t), fun h => ⟨nofun, nofun, fun t => h (Option.some.inj t)⟩⟩)
    split
    exacts [(pr_eq _ this).2 (not_not.2 ‹_›), (pr_eq _ this).1 ‹_›]
theorem joined : Joined :=
  ⟨fun _ _ _ _ _ _ => ⟨fun h b n W ε a c => by cases b; exacts [(h n W ε a c).1, (h n W ε a c).2],
    fun h n W ε a c => ⟨h false n W ε a c, h true n W ε a c⟩⟩,
    fun h a L b c => ⟨⟨.table h a, rfl, rfl⟩, .chains ⟨h, L, by omega, b, c⟩ a, rfl, rfl, rfl⟩, fun _ _ _ _ _ _ _ _ _ _ _ _ => ⟨rfl, rfl⟩⟩
theorem pages_le (hk : k ∈ pages) : (k.L : ℝ) + k.h + 2 ≤ 2 ^ 11 ∧ (2 : ℝ) ^ k.h ≤ 2 ^ 20 := by
  simp only [pages, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl <;> norm_num
theorem forksAt : Forks := fun k hk => by
  have z (s) : ∃ e : Pt k (Str s) Bytes ↪ Bytes, ∀ p, e p = p.bytes := ⟨⟨_, fun x y => (encoding.1 k s x y).1⟩, fun _ => rfl⟩
  obtain ⟨e, he⟩ := z 16; obtain ⟨e', he'⟩ := z 32
  refine ⟨e, e', he, he', ?_⟩
  obtain ⟨a, b, c, d⟩ := theorem5.2 _ Half _ k e
  have l : (2 * (k.L + k.h + 1) + 1 : ℝ) ≤ 2 ^ 12 := by linarith [(pages_le hk).1]
  have f (q : ℕ) (A) (h : Law.Calls Sum.isLeft (A ()) q) :
      forks (oracle e) (rom Bytes) A ≤ (q + 2 ^ 12) / 2 ^ 128 + (q + 2 ^ 12) ^ 2 / 2 ^ 257 := by
    have : (0 : ℝ) ≤ q + (2 * (k.L + k.h + 1) + 1) := by positivity
    refine ((oracles.2.1 _ _ k e).1 A q h).trans (add_le_add (by gcongr) ?_)
    rw [birthday, div_div, ← pow_succ' (2 : ℝ) 256]
    gcongr; nlinarith
  have f' (q : ℕ) (A) (h : Law.Calls All A q) :
      forksHashed e' (rom Bytes) A ≤ (q + 2 ^ 12) / 2 ^ 128 + 2 * (q + 2 ^ 12) ^ 2 / 2 ^ 256 :=
    (oracles.2.2 _ _ k e' A q h).trans (by rw [add_assoc]; gcongr)
  obtain ⟨t, t'⟩ := (games.1 Bytes Bytes k).2 _ (tabled_rom _)
  obtain ⟨o, o'⟩ := theorem5.1 Bytes Bytes k _ (tabled_rom _)
  refine ⟨fun x => ⟨(o e).1 x (), (o' e').1 x ()⟩, fun A => ⟨a _ A (tabled_rom _), b A⟩,
    games.2.1.2 _ _ Bytes _ k _ _ _, games.2.1.1 _ _ _ _ _ _ _, c, d, fun q => ⟨f q, f' q,
    fun A h => (t _ e _ A).trans (f q _ (Law.calls_map.2 h)), fun draw A h => (t' e' draw A).trans (f' q _ (Law.calls_map.2 h)),
    fun A d c h u => ((oracles.2.1 _ _ k e).2 A q d c h u).imp_right fun z => z.trans ?_⟩⟩
  rw [add_right_comm (q : ℝ) (2 ^ 12)]; gcongr
theorem steered : Steered := fun k hk X Msg _ e n W hW => by
  obtain ⟨a, b⟩ := bias.1 X Msg k e n W _ (by positivity) hW
  obtain ⟨l, l'⟩ := pages_le hk
  have c : (n * (k.L + k.h + 2) + 1 : ℝ) ≤ n * 2 ^ 11 + 1 := by gcongr
  refine ⟨fun A q h t => (a A q h).trans_lt (lt_of_le_of_lt ?_ bias.2.1),
    fun A q h t u => ((b A q q h t).2 le_rfl).trans_lt (lt_of_le_of_lt ?_ bias.2.2), fun A q d h t => (b A q d h t).1⟩
  · have t : (q + n * 2 ^ 11 + 1 : ℝ) ≤ 2 ^ 100 := by exact_mod_cast t
    have : (q + (n * (k.L + k.h + 2) + 1) : ℝ) ≤ 2 ^ 100 := by linarith
    gcongr
  · have u : (q + h + n * 2 ^ 11 + 1 : ℝ) ≤ 2 ^ 60 := by exact_mod_cast u
    have : (q + h + (n * (k.L + k.h + 2) + 1) : ℝ) ≤ 2 ^ 60 := by linarith
    gcongr
theorem figured : Figured := by
  obtain ⟨a, b⟩ := secrecy.2 (2 ^ 40) le_rfl
  exact ⟨by convert a using 4; norm_num, b, fun k n h => secrecy.1 k n _ ((hidden (Salt := Unit)).2.1 k n h),
    fun Acc A q h => deadlines.2.1 _ Acc (.refl _) q A h⟩
theorem reach : Anywhere ∧ Joined := ⟨anywhere, joined⟩
theorem levels : Forks ∧ Steered ∧ Figured := ⟨forksAt, steered, figured⟩
end Vrf.Hash.Audit.Witness
