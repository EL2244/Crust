import Vrf.Hash.Audit.Witness.Reach
/-! # Bias under a hashed salt and under a deadline, at bytes and at the figures of the page -/
noncomputable section
namespace Vrf.Hash.Audit.Witness
open Classical Common Vrf.Core Vrf.Hash.Bias.Witness
open Quantum.Textbook (pr random)

/-- The output at input i begins with 16 zero bytes. -/
def zeros {In : Type} (i : In) (w : List (In × Node)) : Prop := ∃ y : Node, cut 16 y = 0 ∧ w = [(i, y)]
/-- At the byte map, with the hashed salt. At 2^20 slots, lists of chance 2^-128 exist and the figure binds the game. -/
def HashedAt : Prop := ∀ k m, ∃ e : Pt k Node (Short m) ↪ Bytes, (∀ p, e p = (widen p).bytes) ∧
  Salted.Fair e (Salted.hashed e).verify ∧ (k ∈ pages → ∀ (n q : ℕ) A, Law.Calls All A q → q + 2 ^ 23 + n * 2 ^ 11 ≤ 2 ^ 100 →
    (∀ W, (∀ pk, ¬ W pk [] ∧ pr (unif (k.Pos × Short m → Node)) (Bias.Meets (W pk)) ≤ 1 / 2 ^ 128) →
      Salted.shows e (Salted.hashed e).verify W (n := n) (rom Bytes) A < 1 / 2 ^ 26) ∧
    ∀ i, Salted.shows e (Salted.hashed e).verify (fun _ => zeros i) (n := n) (rom Bytes) A < 1 / 2 ^ 26)
abbrev Nodes192 := Half ⊕ Str 24 × Str 24
abbrev Late (m : ℕ) := Timed.Points Node Node Half Nodes192 (Str 24) (Short m) 20
/-- Leaves, parents and outputs under a deadline as strings, for accounts of 32 bytes, with three further labels. -/
def Late.bytes {m : ℕ} : Late m → Bytes
  | .inl ((a, b), t, .inl x) => be 4 9 ++ (.ofFn a ++ (.ofFn b ++ (be 4 t ++ .ofFn x)))
  | .inl ((a, b), t, .inr (l, r)) => be 4 10 ++ (.ofFn a ++ (.ofFn b ++ (be 4 t ++ (.ofFn l ++ .ofFn r))))
  | .inr (((a, b), r), (c, msg), x) => be 4 11 ++ (.ofFn a ++ (.ofFn b ++ (.ofFn r ++ (be 4 c ++ (.ofFn x ++ msg.1)))))
/-- At those strings, under a deadline of 2^80 hashes, with 2^128 calls and 2^20 proofs. -/
def TimedAt : Prop := ∀ m, ∃ e : Late m ↪ Bytes, (∀ p, e p = p.bytes) ∧
  let V := Timed.verify e (cut 24 ·) .inl .inr; let P W := Timed.shows e (cut 24 ·) .inl .inr V W (unif Node) (2 ^ 80)
  Timed.Fair e (cut 24 ·) .inl .inr V ∧ ∀ (n q : ℕ) A, Law.Calls Sum.isLeft (A ()) q →
    (∀ W ε, 0 ≤ ε → (∀ pk, ¬ W pk [] ∧ pr (unif (Timed.Input 20 (Short m) → Node)) (Bias.Meets (W pk)) ≤ ε) →
      P W n A ≤ 2 ^ 80 * ε + 1 / 2 ^ 33 + (q + 22 * n) / 2 ^ 192) ∧
    (q ≤ 2 ^ 128 → n ≤ 2 ^ 20 → ∀ i, P (fun _ => zeros i) n A < 1 / 2 ^ 32)
/-- The head and the key of a table of one slot, under one of 1,024 salts of the owner. -/
def oneKey (a : Fin 1024) : Prog Salted.P (Nodes Salted.P) (Node × slot.Key Node) := do
  let v ← call (.wide (.leaf (secrets a) (ix 0) 0)); (v, ·) <$> (call (.heads fun _ => v) >>= audit call (secrets a) fun _ => v)
def redraws : Prog Salted.P (Nodes Salted.P) (Str slot.own × slot.Heads × Claims slot Unit 1) := do
  let u ← each 1024 oneKey
  (fun a => (secrets a, fun _ => (u a).1, fun _ => (((0, 0), ()), 0, []))) <$> grind fun a => .wide (.output (u a).2 (ix 0) (ix 1) 0 ())
/-- An owner who draws the hashed salt 1,024 times, in 4,096 calls, shows an output of chance 1/256 with chance 3/4. -/
def Redrawn : Prop := let W (_ : slot.Key Node) w := ∃ y : Node, y 0 = 0 ∧ w = [((((0, 0) : slot.Pos), ()), y)]
  (∀ pk, ¬ W pk [] ∧ pr (unif (slot.Pos × Unit → Node)) (Bias.Meets (W pk)) ≤ 1 / 256) ∧ Law.Calls All redraws 4096 ∧
  3 / 4 ≤ Salted.shows (.refl _) (Salted.hashed (.refl _)).verify W (rom Salted.P) redraws

theorem zeros_le {In : Type} [Fintype In] {_ : DecidableEq In} (i : In) :
    ¬ zeros i [] ∧ pr (unif (In → Node)) (Bias.Meets (zeros i)) ≤ 1 / 2 ^ 128 := by
  refine ⟨nofun, le_trans (le_of_le_of_eq (Bias.pr_mono _ ?_) (pr_point i fun y : Node => cut 16 y = 0)) ?_⟩
  · rintro f ⟨_, ⟨y, a, rfl⟩, k⟩
    exact (congrArg (cut 16 ·) (k _ List.mem_cons_self)).trans a
  · exact (Bias.pr_le_iff (by positivity)).2 (cut_le _)
theorem hashedAt : HashedAt := fun k m => by
  let e : Pt k Node (Short m) ↪ Bytes := ⟨fun p => (widen p).bytes, fun x y h => by
    have := (encoding.1 k 32 _ _).1 h
    rcases x with x | _ | _ <;> rcases y with y | _ | _ <;> simp_all [widen]
    cases x <;> cases y <;> simp_all [Bias.Witness.widen, Subtype.ext_iff]⟩
  refine ⟨e, fun _ => rfl, hashedBias.1 _ _ _ e, fun hk n q A c t => ?_⟩
  have a W (hW : ∀ pk, ¬ W pk [] ∧ pr (unif (k.Pos × Short m → Node)) (Bias.Meets (W pk)) ≤ 1 / 2 ^ 128) :
      Salted.shows e (Salted.hashed e).verify W (n := n) (rom Bytes) A < 1 / 2 ^ 26 := by
    refine (hashedBias.1 _ _ _ e n W (1 / 2 ^ 128) A q (by positivity)
      (fun pk => ⟨(hW pk).1, by convert (hW pk).2⟩) c).trans_lt (lt_of_le_of_lt ?_ hashedBias.2)
    have t : (q + 2 ^ 23 + n * 2 ^ 11 : ℝ) ≤ 2 ^ 100 := by exact_mod_cast t
    have n0 : (0 : ℝ) ≤ n := by positivity
    have : (2 : ℝ) ^ k.h ≤ 2 ^ 20 ∧ (q + 2 ^ (k.h + 2) + n * (k.L + k.h + 2) + 2 * k.h + 4 : ℝ) ≤ 2 ^ 100 := by
      simp only [pages, List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl <;> norm_num [Kind.h, Kind.L] at t ⊢ <;> linarith
    obtain ⟨u, v⟩ := this
    gcongr
  exact ⟨a, fun i => a _ fun _ => zeros_le i⟩
theorem app {a b c d : Bytes} (l : a.length = c.length) : a ++ b = c ++ d ↔ a = c ∧ b = d :=
  ⟨fun h => List.append_inj h l, fun h => h.1 ▸ h.2 ▸ rfl⟩
theorem late_inj {m : ℕ} : Function.Injective (Late.bytes (m := m)) := by
  rintro (⟨⟨a, b⟩, t, x | ⟨l, r⟩⟩ | ⟨⟨⟨a, b⟩, r⟩, ⟨c, u⟩, x⟩) (⟨⟨a', b'⟩, t', x' | ⟨l', r'⟩⟩ | ⟨⟨⟨a', b'⟩, r'⟩, ⟨c', u'⟩, x'⟩) h
  all_goals simp (disch := simp) only [Late.bytes, app, List.ofFn_inj] at h
  all_goals first | exact absurd h.1 (by decide) | skip
  · obtain ⟨-, rfl, rfl, k, rfl⟩ := h; rw [be_ix k]
  · obtain ⟨-, rfl, rfl, k, rfl, rfl⟩ := h; rw [be_ix k]
  · obtain ⟨-, rfl, rfl, rfl, k, rfl, s⟩ := h
    rw [Fin.ext (be_inj (c.2.trans (by norm_num)) (c'.2.trans (by norm_num)) k), Subtype.ext s]
theorem timedAt : TimedAt := fun m => by
  let e : Late m ↪ Bytes := ⟨_, late_inj⟩
  refine ⟨e, fun _ => rfl, deadlineBias.1 _ _ _ _ _ _ _ _ _ e _ _ _ (by decide), fun n q A c =>
    ⟨fun W ε h hW => deadlineBias.2.1 _ _ _ e W n q ε A h (fun pk => ⟨(hW pk).1, by convert (hW pk).2⟩) c,
      fun hq hn i => ?_⟩⟩
  refine (deadlineBias.2.1 _ _ _ e _ n q (1 / 2 ^ 128) A (one_div_nonneg.2 (pow_nonneg zero_le_two _)) (fun _ => zeros_le i) c).trans_lt
    (lt_of_le_of_lt ?_ deadlineBias.2.2)
  have : (q : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hq
  have : (n : ℝ) ≤ 2 ^ 20 := by exact_mod_cast hn
  gcongr
def keyOf (G : Salted.P → Node) (a : Fin 1024) : Node × slot.Key Node :=
  let v := G (.wide (.leaf (secrets a) (ix 0) 0)); let s := G (.heads fun _ => v)
  (v, secrets a, s, cut 16 (G (.narrow s (addr 0 0 0) v)))
def inner : Fin 1024 ⊕ slot.Heads ⊕ Node × Addr × Node → Salted.P
  | .inl a => .wide (.leaf (secrets a) (ix 0) 0) | .inr (.inl v) => .heads v | .inr (.inr (s, t, x)) => .narrow s t x
theorem inner_inj : Function.Injective inner := by
  rintro (a | v | ⟨s, t, x⟩) (a | v | ⟨s, t, x⟩) h <;> simp_all [inner]
theorem redrawn : Redrawn := by
  refine ⟨fun pk => ⟨nofun, ?_⟩, calls_seq (a := 1024 * 3) (b := 1024) (cost_each (Cost.calls _ All) (f := oneKey) (a := 3) fun _ =>
    ⟨show 1 ≤ 3 by decide, fun _ => ⟨show 1 ≤ 2 by decide, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩) fun _ => (calls_grind ..).map.law, ?_⟩
  · rw [← pr_zero]
    refine le_of_le_of_eq (Bias.pr_mono _ ?_) (pr_point ((0, 0), ()) _)
    rintro f ⟨_, ⟨y, a, rfl⟩, k⟩
    exact (congrFun (k _ List.mem_cons_self) 0).trans a
  rw [Salted.shows_eq, rom, Bias.env_pr]
  refine staged inner_inj fun ω F yes no => ?_
  let u := keyOf fun x => (F x).getD 0
  let pt (a : Fin 1024) : Salted.P := .wide (.output (u a).2 (ix 0) (ix 1) 0 ())
  refine often.trans (random_ge (pt := pt) (fun a b h => ?_) fun g t => ⟨True, ?_, trivial⟩)
  · injection h with h; injection h with h; exact secrets.injective (congrArg Prod.fst h)
  let g' x := (F x).getD (g x)
  have s i : g' (inner i) = (F (inner i)).getD 0 := by simp only [g', yes, Option.getD_some]
  have k a : keyOf g' a = u a := by
    simp only [u, keyOf, show g' (.wide _) = _ from s (.inl a), show ∀ v, g' (.heads v) = _ from fun v => s (.inr (.inl v)),
      show ∀ a b c, g' (.narrow a b c) = _ from fun a b c => s (.inr (.inr (a, b, c))), inner]
  have o : g' ∘ pt = g ∘ pt := funext fun i => congrArg (Option.getD · _) (no _ (by rintro ⟨_ | _ | _, u⟩ <;> cases u))
  rw [Audit.fixed_reads]
  let a := pick (g' ∘ pt)
  refine (Salted.fixed_shows (.refl _) g' _ _ (ρ := secrets a) (v := fun _ => (u a).1) (l := fun _ => (((0, 0), ()), 0, [])) (by
    rw [redraws, fixed_bind, each_fixed (f := oneKey) (v := u) fun a => congrArg PMF.pure (k a), PMF.pure_bind,
      fixed_map, fixed_grind, PMF.pure_map])).trans ?_
  rw [← k a]
  refine Salted.all_shown (y := fun _ => g' (.wide (.output (keyOf g' a).2 (ix 0) (ix 1) 0 ())))
    (fun _ => (fixed_verify (.refl _) (fun v => oracle (.refl _) (.heads v)) g' ..).trans
      (congrArg _ (if_pos ((opens_iff ..).2 ⟨rfl, rfl⟩)))) ⟨_, ?_, rfl⟩
  rw [k a]; rw [← o] at t; exact pick_spec t
/-- The host of the deadline. Only calls between beacon and registration count. The beacon is drawn once, the first
registration after it stands, and other requests change nothing. -/
def Hosted : Prop := ∀ (X Y Acc B S In N : Type) (Th : Acc × B → Addr → In → Prog X (fun _ => Y) N) (lift : S ↪ In) join χ h q₀,
  let D := deadline Th lift join χ h q₀
  D.first () = pure ((), none, none, 0) ∧ ∀ b r r' o m,
    (∀ x, D.host (.inl x) (none, o, m) = (·, none, o, m) <$> call x ∧ D.host (.inl x) (some b, none, m) =
        (·, some b, none, m + 1) <$> call x ∧
      D.host (.inl x) (some b, some r, m) = (·, some b, some r, m) <$> call x) ∧
    D.host (.inr .beacon) (none, o, m) = (fun b => (b, some b, o, m)) <$> sample χ ∧
    D.host (.inr .beacon) (some b, o, m) = pure (b, some b, o, m) ∧ D.host (.inr (.register r)) (none, o, m) = pure ((), none, o, m) ∧
    D.host (.inr (.register r)) (some b, none, m) = pure ((), some b, some r, m) ∧
    D.host (.inr (.register r)) (some b, some r', m) = pure ((), some b, some r', m)
theorem hosted : Hosted := fun _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨rfl, fun _ _ _ _ _ => by simp [deadline]⟩
/-- The types of keys, inputs, points and claims. The controls on both bounds are all claimed. -/
def Kept : Prop := (∀ (Acc B S In N Msg : Type) h n k, Timed.Key Acc B N = ((Acc × B) × N) ∧ Timed.Input h Msg = (Fin (2 ^ h) × Msg) ∧
    Timed.Points Acc B S In N Msg h = ((Acc × B) × Fin (2 ^ 32) × In ⊕ ((Acc × B) × N) × (Fin (2 ^ h) × Msg) × S) ∧
    Timed.Claims Acc S N Msg h n = (Acc × (Fin n → (Fin (2 ^ h) × Msg) × S × List N)) ∧
    Claims k Msg n = (Fin n → ((Fin (2 ^ k.h) × Fin k.L) × Msg) × Str k.size × List Half)) ∧
  (Salted.Wired ∧ Salted.Honest ∧ Salted.Loses) ∧ Timed.Wired ∧ Timed.Honest ∧ Timed.Loses
theorem late : HashedAt ∧ TimedAt ∧ Redrawn ∧ Hosted ∧ Kept :=
  ⟨hashedAt, timedAt, redrawn, hosted, fun _ _ _ _ _ _ _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, hashedBiasControls, deadlineBiasControls⟩
end Vrf.Hash.Audit.Witness
