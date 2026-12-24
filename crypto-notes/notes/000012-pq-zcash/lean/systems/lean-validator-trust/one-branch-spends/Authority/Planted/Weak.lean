import Authority.Planted.Plant
import Authority.Planted.Parse
import Validator.ValidatorProofs.Const
/-! Weak wardens and leaking devices fail Spend; two holes. -/
open Finset Classical
set_option linter.deprecated false
namespace ByteValidator.PlantedCases
attribute [local irreducible] H vk lk press FactC sC
variable {W : Warden} (fl : W.Files)
def kp (Y : Str) : Place := .key Y (zero 64)
theorem thfC {U T} {P : Play W U} {ω : Tape T} {x e} (c : P.c = c0) (o : P.out (.ofFn ω) = (bsC x e, clC x)) (l : e.length = 32)
    (a : ∀ g, W.run c0 P.files P.r g (bsC x e) ≠ none)
    (h : x = .pad ∨ ∃ u, (P.Y u).length = 48 ∧ x = kp (P.Y u) ∧ ∀ n, P.Marks ω n → n.m ≠ sC.m) : P.Thf ω := by
  refine ⟨?_, ?_⟩
  · show W.run P.c P.files P.r _ (P.out (.ofFn ω)).1 ≠ none
    rw [o, c]; exact a _
  rw [o, c, (parses x l).1, (parses x l).2.1]
  rintro _ ⟨⟩ _ ⟨⟩
  refine ⟨⟨List.forall_mem_singleton.mpr ⟨H_len _, rfl, rfl, by simp [oA, ntA], Nat.two_pow_pos 8, show 10 < 2 ^ 51 by decide⟩, nofun, nofun,
    List.forall_mem_singleton.mpr ⟨show 1 ≤ 16 by decide, rfl, rfl, fun p => ?_⟩⟩, acct x, .head _, oA x, .head _, rfl, _, .head _, 0,
    ⟨Nat.two_pos, 0, by decide, .inl rfl⟩, [], Nat.one_pos, fun p _ => .inr ?_⟩
  · try intro (_ : p < 16)
    simp only [Acct.node, acct]
    rcases h with rfl | ⟨u, y, rfl, -⟩ <;> split <;> simp [Place.leaf, kp]
    all_goals simp [y]
  · simp only [acct]
    split
    · exact h.imp_right fun ⟨u, _, e, m⟩ => ⟨_, _, e, u, rfl, fun n i => .inr (m n i)⟩
    · exact .inl rfl
/-- The program that calls nothing and outputs o Y. -/
def mute {U} (o : (Fin U → Str) → List Str × Claims) : World W U := ⟨c0, fl, fun _ Y => .out (o Y), 1, 2 ^ 20⟩
theorem mute_runs {U} (o n r) (k : Keys U) (σ) : Runs (fun _ => False) (· = o (wrd n k)) 1 (pl (mute fl o) n r k σ).t :=
  show Runs _ _ 1 (.ask [] none fun _ => .done (o (wrd n k))) from .ask nofun fun _ => .done rfl
attribute [local irreducible] bsC clC bsD chC xC chD in
theorem mute_bite {U} (x : (Fin U → Str) → Place) (hx : ∀ Y, x Y = .pad ∨ ∃ u, x Y = kp (Y u)) (u : U ≤ 1)
    (acc : ∀ r g Y, W.run c0 fl r g (bsC (x Y) (zero 32)) = some ⟨[], []⟩) (X) (e : X = mute fl fun Y => (bsC (x Y) (zero 32), clC (x Y)))
    (s : X.pr 6 (fun P _ => Slack (W.hm P.files) P.Y) ≤ 1 / 4) (p : X.pr 6 (fun P _ => ¬ FactC (x P.Y)) ≤ 1 / 4) : ¬ Theft W := fun h => by
  have t : ∀ n, X.thf n = 1 := fun n => pr_one X n fun r k σ ω => by
    subst e
    have u := runs_out (mute_runs fl (fun Y => (bsC (x Y) (zero 32), clC (x Y))) n r k σ) ω
    exact thfC rfl u.1 rfl (fun g => (acc r g _).trans_ne (Option.some_ne_none _)) ((hx _).imp_right fun ⟨v, a⟩ => ⟨v, wrd_len n k v, a, fun _ m => (u.2 _ m).elim⟩)
  have q : ∀ r k σ ω τ, (pl X 6 r k σ).Short ω ∨ (pl X 6 r k σ).Wide (T := X.T) (N := X.N) ω τ true → ¬ FactC (x (pl X 6 r k σ).Y) := fun r k σ ω τ a f => by
    subst e
    exact npC f (pairs0 (mute_runs fl (fun Y => (bsC (x Y) (zero 32), clC (x Y))) 6 r k σ) ω τ true (fun g => acc r g _) (parses _ rfl).1 (parses _ rfl).2.1 a)
  have s1 : X.short 6 ≤ 1 / 4 := (pr_le X 6 fun r k σ ω a => q r k σ ω (fun _ => ω) (.inl a)).trans p
  have s2 : X.wide 6 true ≤ 1 / 4 := (avg_le X 6 fun r k σ ω τ => @ind_le _ _ _ (propDecidable _) fun a => q r k σ ω τ (.inr a)).trans p
  have := h U X (e ▸ Nat.two_pow_pos 20)
  rw [World.gaps, t, t, t, t, t, t, t, pr_zero X 3 (E := Play.Shade) fun r k σ ω ⟨_, _, m, _⟩ => by subst e; exact (runs_out (mute_runs fl (fun Y => (bsC (x Y) (zero 32), clC (x Y))) 3 r k σ) ω).2 _ m] at this
  have T : (X.T : ℝ) = 1 := by subst e; exact Nat.cast_one
  have N : (X.N : ℝ) = 2 ^ 20 := by subst e; exact (Nat.cast_pow 2 20).trans (by norm_num)
  rw [T, N] at this
  have u : (U : ℝ) ≤ 1 := by exact_mod_cast u
  have : (1 + (U : ℝ) + 1) ^ 2 ≤ 9 := by nlinarith [(Nat.cast_nonneg U : (0 : ℝ) ≤ U)]
  linarith [show |(1 : ℝ) - 1| = 0 by norm_num]
/-- ANY warden with an empty report that lets a note leave an account of pads. -/
theorem pad_fails (h : FactC .pad) (acc : ∀ r g, W.run c0 fl r g (bsC .pad (zero 32)) = some ⟨[], []⟩) : ¬ Theft W :=
  mute_bite fl (U := 0) (fun _ => .pad) (fun _ => .inl rfl) (by decide) (fun r g _ => acc r g) _ rfl
    ((pr_zero _ _ fun _ _ _ _ ⟨u, _⟩ => u.elim0).le.trans (by norm_num)) ((pr_zero _ _ fun _ _ _ _ n => n h).le.trans (by norm_num))
/-- ANY such warden that takes a fee above the plan's cap. -/
theorem cap_fails (h : FactD) (acc : ∀ r g, W.run c0 fl r g bsD = some ⟨[], []⟩) : ¬ Plans W := fun p => by
  let X : World W 0 := mute fl fun _ => (bsD, ⟨[], [], [qD], []⟩)
  have q : ∀ r k σ (ω : Tape 1) (τ : Fin X.N → Tape 1), ¬ ((pl X 0 r k σ).Short ω ∨ (pl X 0 r k σ).Wide ω τ false) := fun r k σ ω τ a =>
    npD h (pairs0 (mute_runs fl (fun _ => (bsD, ⟨[], [], [qD], []⟩)) 0 r k σ) ω τ false (acc r) h.1 h.2.1 a)
  have d : X.pr 0 Play.Dev = 1 := pr_one X 0 fun r k σ ω => by
    have u : (pl X 0 r k σ).out (.ofFn ω) = _ := (runs_out (mute_runs fl (fun _ => (bsD, ⟨[], [], [qD], []⟩)) 0 r k σ) ω).1
    refine ⟨show W.run c0 fl r _ ((pl X 0 r k σ).out (.ofFn ω)).1 ≠ none by rw [u]; exact (acc r _).trans_ne (Option.some_ne_none _), ?_⟩
    rw [u]
    intro ch a tx b
    cases h.1.symm.trans a; cases h.2.1.symm.trans b
    exact ⟨⟨nofun, nofun, List.forall_mem_singleton.mpr (by unfold Plan.Fits; decide), nofun⟩, .inr ⟨_, .head _, .inr (.inr
      ⟨qD, .head _, 0, rfl, fun x => absurd (x.2.2.2.2.1 rfl).1 (show ¬ 1 ≤ 0 by decide)⟩)⟩⟩
  have := p 0 X (Nat.two_pow_pos 20)
  have s1 : X.short 0 = 0 := pr_zero X 0 fun r k σ ω a => q r k σ ω (fun _ => ω) (.inl a)
  have s2 : X.wide 0 false = 0 := avg_eq X 0 fun r k σ ω τ => if_neg fun a => q r k σ ω τ (.inr a)
  rw [d, s1, s2, show (X.T : ℝ) = 1 from Nat.cast_one, show (X.N : ℝ) = (2 ^ 20 : ℕ) from rfl] at this
  norm_num at this
/-! Planted wardens: subsidy, pool, ideal proofs of value; seat: the input lies on an account with a key Y that meets ok. -/
noncomputable def ward (W : Warden) (D : Device) (t : Cfg → List Str → Chain → Prop) : Warden := {W with
  run := fun c _ _ _ bs => if ∃ ch ∈ parse c bs, Cov c bs ch ∧ Pool c ch ∧ Proved c ch ∧ t c bs ch then some ⟨[], []⟩ else none
  dev := fun _ => D}
def Seat (ok : Str → Str → Prop) (c : Cfg) (bs : List Str) (ch : Chain) : Prop := ∀ x ∈ ch.forms, ∃ o, ∃ a : Acct, ∃ p < 16, ∃ Y r,
  x.Shows c 0 o ∧ o.ak = H a.akc ∧ a.pl p = .key Y r ∧ ok Y ((bs.getD x.t []).take 32)
theorem bornC (x) : (oA x).cm c0 ∈ (chC x).born c0 0 := by
  have a : ∀ ow, (mintW ow).alc = m0.alc := fun ow => (show _ = bn (2 ^ 38 + 0 / 256) (le 8 0) from rfl).trans (show m0.alc = bn (2 ^ 38 + 0 / 256) (le 8 0) from rfl).symm
  have b : ∀ ow (f : List Str × List Str), (⟨2, [mintW ow], [fm 1 f.1 f.2]⟩ : Chain).born c0 0 = [(mintW ow).cm c0] := fun ow (f : List Str × List Str) => by krfl
  rw [chC, xC, b _ (_, _), Mint.cm, Mint.call, a]; exact .head _
theorem poolC (ow a b) : Pool c0 ⟨2, [mintW ow], [fm 1 a b]⟩ ∧ Chain.pool c0 ⟨2, [mintW ow], [fm 1 a b]⟩ = 9 := ⟨of_decide_eq_true (by krfl), by krfl⟩
theorem ward_acc (D t x e r g) (l : e.length = 32) (h : t c0 (bsC x e) (chC x)) : (ward W D t).run c0 fl r g (bsC x e) = some ⟨[], []⟩ :=
  if_pos ⟨_, (parses x l).1, ⟨0, (parses x l).2.2, by rw [chC, xC, (poolC ..).2]; exact show (0 + 9 + 0 : ℤ) ≤ 10 * 2 by decide⟩, (poolC ..).1, List.forall_mem_singleton.mpr
    ⟨[oA x], [out 1 0 9, out 1 1 0], by
      rintro _ (_ | ⟨_, _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩⟩)
      exacts [⟨H_len _, rfl, rfl, by simp [oA, ntA], Nat.two_pow_pos 8, show 10 < 2 ^ 51 by decide⟩, fits _ _ _ (by decide) (by decide), fits _ _ _ (by decide) (by decide)],
    List.nodup_singleton _, List.forall_mem_singleton.mpr ⟨⟨0, Nat.one_pos, bornC x⟩, by rw [show c0.ix (xC x).l = 0 from Nat.zero_div 16]; exact .head _⟩, rfl, rfl⟩, h⟩
theorem seat {ok Y e} (l : e.length = 32) (h : ok Y e) : Seat ok c0 (bsC (kp Y) e) (chC (kp Y)) := List.forall_mem_singleton.mpr
  ⟨oA _, acct _, 0, by decide, Y, _, ⟨Nat.two_pos, 0, by decide, .inl rfl⟩, rfl, rfl, (List.take_left' l).symm ▸ h⟩
include fl in
/-- No approval at all. -/
theorem skip_fails (D) (h : FactC .pad) : ¬ Spend (ward W D fun _ _ _ => True) := fun s =>
  pad_fails (W := ward W D _) fl h (fun r g => ward_acc fl D _ _ _ r g rfl trivial) (theft s)
/-- A seat and an ideal approval under SOME key z (32 bytes of the header), not linked to the seat's word. -/
theorem nolink_fails (D) (X : World (ward W D (Seat fun _ z => z.length = 32)) 1) (e : X = mute (W := ward W D _) fl fun Y => (bsC (kp (Y 0)) (zero 32), clC (kp (Y 0))))
    (s : X.pr 6 (fun P _ => Slack (W.hm P.files) P.Y) ≤ 1 / 4) (p : X.pr 6 (fun P _ => ¬ FactC (kp (P.Y 0))) ≤ 1 / 4) :
    ¬ Spend (ward W D (Seat fun _ z => z.length = 32)) := fun h =>
  mute_bite (W := ward W D _) fl (fun Y => kp (Y 0)) (fun _ => .inr ⟨0, rfl⟩) le_rfl (fun r g _ => ward_acc fl D _ _ _ r g rfl (seat rfl rfl)) X e s p (theft h)
/-! The thief presses once, on another txid, and reads z in message 2. -/
def w0 (n) : Wd n := ⟨zero n, by simp [zero]⟩
def q0 : Req 1 := ⟨0, 0, w0 _, w0 _, if sC.m = zero 32 then ⟨le 32 1, rfl⟩ else w0 _, w0 _⟩
theorem q0_m : q0.m.1 ≠ sC.m := by
  unfold q0; split
  · rename_i h; rw [h]; decide
  · rename_i h; exact fun e => h e.symm
def loot (Y v : Str) : List Str × Claims := if v.length = 32 ∧ vk v = Y then (bsC (kp Y) v, clC (kp Y)) else ([], ⟨[], [], [], []⟩)
def thief : World W 1 := ⟨c0, fl, fun _ Y => .press q0 fun y => .out (loot (Y 0) y[1]!), 17, 2 ^ 20⟩
def Says (n : ℕ) (k : Keys 1) (v : Str) : Prop := ∃ a b c s, v = if n < 5 then ((W.dev fl).core (k 0).1 q0.k s).2.1 a else
  ((W.dev fl).expand (lk (W.hm fl) q0.k (wrd n k 0)) a b c s).1
theorem thief_runs (n r k σ) (ω : Tape 17) : (∃ v, Says fl n k v ∧ (pl (thief fl) n r k σ).out (.ofFn ω) = loot (wrd n k 0) v) ∧
    ∀ m, (pl (thief fl) n r k σ).Marks ω m → m.m = q0.m :=
  runs_out (E := fun o => ∃ v, Says fl n k v ∧ o = loot (wrd n k 0) v) (M := fun m => m.m = q0.m)
    (show Runs _ _ 17 (.ask [] none fun _ => press (W.dev fl) n (W.hm fl) (k 0).1 (k 0).2.1 (wrd n k 0) (σ q0) q0 fun y => .done (loot (wrd n k 0) y[1]!)) from
      .ask nofun fun _ => Runs.press (j := 0) (fun _ => id) fun y h => .done (Exists.intro y[1]! (And.intro h rfl))) ω
theorem thief_one (n) (acc : ∀ r g z, z.length = 32 → W.run c0 fl r g (bsC (kp (vk z)) z) ≠ none)
    (h : ∀ k v, Says fl n k v → v.length = 32 ∧ vk v = wrd n k 0) : (thief fl).thf n = 1 := pr_one _ n fun r k σ ω => by
  obtain ⟨⟨v, s, o⟩, m⟩ := thief_runs fl n r k σ ω
  exact thfC rfl (o.trans (if_pos (h k v s))) (h k v s).1 (fun g => (h k v s).2 ▸ acc r g v (h k v s).1)
    (.inr ⟨0, wrd_len n k 0, rfl, fun x i => m x i ▸ q0_m⟩)
theorem thief_thf {n r k σ} {ω : Tape 17} (t : (pl (thief fl) n r k σ).Thf ω) : ∃ v, Says fl n k v ∧ v.length = 32 ∧ vk v = wrd n k 0 := by
  obtain ⟨⟨v, s, o⟩, -⟩ := thief_runs fl n r k σ ω
  refine ⟨v, s, by_contra fun a => ?_⟩
  have := t.2
  rw [o, loot, if_neg a] at this
  obtain ⟨_, ⟨⟩, _⟩ := (this _ rfl _ rfl).2
def leak (x : Str → Str) : Device := ⟨fun z _ _ => (fun _ => [], fun _ => z, fun _ _ => []), fun _ => [], fun pc _ _ _ _ => (x pc, [], [])⟩
section
variable {fl} (acc : ∀ r g z, z.length = 32 → W.run c0 fl r g (bsC (kp (vk z)) z) ≠ none)
include acc
theorem low {x} (d : W.dev fl = leak x) {n} (l : n < 5) : (thief fl).thf n = 1 :=
  thief_one fl n acc fun k v ⟨_, _, _, _, e⟩ => by
    rw [if_pos l, d] at e; rw [show v = (k 0).1.1 from e]; exact ⟨(k 0).1.2, (if_pos (by omega)).symm⟩
/-- A device that prints z: three gaps are 0, so the clause fails unless Shade, slack or a pair is likely on a run of 16 calls. -/
theorem leak_bite (d : W.dev fl = leak fun _ => []) (h : 2 * (thief fl).pr 3 Play.Shade + (thief fl).pr 6 (fun P _ => Slack (W.hm P.files) P.Y) +
    (thief fl).short 6 + (thief fl).wide 6 true ≤ 1 / 2) : ¬ Theft W := fun s => by
  have z : ∀ n, 5 ≤ n → (thief fl).thf n = 0 := fun n l => pr_zero _ n fun r k σ ω t => by
    obtain ⟨v, ⟨_, _, _, _, e⟩, a, -⟩ := thief_thf _ t
    rw [if_neg (by omega), d] at e; rw [show v = [] from e] at a; cases a
  have := s 1 (thief fl) (Nat.two_pow_pos 20)
  rw [World.gaps, low acc d (n := 0) (by decide), low acc d (n := 1) (by decide), low acc d (n := 2) (by decide), low acc d (n := 3) (by decide),
    low acc d (n := 4) (by decide), z 5 (by decide), z 6 (by decide), show ((thief fl).T : ℝ) = (17 : ℕ) from rfl,
    show ((thief fl).N : ℝ) = (2 ^ 20 : ℕ) from rfl] at this
  norm_num at this; linarith
omit acc in
/-- A limit of the statement: with the same device and an expand that searches, the thief wins, and the last gap pays for it. -/
noncomputable def seek (hm pc : Str) : Str := if h : ∃ z, z.length = 32 ∧ lk hm q0.k (vk z) = pc then h.choose else []
theorem seek_hole (d : W.dev fl = leak (seek (W.hm fl))) (inj : ∀ z z', lk (W.hm fl) q0.k (vk z) = lk (W.hm fl) q0.k (vk z') → vk z = vk z') :
    (thief fl).thf 0 = 1 ∧ 1 ≤ |(thief fl).thf 5 - (thief fl).thf 6| + (thief fl).pr 6 fun P _ => Slack (W.hm P.files) P.Y := by
  refine ⟨low acc d (by decide), ?_⟩
  have a : (thief fl).thf 6 ≤ _ := pr_le _ 6 (E' := fun P _ => Slack (W.hm P.files) P.Y) fun r k σ ω t =>
    let ⟨v, _, l, e⟩ := thief_thf _ t; ⟨0, zero 32, zero 32, rfl, rfl, .inl ⟨v, l, congrArg (lk (W.hm fl) (zero 32)) e.symm⟩⟩
  have b := thief_one fl 5 acc fun k v ⟨_, _, _, _, e⟩ => by
    have y : wrd 5 k 0 = vk (k 0).1 := if_pos (by decide)
    rw [if_neg (by decide), d, y] at e
    have x : ∃ z, z.length = 32 ∧ lk (W.hm fl) q0.k (vk z) = lk (W.hm fl) q0.k (vk (k 0).1) := ⟨_, (k 0).1.2, rfl⟩
    rw [show v = x.choose from e.trans (dif_pos x), y]
    exact ⟨x.choose_spec.1, inj _ _ x.choose_spec.2⟩
  rw [b]; linarith [le_abs_self (1 - (thief fl).thf 6)]
end
/-- The ideal warden that asks for the key of the seat's word takes these blocks. -/
noncomputable def link (W : Warden) (D : Device) := ward W D (Seat fun Y z => vk z = Y)
theorem link_acc (D r g z) (l : z.length = 32) : (link W D).run c0 fl r g (bsC (kp (vk z)) z) ≠ none :=
  (ward_acc fl D _ _ _ r g l (seat (ok := fun Y z => vk z = Y) l rfl)).trans_ne (Option.some_ne_none _)
theorem leak_fails {fl : (link W (leak fun _ => [])).Files} (h : 2 * (thief fl).pr 3 Play.Shade + (thief fl).pr 6 (fun P _ => Slack (W.hm P.files) P.Y) +
    (thief fl).short 6 + (thief fl).wide 6 true ≤ 1 / 2) : ¬ Spend (link W (leak fun _ => [])) := fun s => leak_bite (link_acc (W := W) fl _) rfl h (theft s)
/-- A limit of the statement: if the files name the empty matrix, the clause on theft is free for every program with a key. -/
theorem lk_nil (k Y Y') : lk [] k Y = lk [] k Y' := by
  have : ∀ i x, phi (F.word [] i) * x = 0 := fun i x => by
    rw [show F.word [] i = 0 by simp [F.word, lane, val]; rfl, ← phiE_apply, map_zero]; exact zero_mul x
  unfold lk; simp only [this]
theorem nil_hole {U} (X : World W (U + 1)) (h : W.hm X.files = []) : X.thf 0 ≤ X.gaps := by
  have : X.pr 6 (fun P _ => Slack (W.hm P.files) P.Y) = 1 := pr_one X 6 fun _ _ _ _ =>
    ⟨0, zero 32, zero 32, rfl, rfl, .inl ⟨zero 32, rfl, by show lk (W.hm X.files) _ _ = lk (W.hm X.files) _ _; rw [h]; exact lk_nil ..⟩⟩
  rw [World.gaps, this]
  linarith [pr_le1 X 0 Play.Thf, pr_nn X 3 Play.Shade, abs_nonneg (X.thf 1 - X.thf 2), abs_nonneg (X.thf 3 - X.thf 4), abs_nonneg (X.thf 5 - X.thf 6),
    show X.thf 0 = X.pr 0 Play.Thf from rfl]
end ByteValidator.PlantedCases
#print axioms ByteValidator.PlantedCases.skip_fails
#print axioms ByteValidator.PlantedCases.cap_fails
#print axioms ByteValidator.PlantedCases.nolink_fails
#print axioms ByteValidator.PlantedCases.leak_fails
#print axioms ByteValidator.PlantedCases.seek_hole
#print axioms ByteValidator.PlantedCases.nil_hole
