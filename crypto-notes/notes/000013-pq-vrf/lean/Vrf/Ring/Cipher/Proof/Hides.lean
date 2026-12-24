import Vrf.Ring.Cipher.Proof.Kernels
import Vrf.Ring.Quantum.Proof.Hide.Bridge
import Vrf.Vole.Proof.Quantum.CipherMain
/-! # Zero knowledge in the suite Aes -/
noncomputable section
namespace Vrf.Ring
open Classical Common Common.Subgaussian Function Vrf.Vole Vrf.Nizk Vrf.Qrom Vrf.Late Gadget Shape Fintype Setup Hide
open scoped ENNReal
namespace HideAes
section Turn
variable {G Z St P α : Type} {RG : G → Type} {V : Z → Type}
/-- The other calls become points. -/
def turn : (c : Ask G Z St Unit) → Asker (fun _ : Empty => Unit) (Two V RG) St Unit P (c.Reply RG V P)
  | .other c => call (R := Ask.Reply _ (Two V RG) P) (.hash (.inr c))
  | .hash z => call (R := Ask.Reply _ (Two V RG) P) (.hash (.inl z))
  | .prove s u => call (R := Ask.Reply _ (Two V RG) P) (.prove s u)
theorem turn_plays [∀ g, Nonempty (RG g)] [∀ z, Nonempty (V z)] {p : Asker RG V St Unit P α} {q d h n} (c : Counted oracles oracles 1 q d h p)
    (cn : Law.Calls asks p n) : Vole.Plays 1 q d h n (p.via turn) := by
  have ne : ∀ c : Ask G Z St Unit, Nonempty (c.Reply RG V P) := fun | .other _ | .hash _ => inferInstance | .prove .. => ⟨none⟩
  have : Nonempty α := ⟨val (fun _ => Classical.arbitrary _) p⟩
  constructor
  · have played := (playing.1 Unit _ _ _ _ _ 1 q d h).2.2.2.1 p c
    have := playing.2.1 Unit Unit _ _ α α _ _ _ ⟨Unit, fun _ => pure ((), ()), fun c s => (·, s) <$> turn (P := P) c, fun a _ => pure a⟩
      _ _ oracles Late.hashes 1 q d h 1 0 (0 * n) 0 played (fun
        | .other g, s, _ => ⟨turn (.other g), ⟨rfl, le_rfl, fun _ => trivial⟩, rfl⟩
        | .hash g, s, _ => ⟨turn (.hash g), ⟨rfl, le_rfl, fun _ => trivial⟩, rfl⟩)
      (fun _ => Quantum.Lifting.own_of_calls (by intro c hc; cases c <;> first | rfl | exact (hc rfl).elim) (fun
        | .prove s w, l, _ => lawCalls_map _ (show Law.Calls Late.hashes (turn (RG := RG) (V := V) (P := P) (.prove s w)) 0 from ⟨le_rfl, fun _ => trivial⟩)
        | .other _, _, hc | .hash _, _, hc => (hc rfl).elim) cn _) fun _ _ => trivial
    have := ((playing.1 Unit _ _ _ _ _ _ _ _ _).2.2.2.2 _ this).1 ()
    simp only [one_mul, zero_mul, zero_add] at this
    convert this using 2 with c c
    · cases c <;> rfl
    · cases c <;> rfl
    · simp only [Quantum.Code.run, serve_still, pure_bind, bind_map_left]
      exact (bind_pure _).symm
  · refine calls_via_one (fun c => ?_) cn
    cases c <;> exact ⟨le_rfl, fun _ => trivial⟩
theorem turn_law {A : Type} (side : Table RG) (rep : A → Option P) (see : Notes St A → Table V) (sv) (p : Asker RG V St Unit P α) (l) :
    lawWith (counter (fun _ => ()) False rep (fun l => Math.join (see l) side) sv) (p.via turn) l = lawWith (counter side False rep see sv) p l := by
  rw [lawWith_via]
  congr 1; funext c l
  cases c <;> exact lawWith_call ..
theorem law_tables {Q Q' Ω Ω' : Type} {R : Q → Type} {R' : Q' → Type} (μ : PMF Ω) (t : Ω → Table R) (μ' : PMF Ω') (t' : Ω' → Table R')
    (p : Prog _ (Two R R') α) : (Core.beside (Core.table μ t) (Core.table μ' t')).law p = μ.bind fun ω => μ'.bind fun ω' => fixed (Math.join (t ω) (t' ω')) p := by
  have one (ω ω') : (lawWith (Core.beside (Core.table μ t) (Core.table μ' t')).answer p (ω, ω')).map Prod.fst = fixed (Math.join (t ω) (t' ω')) p := by
    induction p with
    | ret a => exact PMF.pure_map _ _
    | draw d k ih => exact (PMF.map_bind ..).trans (congrArg d.bind (funext ih))
    | ask z k ih => cases z <;> exact (congrArg _ ((congrArg (PMF.bind · _) (PMF.pure_map ..)).trans (PMF.pure_bind ..))).trans (ih _)
  refine ext_mean fun φ => ?_
  have two (ω ω') := congrArg (mean · φ) (one ω ω')
  simp only [Env.law, Core.beside, Core.table, mean_bind, mean_map] at two ⊢
  simp only [two]
theorem mix {Ω : Type} (μ : PMF Ω) {f g : Ω → ℝ≥0∞} (hf : ∀ ω, f ω ≤ 1) (hg : ∀ ω, g ω ≤ 1) {c : ℝ}
    (h : ∀ ω, |(f ω).toReal - (g ω).toReal| ≤ c) : |(mean μ f).toReal - (mean μ g).toReal| ≤ c := by
  obtain ⟨ω, -⟩ := μ.support_nonempty
  simpa using mix_le μ (b := fun _ => 0) hf hg (fun _ => zero_le) ((abs_nonneg _).trans (h ω)) le_rfl (k := 0) fun ω => by simpa using h ω
end Turn
attribute [local implicit_reducible] Vole.hashed hashedFaker wholeOps wholeFaker wholeTree Vole.digests Vole.plain Setup.digests kinds Setup.blocks
variable {S : Setup} {ℓ : S.Lanes} {X M : Type} (u : S.Outputs ℓ X M) (a : S.Aes X M) (far : Blocked ℓ X M) (x : (b : S.Hash ℓ X M) → u.E b)
  (E' : S.z.D → Equiv.Perm S.Seed)
def one28 (E : Cip S) : Table fun _ : S.Seed × Bool × S.Seed => S.Seed := fun z => Core.both (E (z.1, ())) z.2
/-- All oracles of the suite. -/
def tables (E : Cip S) (T : Slate ℓ X M) : Table (Aes.Ans u) :=
  Math.join (codeOf u (blockOf far T) x) (Math.join (one28 E) fun z => Core.both (E' z.1) z.2)
theorem val_plain (E T) {y : S.Hash ℓ X M} (n : ¬ ciphered y) : val (tables u far x E' E T) (a.run u y) = (hashedModel far).tab T y := by
  have : a.run u y = up ((S.blocks ℓ X M u).run y) := by rcases y with _ | _ | ⟨y, _⟩ <;> first | rfl | cases y <;> first | rfl | exact (n trivial).elim
  rw [this, up, val_via]; exact val_run u _ x y
theorem all_ok {Z ι α : Type} {V : Z → Type} {_ : Fintype ι} (f : ι → Prog Z V α) :
    (∀ g, val g (all f) = fun i => val g (f i)) ∧ ((∀ i, NoDraw (f i)) → NoDraw (all f)) := ⟨fun g => val_all g f, noDraw_all⟩
theorem run_chi (h p) : a.run u (.rest ⟨.chi h, p⟩) = all fun k => a.toK <$> aes256 u h (a.weight k) := by rw [Aes.run]
theorem run_one (h p) : a.run u (.rest ⟨.one h, p⟩) = (fun y => (fun r k => a.toK (y (r, k)), ())) <$> all fun x => aes256 u h (a.line x) := by rw [Aes.run]
theorem val_ciphered {E₁ E₂ T T'} {y : S.Hash ℓ X M} (c : ciphered y) (e : (∀ σ p, ¬ Pt.isTree (S := Sh S X M) σ p ∨ ∀ h, y ≠ .rest ⟨p, h⟩) ∨ E₁ = E₂) :
    val (tables u far x E' E₁ T) (a.run u y) = val (tables u far x E' E₂ T') (a.run u y) := by
  rcases y with _ | _ | ⟨y, h⟩ <;> try exact c.elim
  cases y with
  | node σ p s => obtain rfl := e.resolve_left fun e => (e σ (.node σ p s)).elim (· rfl) (· h rfl); rfl
  | leaf σ i j s =>
    obtain rfl := e.resolve_left fun e => (e σ (.leaf σ i j s)).elim (· rfl) (· h rfl)
    exact (val_map ..).trans (Eq.trans (by rw [val_all, val_all]; rfl) (val_map (tables u far x E' E₁ T') ..).symm)
  | one => exact (val_map ..).trans (Eq.trans (by rw [val_all, val_all]; rfl) (val_map (tables u far x E' E₂ T') ..).symm)
  | chi => rw [run_chi]; exact ((all_ok _).1 _).trans (Eq.trans (by simp only [val_map]; rfl) ((all_ok _).1 _).symm)
  | _ => exact c.elim
def model (E : Cip S) : Model ℓ X M where
  tab T y := val (tables u far x E' E T) (a.run u y)
  mix := (hashedModel far).mix
  salt T b d := (val_plain u a far x E' E T (y := .outer (.inl b) d) id).trans ((hashedModel far).salt T b d)
  plain T y h c n := (val_plain u a far x E' E T c).trans ((hashedModel far).plain T y h c n)
  own _ _ _ c _ := val_ciphered u a far x E' c (.inr rfl)
theorem clan : Clan a (model u a far x E') := by
  refine ⟨fun E T => ⟨fun σ p s => (Model.pts_rest _ T (.node σ p s) trivial).trans rfl, fun σ i j s => (Model.pts_rest _ T (.leaf σ i j s) trivial).trans ?_⟩,
    fun E₁ E₂ T z n => ?_, fun _ _ => rfl⟩
  · exact (val_map ..).trans (congrArg _ (val_all ..))
  · by_cases c : single z
    · rw [Model.pts_rest _ T z c, Model.pts_rest _ T z c]
      by_cases e : ciphered (Hide.rest (ℓ := ℓ) z c)
      · exact val_ciphered u a far x E' e (.inl fun σ p => (Classical.em _).symm.imp_right fun t _ q => n σ (by cases q; exact t))
      · exact (val_plain u a far x E' _ T e).trans (val_plain u a far x E' _ T e).symm
    · cases z with
      | salt => exact (Model.pts_salt ..).trans (Model.pts_salt (model u a far x E' E₂) ..).symm
      | first s => cases s; exacts [(Model.pts_first ..).trans (Model.pts_first (model u a far x E' E₂) ..).symm, (c trivial).elim]
      | _ => exact (c trivial).elim
/-- The suite's calls at the desk. -/
def askAes : (z : _) → Hide.Player ℓ X M (fun _ : S.Seed × Bool × S.Seed => S.Seed) (Aes.Ans u z)
  | .inl y => askCall u far x y
  | .inr (.inl c) => call (R := Ask.Reply _ _ _) (.other c)
  | .inr (.inr c) => pure (Core.both (E' c.1) c.2)
theorem askAes_reads (m z) : Reads oracles m (askAes u far x E' z) 1 := by
  rcases z with y | c | c
  exacts [askCall_reads u far x m y, ⟨rfl, Bool.toNat_le _, fun _ => trivial⟩, trivial]
theorem tables_eq (E T) : tables u far x E' E T = codeAt (askAes u far x E') (one28 E) T := funext fun z => by
  rcases z with y | c | c
  exacts [(val_askCall T u far x _ y).symm, rfl, rfl]
structure Calm {Z α : Type} {V : Z → Type} (p : Prog Z V α) : Prop where out : NoDraw p
theorem calm_all {Z ι α β : Type} {V : Z → Type} {_ : Fintype ι} {f : ι → Prog Z V α} (h : ∀ i, NoDraw (f i)) (g : (ι → α) → β) :
    Calm (all f) ∧ Calm (g <$> all f) := ⟨⟨noDraw_all h⟩, ⟨noDraw_map _ (noDraw_all h)⟩⟩
theorem run_calm (y) : Calm (a.run u y) := by
  have : Calm (up ((S.blocks ℓ X M u).run y) : Prog _ (Aes.Ans u) _) :=
    ⟨noDraw_via (fun _ => noDraw_call _) (noDraw_map _ (noDraw_each fun _ => noDraw_call _))⟩
  rcases y with _ | _ | ⟨y, _⟩ <;> try exact this
  cases y with
  | node => exact ⟨fun _ _ => trivial⟩
  | leaf σ i j s => exact (calm_all (f := fun n => aes128 u s (a.leaf σ ⟨i, j⟩ n)) (fun _ _ => trivial) _).2
  | one h => rw [run_one]; exact (calm_all (f := fun x => aes256 u h (a.line x)) (fun _ _ => trivial) _).2
  | chi h => rw [run_chi]; exact (calm_all (f := fun k => a.toK <$> aes256 u h (a.weight k)) (fun _ _ => trivial) id).1
  | _ => exact this
theorem run_still (y) : NoDraw (a.run u y) := (run_calm u a y).out
theorem noDraw_of_reads {Q β : Type} {A : Q → Type} {a o : Q → Bool} {p : Prog Q A β} {k} (h : Reads a o p k) : NoDraw p := by
  induction p generalizing k with
  | ret _ => trivial
  | draw => exact h.elim
  | ask c f ih => exact fun r => ih r (h.2.2 r)
theorem unif_keys (φ : (S.Seed → Equiv.Perm S.Seed) → ℝ≥0∞) : mean (unif _) φ = mean (unif (Cip S)) fun E => φ fun k => E (k, ()) :=
  (mean_unif_congr (Equiv.arrowCongr (Equiv.prodUnique S.Seed Unit) (.refl _)) φ).symm
section
variable [Fintype (Spot ℓ X M)] {B : Type} [Fintype B]
/-- The chance to win at the desk, over AES-128. -/
def mixed (p : Hide.Player ℓ X M (fun _ : S.Seed × Bool × S.Seed => S.Seed) Prop) (f : Cip S → Slate ℓ X M → Req S X M → PMF (Rec ℓ X M)) : ℝ≥0∞ :=
  mean (unif (Cip S)) fun E => mean (play (one28 E) False (pi Spot.law) (f E) p) fun r => ind r.1
variable {a}
attribute [-instance] instDecidableEqSum instDecidableEqProd instBEqProd in
theorem mixed_eq (κ : Count a B) (p : Hide.Player ℓ X M (fun _ : S.Seed × Bool × S.Seed => S.Seed) Prop) (f) : mixed p f = mean (pi Spot.law) fun T => mean (unif (grid κ).Cip) fun E =>
    mean (Grid.Kers.seen (F := grid κ) (fun _ : Empty => ()) (·.reply) (view · T) (p.via turn) (f · T) E) fun r => ind r.1 := by
  simp only [mixed, play, mean_bind, desk_eq]
  rw [mean_comm]
  exact congrArg _ (funext fun T => (mean_unif_any ..).trans (congrArg _ (funext fun E => congrArg (mean · _) (turn_law ..).symm)))
theorem stuck_eq (κ : Count a B) : (mean (@unif _ (grid κ).finP (grid κ).neP) fun P => ind (found X M P.1 = none)).toReal = S.stuck X M := by
  refine congrArg _ ((mean_unif_any _ inferInstance _).trans ((mean_unif_prod fun P : Plan S × κ.Rest => ind (found X M P.1 = none)).trans ?_))
  simp only [mean_const]; exact mean_ind ..
attribute [-instance] instDecidableEqSum instDecidableEqProd instBEqProd in
theorem middle (hS : S.G.Exact) {m : Cip S → Model ℓ X M} (fam : Clan a m) (hb : S.z.binds = false) (hβ : LinearIndependent (ZMod 2) S.β)
    (ev : ∀ i, (unif _).map (a.cut i) = unif _) (κ : Count a B) (μ : ℕ) {p q d h n} (c : Counted oracles oracles 1 q d h p) (cn : Law.Calls asks p n) :
    |(mixed p fun E => freshReal (m E)).toReal - (mixed p fun E => freshSim (m E)).toReal| ≤ √(Core.work q d h * a.load (card B) μ) +
      n * (a.clash (card B) μ + S.stuck X M) + (a.hidden * n).choose (μ + 1) / card S.Seed ^ μ + n.choose (μ + 1) / card B ^ μ := by
  rw [mixed_eq κ, mixed_eq κ]
  refine mix _ (fun _ => mean_le _ fun _ _ => mean_ind_le_one ..) (fun _ => mean_le _ fun _ _ => mean_ind_le_one ..) fun T => ?_
  have := Grid.Kers.planting (x := kers hS fam hb hβ κ T μ) (fun _ : Empty => ()) (·.reply) (view · T) (turn_plays c cn)
  rw [show (kers hS fam hb hβ κ T μ).mids = _ from funext (mids_eq fam), show (kers hS fam hb hβ κ T μ).sims = _ from funext (sims_eq fam ev),
    Nat.cast_one, one_mul] at this
  rw [← stuck_eq κ]
  exact this
theorem three (hS : S.G.Exact) {m : Cip S → Model ℓ X M} (fam : Clan a m) (hb : S.z.binds = false) (hβ : LinearIndependent (ZMod 2) S.β)
    (ev : ∀ i, (unif _).map (a.cut i) = unif _) (κ : Count a B) (μ : ℕ) {p q d h n} (c : Counted oracles Late.hashes 1 q d h p)
    (c' : Counted oracles oracles 1 q d h p) (cn : Law.Calls asks p n) :
    |(mixed p fun E => (realRun (m E)).old).toReal - (mixed p fun E => (simRun (m E)).old).toReal| ≤ a.hideErr (card B) μ (Core.work q d h) n := by
  have le {β} (ν : PMF (Prop × β)) : (mean ν fun r => ind r.1) ≤ 1 := mean_ind_le_one ..
  have hp : Late.Plays 1 q d h p := by unfold Late.Plays; convert c using 2 with x x <;> cases x <;> rfl
  have k₁ : |(mixed p fun E => (realRun (m E)).old).toReal - (mixed p fun E => freshReal (m E)).toReal| ≤ _ :=
    mix _ (fun _ => le _) (fun _ => le _) fun E => real_ends hb _ (one28 E) hp cn
  have k₃ : |(mixed p fun E => (simRun (m E)).old).toReal - (mixed p fun E => freshSim (m E)).toReal| ≤ _ :=
    mix _ (fun _ => le _) (fun _ => le _) fun E => sim_ends hb _ (one28 E) hp cn
  have k₂ := middle hS fam hb hβ ev κ μ c' cn
  rw [Nat.cast_one, one_mul] at k₁ k₃
  have chain {a b c d x y : ℝ} (h₁ : |a - b| ≤ x) (h₂ : |b - c| ≤ y) (h₃ : |d - c| ≤ x) : |a - d| ≤ y + 2 * x := by
    rw [abs_le] at *; constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2]
  exact chain k₁ k₂ k₃
theorem top {Q : Type} {R : Q → Type} (side : Table R) (p : Prog _ (Two R (Aes.Ans u)) Prop) :
    (mean (pi Spot.law) fun T => mean (fixed (codeOf u (blockOf far T) x) (Core.Proof.inline (Core.beside (Core.idealCipher S.Seed S.Seed)
      (Core.idealCipher S.z.D S.Seed)) (p.via (Math.fill side)))) ind) = mean (unif _) fun E' => mean (unif (Cip S)) fun E => mean (pi Spot.law) fun T =>
      mean (fixed (Math.join side (codeAt (askAes u far x E') (one28 E) T)) p) ind := by
  simp only [fixed_inline, Core.idealCipher, law_tables, mean_bind, Math.fixed_fill, unif_keys, ← tables_eq]
  rw [mean_comm]
  conv_lhs => enter [2, E]; rw [mean_comm]
  rw [mean_comm]; rfl
omit [Fintype (Spot ℓ X M)] in
theorem run_at (E T y) : val (codeAt (askAes u far x E') (one28 E) T) (a.run u y) = (model u a far x E' E).tab T y := tables_eq u far x E' E T ▸ rfl
omit [Fintype (Spot ℓ X M)] in
theorem real_at [Fintype X] {W₀} (hS : S.G.Exact) (hβ : LinearIndependent (ZMod 2) S.β) {G : Type} {RG : G → Type} (side) (A : (a.scheme u W₀).Wants RG _ Prop) (E T) :
    mean (fixed (Math.join side (codeAt (askAes u far x E') (one28 E) T)) (A.via (a.scheme u W₀).proving)) ind = mean (lawWith (desk (one28 E) False T
      ((realRun (model u a far x E' E)).old T)) (player W₀ (a.run u) side (askAes u far x E') A) []) fun r => ind r.1 :=
  real_desk (askAes_reads u far x E' Late.hashes) (run_still u a) (run_at u far x E' E T) hS hβ A
omit [Fintype (Spot ℓ X M)] in
theorem sim_at [Fintype X] {W₀} {G : Type} {RG : G → Type} (side) (A : (a.scheme u W₀).Wants RG _ Prop) (E T) :
    mean (fixed (Math.join side (codeAt (askAes u far x E') (one28 E) T)) (Prod.fst <$> A.serve (a.told u W₀).host ([], []))) ind =
      mean (lawWith (desk (one28 E) False T ((simRun (model u a far x E' E)).old T)) (player W₀ (a.run u) side (askAes u far x E') A) []) fun r => ind r.1 :=
  sim_desk (askAes_reads u far x E' Late.hashes) (run_still u a) (run_at u far x E' E T) (query := (a.told u W₀).query)
    (fun l z => by
      rw [← tables_eq, ← tables_eq]
      rcases z with y | z
      · refine Eq.trans ?_ (congrArg PMF.pure (val_query (model u a far x E' E) T u far x l y))
        rw [← fixed_eq_val _ (noDraw_of_reads (query_reads u (o := Sum.isRight) (.inl fun _ => rfl) _ y))]
        exact (congrArg _ (via_via ..)).trans (Math.fixed_via _ _ _ (fun c => by cases c <;> rfl) _)
      · rfl) A
theorem at_tables [Fintype X] {W₀} (hS : S.G.Exact) (hb : S.z.binds = false) (hβ : LinearIndependent (ZMod 2) S.β)
    (ev : ∀ i, (unif _).map (a.cut i) = unif _) (κ : Count a B) (μ : ℕ) {G : Type} {RG : G → Type} (side) {A : (a.scheme u W₀).Wants RG _ Prop} {q d h n}
    (hA : A.Fits _ q d h n) : let w (p) := (mean (unif (Cip S)) fun E => mean (pi Spot.law) fun T =>
      mean (fixed (Math.join side (codeAt (askAes u far x E') (one28 E) T)) p) ind).toReal
    |w (A.via (a.scheme u W₀).proving) - w (Prod.fst <$> A.serve (a.told u W₀).host ([], []))| ≤ a.hideErr (card B) μ (Core.work q d h) n := by
  intro w
  have ne (g) : Nonempty (RG g) := ⟨side (.inr g)⟩
  have cnt (m) (hm) := player_counted (W₀ := W₀) (run := a.run u) (side := side) (ask := askAes u far x E') (B := A) (m := m) hm (askAes_reads u far x E' _) hA
  have a₁ := real_at u far x E' hS hβ side A
  have a₂ := sim_at u far x E' side A
  refine le_of_eq_of_le (congrArg abs (congrArg₂ (· - ·)
    (congrArg ENNReal.toReal (congrArg (mean _) (funext fun E => (congrArg _ (funext (a₁ E))).trans (mean_bind ..).symm)))
    (congrArg ENNReal.toReal (congrArg (mean _) (funext fun E => (congrArg _ (funext (a₂ E))).trans (mean_bind ..).symm))))) ?_
  exact three hS (clan u a far x E') hb hβ ev κ μ (one_mul h ▸ (cnt Late.hashes fun _ => rfl).1) (one_mul h ▸ (cnt oracles fun _ => rfl).1)
    (cnt oracles fun _ => rfl).2
end
end HideAes
open HideAes
theorem aesHides : AesHides := by
  intro S ℓ X M _ W₀ u a B _ μ hS hβ hb ⟨ev, Rest, Ctr, pt, blk, ctr, hc⟩ G RG E A q d h n hE hA
  let κ : Count a B := ⟨Rest, Ctr, pt, blk, ctr, fun σ => (hc σ).1, fun σ => (hc σ).2⟩
  have := @Fintype.ofFinite _ (finite_spot (ℓ := ℓ) (X := X) (M := M))
  refine at_side _ hE _ fun side => ?_
  simp only [Aes.ideal, Env.Pr, ← Core.Proof.law_inline (Env.random _)]
  refine Hide.split u fun far x => ?_
  rw [top, top]
  exact mix _ (fun _ => mean_le _ fun _ _ => mean_le _ fun _ _ => mean_ind_le_one ..) (fun _ => mean_le _ fun _ _ => mean_le _ fun _ _ => mean_ind_le_one ..)
    fun E' => at_tables u far x E' hS hb hβ ev κ μ side hA
end Vrf.Ring
