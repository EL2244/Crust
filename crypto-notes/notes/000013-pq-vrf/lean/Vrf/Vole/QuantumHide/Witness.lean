import Vrf.Vole.QuantumHide.Main
import Vrf.Vole.Witness.HideFresh
import Vrf.Qrom.Witness.Trees
/-! # Zero knowledge against quantum queries: instances, pins, and what breaks it -/
noncomputable section
namespace Vrf.Vole.QHide
open Classical Common Common.Subgaussian Gadget Shape Fintype Nizk Qrom Witness
open Vrf.Qrom.Normal.Trees.Witness (finite_pt exists_formed)
open scoped ENNReal
attribute [local implicit_reducible] hashed hashedFaker

/-! ## The premises hold together -/
abbrev Long := Bits (Fin 256)
@[reducible] def form (z : Sizes) (co : Coins z.Key z.Sent) (sa : Salting Unit z.Sent z.Salt) : LeanForm :=
  { G, Tail := Fin 8, Pad := Empty, Com := Bits (Fin 136), dm := 8, ln := 4, z, co, t := 1, Head := Fin 128, R := rel, sa }
/-- The choices of lean.py. -/
abbrev py := form (sizes (2 ^ 48 / 9)) (.derived ()) .hashed
/-- Nine trees and 112 bits, labels that cover the commitments, and coins under a 256-bit key. -/
@[reducible] def keyed (D : Type) [Fintype D] [Nonempty D] (sa : Salting Unit Unit Long) : LeanForm :=
  form ⟨Long, Unit, D, Long, 2 ^ 32, 2 ^ 48 / 9, 2 ^ 64, true, true⟩ (.keyed () 0) sa
theorem fine (D) [Fintype D] [Nonempty D] (sa) : (keyed D sa).Fine := ⟨Crt.exact_9_112, graded, @finite_pt _ _ _ (inferInstanceAs (Finite Unit))
  (inferInstanceAs (Finite Unit)) (inferInstanceAs (Finite Unit)) inferInstance (inferInstanceAs (Finite (Option _))), trivial⟩
theorem valid {G : Type} {RG : G → Type} : Wits.Valid (S := py.S) (R := py.R) (RG := RG) fun _ => pure (some (1, (), fun _ _ => ())) :=
  fun _ => ⟨trivial, fun _ e => by cases e; exact ⟨holds, fun _ e => one_ne_zero (congrFun e (0 : Fin 128))⟩⟩
abbrev All := Script (S := py.S) py.R Long
instance : Fintype py.S.First := haveI : Fintype py.S.Fix := inferInstance; inferInstance
instance : Fintype All :=
  haveI : Fintype (Option ((Fin 4 → G.K) × (Fin 4 → G.K) × Unit)) := inferInstance
  haveI : Fintype (Option ((Fin 8 → G.K) × G.K)) := inferInstance
  inferInstanceAs (Fintype ((Unit × Long × py.S.First × Unit) × Option ((Fin 4 → G.K) × (Fin 4 → G.K) × Unit) ×
    (Fin 1 → Option Unit) × Option ((Fin 8 → G.K) × G.K)))
instance : Nonempty All := ⟨(((), 0, (0, 0, 0), ()), none, fun _ => none, none)⟩
def named : Unit × Unit ↪ Long := ⟨fun _ => 0, fun _ _ _ => Subsingleton.elim ..⟩
/-- The salt names the statement, and the transcript runs. -/
theorem lean_runs : (keyed All (.direct named)).QHides (running (S := py.S) py.R _ (.refl _)) id rfl false fun stuck W n _ =>
    √(W * (1 / 2 ^ 128 + stuck)) + 2 * (n * stuck) + √(W / 2 ^ 256) := by
  have := leanRuns (keyed All (.direct named)) (.refl _) (fine ..) rfl
  simp only [meet, Coins.load, add_zero, bits, card_fin, mul_one_div] at this
  rw [max_eq_left (by norm_num)] at this
  exact this
/-- A hashed salt and digests, with the figures of LeanSizes. -/
theorem lean_digests : (keyed Long .hashed).QHides (digests (S := py.S) py.R _) id rfl true (fun stuck W n W' =>
      salted (2 ^ 128) ((keyed Long .hashed).spread 128) ((keyed Long .hashed).fibre 128) (1 / 2 ^ 256) stuck W n (W' ^ 2 / 2 ^ 256) +
        chained 3 (2 ^ 256) W n) ∧ (keyed Long .hashed).spread 128 ≤ 1 / 2 ^ 252 ∧ (keyed Long .hashed).fibre 128 ≤ 1 / 2 ^ 290 := by
  have := (leanSalted (keyed Long .hashed) 128 (fine ..) rfl (by simp [ZMod.card])).2
  simp only [meet, Coins.load, zero_add, bits, card_fin] at this
  exact ⟨this, leanSizes _ (card_fin _) le_rfl (by decide) (by simp [ZMod.card])⟩
theorem stuck_form {z co sa} (C d n) (h1 : z.counters = 2 ^ 32) (h2 : z.num = 2 ^ 48 / 9) (h3 : z.den = 2 ^ 64) : let F := form z co sa
    (leanFaker F.G F.z (R := F.R) (Com := F.Com) (dm := F.dm) (ln := F.ln) C d n F.sa F.co).stuck ≤ 1 / 2 ^ 1044 := by
  have := leanFigure G (sizes z.num) 112 9 0 (by omega) (by omega) (by omega) le_rfl (Crt.exact_sets (9, 112) (by decide)).2.2.1
    rfl h2 rfl (by rw [Fintype.card_fun, ZMod.card, Fintype.card_fin])
  rw [stall, min_eq_left (Nat.succ_le_of_lt card_pos), Nat.cast_succ, Nat.cast_zero, zero_add, one_mul, Vole.valid] at this
  dsimp only at this
  rw [← h1, ← h3] at this
  exact (hashedStuck ..).trans_le this
theorem stuck_le : (keyed Long .hashed).faker.stuck ≤ 1 / 2 ^ 1044 := stuck_form _ _ _ rfl rfl rfl
abbrev Leaf := Σ i, Idx ((Crt.even 11 121).n i)
/-- One tree at 11 groups of 2^11 leaves. -/
@[reducible] def tree : Whole :=
  { Real.whole with z := ⟨Long, Unit, Long, Long, 2 ^ 32, 1, 2 ^ 11, true, true⟩, co := .keyed () 0, sa := .hashed, P := Leaf, tree := (exists_formed Leaf Real.two_le).choose, formed := (exists_formed Leaf Real.two_le).choose_spec }
abbrev Short := (Crt.even 11 121).K × Unit
abbrev Said := Script (S := tree.S) tree.R Short
instance : Fintype tree.S.First := haveI : Fintype tree.S.Fix := inferInstance; inferInstance
instance : Finite Said := inferInstanceAs (Finite (((Crt.even 11 121).K × Short × tree.S.First × Unit) ×
  Option ((Fin 4 → (Crt.even 11 121).K) × (Fin 4 → (Crt.even 11 121).K) × Unit) × (Fin 1 → Option Unit) ×
  Option ((Fin 8 → (Crt.even 11 121).K) × (Crt.even 11 121).K)))
instance : Fintype Said := Fintype.ofFinite _
instance : Nonempty Said := ⟨(((0 : (Crt.even 11 121).K), (0, ()), (0, 0, 0), ()), none, fun _ => none, none)⟩
/-- An attacker with no step. -/
def idle {Q : Type} {A : Q → Type} : Quantum.Attacker Unit Q A Prop := ⟨bare, fun _ => 1, fun _ => .ret True⟩
/-- lean.py's choices meet the premises on derived coins at M = 2^256. -/
theorem derived_fine : py.G.Exact ∧ py.R.Graded (py.dm + 1) ∧ Finite (Pt (S := py.S) py.R py.X) ∧ py.co = .derived () ∧
    py.sa = .hashed ∧ py.z.covers = false ∧ (2 ^ 256 : ℝ) ≤ card py.z.Salt ∧ (2 ^ 256 : ℝ) ≤ card py.z.D ∧
    ∀ {Q : Type} {A : Q → Type} o ok, (idle (A := A)).Meets o ok 0 0 0 :=
  ⟨Crt.exact_9_112, graded, @finite_pt _ _ _ (inferInstanceAs (Finite Unit)) (inferInstanceAs (Finite Unit)) (inferInstanceAs (Finite Unit))
    inferInstance (inferInstanceAs (Finite (Option _))), rfl, rfl, rfl, (bits 256).ge, (bits 256).ge, fun _ _ => ⟨mass_bare, fun _ => trivial⟩⟩

/-! ## Pins -/
variable {S : Shape} {R : Rel S.K S.Wit S.Pad}
/-- The simulator sends what the simulator of the classical theorem sends. -/
theorem keep_fake {Z : Type} {V : Z → Type} (O : Ops R Z V) (F : Faker O) (hn : ∀ σ π, NoDraw (F.note σ π)) (g x) :
    fixed g (Option.map (·.proof) <$> O.keep F x) = fixed g (Option.map (·.π) <$> O.fake F x) := by
  rw [fixed_map g _ (O.fake F x), fixed_eq_lawWith g (O.fake F x)]
  erw [O.parts.2 F x, ← fixed_eq_lawWith]
  rw [← fixed_map, Ops.keep]
  simp only [_root_.map_bind, fixed_bind]
  refine congrArg _ (funext fun r => congrArg _ (funext fun σ => congrArg _ (funext fun P => ?_)))
  rcases F.found P with _ | ⟨i, c⟩
  · rfl
  simp only [_root_.map_bind, fixed_bind, Math.fixed_sample]
  refine congrArg _ (funext fun o => congrArg _ (funext fun d => ext_mean fun φ => ?_))
  simp only [mean_bind]
  rw [mean_comm]
  refine congrArg _ (funext fun s => (mean_congr _ fun _ _ => congrArg (mean · φ) ?_).trans (mean_const ..))
  rcases s with _ | s
  · rfl
  simp only [_root_.map_bind, fixed_bind, fixed_eq_val _ (hn _ _), PMF.pure_bind]
  rfl
variable {X : Space (S := S)} {ζ : Ending X} {κ : Kit R X ζ}
/-- With the key of the form, the real prover is the prover of the protocol. -/
theorem rekeyed_self {T : Trees S (Pt.Ans (R := R) (X := X)) X.Salt} {e C sa r k} (x w) :
    rekeyed (T := T) (e := e) (C := C) (sa := sa) (co := .keyed r k) k x w = (hashed T e C sa (.keyed r k)).prove x w :=
  (congrArg (· <$> _) (funext fun π => by cases π <;> rfl)).trans (id_map _)

/-! ## Broken forms -/
variable [Fintype (Pt R X)] {ε : ℝ}
abbrev Player (κ : Kit R X ζ) := Asker (G := Empty) (fun _ => Unit) (Pt.Ans (R := R) (X := X)) R.St Unit (Proof κ.O) Prop
/-- One request and no query: accept if the garbled bits of the products in T add up to zero. -/
def compares (κ : Kit R X ζ) (s : R.St) (T : Finset S.E) : Player κ :=
  (fun π => ∀ p ∈ π, ∑ e ∈ T, p.garbled e = 0) <$> call (Ask.prove s ())
/-- **With offset zero the games are told apart,** for each ending, if the forms f of some products add up to zero. -/
theorem offset_zero (ok : κ.H.Ok ε) (s say k) {w} (h0 : S.cut w = 0) {T : Finset S.E} (ne : T.Nonempty) (hf : ∑ e ∈ T, S.f e = 0) :
    let wit : Wits R fun _ : Empty => Unit := fun _ => pure (some (w, say))
    1 - κ.F.stuck - 1 / 2 ^ card S.Mask ≤ (rom (.fixed nofun) Pt.law).Pr ((compares κ s T).via (proving wit fun x => ζ.rekeyed k x)) -
      (rom (.fixed nofun) Pt.law).Pr ((κ.tells.simulate κ.co.once (compares κ s T)).via wit.answer) := by
  intro wit
  have real (g : Tab X R) : mean (fixed (Math.join nofun g) ((compares κ s T).via (proving wit fun x => ζ.rekeyed k x))) ind = 1 := by
    rw [compares, via_map, via_call, fixed_map, mean_map]
    erw [fixed_own, Kit.fixed_rekeyed ok g k s (w, say)]
    refine le_antisymm (mean_ind_le_one ..) (le_mean _ fun π h => (ind_pos fun p hp => ?_).ge)
    obtain ⟨r, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    obtain ⟨c, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
    simp only [Kit.given, Kit.rest, val_bind, val_map, Option.mem_def, Option.map_eq_some_iff, Kit.front_val] at hp
    obtain ⟨y, -, rfl⟩ := hp
    simp only [Ops.commit, val_bind, val_pure, val_all, h0, add_zero, add_self2, zero_add]
    exact forms_zero hf _
  have sim (g : Tab X R) : mean (fixed (Math.join nofun g) ((κ.tells.simulate κ.co.once (compares κ s T)).via wit.answer)) ind ≤
      .ofReal κ.F.stuck + (2 ^ card S.Mask : ℝ≥0∞)⁻¹ := by
    have : (κ.tells.simulate κ.co.once (compares κ s T)).via wit.answer =
        (fun m => ∀ p ∈ m.map (·.proof), ∑ e ∈ T, p.garbled e = 0) <$> (own (κ.O.keep κ.F (s, say)) : World (fun _ : Empty => Unit) _ _) := by
      simp only [Ops.Tells.simulate, compares, serve_map, serve_call, Ops.Tells.host, List.find?_nil, Functor.map_map, via_map, via_bind,
        via_call, Wits.answer, _root_.map_bind, wit]
      show (_ <$> Prog.via _ (_ >>= _) : World _ _ _) = _
      rw [via_bind, via_via]
      simp only [via_pure, via_call, bind_pure_comp, Functor.map_map]
      rfl
    rw [this, fixed_map, fixed_own, Kit.fixed_keep ok, mean_map, mean_bind]
    refine mean_le _ fun r _ => ?_
    rw [← Kit.stuck_eq, Kit.mean_drawn, Kit.keepLaw_eq, mean_bind, ← mean_add_const]
    refine mean_mono _ fun P _ => ?_
    rcases κ.found P with _ | ⟨i, c⟩
    · simp
    simp only [Option.elim_some, mean_bind, mean_map]
    exact le_add_left (mean_le _ fun o _ => (mean_mono _ fun d _ => mean_le _ fun l _ => ind_mono fun a => a _ rfl).trans (garbled_rare ne).le)
  rw [rom_pr, rom_pr, pr_side, pr_side]
  simp only [real, mean_const, ENNReal.toReal_one]
  have := ENNReal.toReal_mono (by simp) (mean_le (pi Pt.law) fun g _ => sim g)
  rw [ENNReal.toReal_add (by simp) (by simp), ENNReal.toReal_ofReal (show 0 ≤ κ.F.stuck from ENNReal.toReal_nonneg)] at this
  simp only [ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat] at this
  rw [one_div]; linarith
/-- The page's tables at nine trees and 112 bits meet the premises of offset_zero. -/
theorem offset_zero_met : let F : LeanForm := { Witness.blank with co := .keyed () () }
    F.Fine ∧ (three.Nonempty ∧ ∑ e ∈ three, F.S.f e = 0) ∧ ∀ [Fintype (Pt (S := F.S) F.R F.X)], ∃ κ : Kit (S := F.S) F.R F.X, ∃ ε, κ.H.Ok ε := by
  intro F
  refine ⟨⟨Crt.exact_9_112, ⟨nofun, nofun⟩, @finite_pt _ _ _ (inferInstanceAs (Finite Unit)) (inferInstanceAs (Finite Unit))
    (inferInstanceAs (Finite Unit)) inferInstance (inferInstanceAs (Finite (Option _))), trivial⟩, three_at, ?_⟩
  intro _
  obtain ⟨H, -, -, ok, -⟩ := leanPaths F Crt.exact_9_112 trivial
  exact ⟨digestKit (S := F.S) (X := F.X) (T := F.trees) (.refl _) F.sa F.co H (fun _ _ _ _ => []) ⟨fun _ _ => .none, fun _ _ _ => .none⟩, _, ok⟩
/-- Hash the statement, ask for its proof, and hash it again. -/
def again (κ : Kit R X ζ) (s : R.St) (r : X.Sent) : Player κ := do
  let a ← call (R := Ask.Reply _ _ _) (.hash (.salt s r)); let _ ← call (R := Ask.Reply _ _ _) (.prove s ())
  let b ← call (R := Ask.Reply _ _ _) (.hash (.salt s r)); pure (a = b)
/-- **This simulator needs the finder's term:** it draws the salt anew, which an attacker that hashed the statement first sees. -/
theorem hashed_first (s r y) : let wit : Wits R fun _ : Empty => Unit := fun _ => pure (some y)
    (rom (.fixed nofun) Pt.law).Pr ((again κ s r).via (proving wit (ζ.prove κ.O))) -
      (rom (.fixed nofun) Pt.law).Pr ((resalted κ.tells r (again κ s r)).via wit.answer) = 1 - 1 / card X.Salt := by
  intro wit
  have real (g : Tab X R) : mean (fixed (Math.join nofun g) ((again κ s r).via (proving wit (ζ.prove κ.O)))) ind = 1 := by
    simp only [again, via_bind, via_call, fixed_bind, mean_bind, proving, Math.fixed_call, mean_pure]
    exact (mean_congr _ fun _ _ => (mean_congr _ fun _ _ => (mean_pure ..).trans (ind_pos trivial)).trans (mean_const ..)).trans (mean_const ..)
  have sim (g : Tab X R) : mean (fixed (Math.join nofun g) ((resalted κ.tells r (again κ s r)).via wit.answer)) ind = (card X.Salt : ℝ≥0∞)⁻¹ := by
    simp only [resalted, again, serve_seq, serve_call, anewHost, List.find?_nil, Option.elim_none, _root_.map_bind, via_bind, via_map, via_call,
      fixed_bind, fixed_map, mean_bind, mean_map, Wits.answer]
    refine (mean_pure ..).trans ((mean_pure ..).trans ?_)
    simp only [Option.map_some, via_bind, via_sample, fixed_bind, Math.fixed_sample, mean_bind]
    refine (congrArg _ (funext fun σ => (mean_congr _ fun m _ => (mean_pure ..).trans ?_).trans (mean_const _ (ind (σ = g (.salt s r)))))).trans
      ((mean_ind_eq ..).trans (unif_apply _))
    simp only [List.find?_cons, and_self, decide_true, Option.elim_some]
    exact (mean_pure ..).trans ((mean_pure ..).trans (congrArg ind (propext eq_comm)))
  rw [rom_pr, rom_pr, pr_side, pr_side]
  simp [real, sim]
end Vrf.Vole.QHide
