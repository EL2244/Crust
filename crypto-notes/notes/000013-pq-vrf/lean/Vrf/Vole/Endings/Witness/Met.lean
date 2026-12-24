import Vrf.Vole.Endings.Witness.One
import Vrf.Vole.Endings.Witness.Two
import Vrf.Vole.Endings.Witness.Aes
import Vrf.Vole.Endings.Running
import Vrf.Vole.Statement.EndingsQuantumHide
import Vrf.Vole.CipherSound.Witness.Crate
import Vrf.Vole.Quantum.Witness.Endings
import Vrf.Vole.Sound.Witness.Met
/-! # The premises of the claims for each ending, listed at the sets of lean.py, lean.c and ref.py -/
noncomputable section
namespace Vrf.Vole
open Classical Common Gadget Fintype Vrf.Math Vrf.Ring.Code
theorem fixed_honest {S : Shape} {R : Rel S.K S.Wit S.Pad} (a) : (Outer.fixed R a).Honest :=
  fun _ _ k _ hy => by obtain rfl := (PMF.mem_support_pure_iff ..).1 hy; exact k
theorem bits_pow (F : Form) {c : ℕ} (e : card F.Com = 2 ^ c) (h : 256 ≤ c * F.G.τ) :
    2 ^ 256 ≤ card F.Com ^ F.G.τ ∧ (2 ^ 256 : ℝ) ≤ (card F.Com : ℝ) ^ F.G.τ := by
  have : 2 ^ 256 ≤ card F.Com ^ F.G.τ := by rw [e, ← pow_mul]; exact Nat.pow_le_pow_right two_pos h
  exact ⟨this, by exact_mod_cast this⟩

namespace Real
variable {K W : Type} [Field K] [Fintype W] (w₀ : W)
theorem low_flat : (low (K := K) w₀).Flat := plain_flat _ _
theorem low_boolean : (low (K := K) w₀).Boolean := fun _ _ _ _ h _ i => sub_eq_zero.1 (h (some i))
theorem high_boolean : (high (K := K) w₀).Boolean := fun _ _ _ _ _ h i => sub_eq_zero.1 (h (some i))
abbrev gateDoom : gate.R.Doom (2 ^ (-128 : ℤ)) := gate.R.flatDoom rfl _
abbrev gateEnd : Ending gate.X := .two
/-- Soundness with no third hash, at 8 trees, 110 bits and 17-byte commitments, with the margins x of Lemma 2. -/
theorem met_two_sound : ∃ x : Fin gate.G.τ → ℕ, let F := gate
    IsEmpty F.R.NH ∧ F.dm = 0 ∧ gateEnd.Ok (S := F.S) F.R ∧ F.toForm.Page 110 ∧ F.toForm.Ground 110 ∧ (8, 110, 17) ∈ Count.sets ∧
    F.Shaped (8, 110, 17) ∧ Function.Injective F.G.lift ∧ F.R.Graded (F.dm + 1) ∧ F.R.Flat ∧ F.R.Boolean ∧ gateOuter.Dooms gateDoom ∧
    gateOuter.Carries ∧ card F.Head = 128 ∧ 2 ^ 136 ≤ card F.Com ∧ F.G.τ ≤ 32 ∧ (∀ i, F.G.n i < 64) ∧
    (∀ i, Margin (2 ^ (F.G.n i + 1)) (card F.Com) (x i)) ∧ (F.z.binds ∨ F.sa.Room (2 ^ 256)) ∧ (2 ^ 256 : ℝ) ≤ card F.z.D :=
  have m : (8, 110, 17) ∈ Count.sets := by decide +kernel
  have s : gate.Shaped (8, 110, 17) := ⟨rfl, card_bits _, by decide⟩
  let ⟨x, a, b, c, d, _⟩ := s.margin m
  ⟨x, ⟨nofun⟩, rfl, ⟨⟨nofun⟩, rfl⟩, gate_page, grinds _ _ (by norm_num) rfl rfl, m, s, gate_page.inj, low_graded _, low_flat _, low_boolean _,
    fixed_dooms (S := gate.S) (low_flat _) _ _ (low_boolean _), fixed_carries (S := gate.S) _, card_fin _, a, b, c, d, .inr room, room⟩
/-- Completeness and hiding at the same set, where the statement 1 is served. -/
theorem met_two_hides : let F := gate
    gateEnd.Ok (S := F.S) F.R ∧ F.G.Exact ∧ F.R.Graded (F.dm + 1) ∧ gateOuter.Honest ∧ gateOuter.Carries ∧
    gateOuter.hiding.Direct (fun _ w => w) (fun _ => ((), fun _ _ => ())) ∧ F.co.Unkeyed ∧ F.co = .derived () ∧ F.t = 1 ∧ 0 < F.t ∧
    Apart F.sa F.co (2 ^ card F.Head) (2 ^ 256) ∧ F.sa.Room (2 ^ 256) ∧ (2 ^ 256 : ℝ) ≤ card F.z.D ∧ card F.z.D = 2 ^ 256 ∧
    (2 ^ 256 : ℝ) ≤ card F.Com ^ F.G.τ ∧ 2 ^ 256 ≤ @card _ F.finC ^ F.G.τ ∧ F.toForm.Page 110 ∧ F.z.counters = 2 ^ 32 ∧
    F.z.num = 2 ^ (110 - 64) / 2 ∧ F.z.den = 2 ^ 64 ∧ F.z.num ≤ F.z.den ∧ gateOuter.hiding.rel (1 : Gf 128) 1 :=
  ⟨⟨⟨nofun⟩, rfl⟩, Crt.exact_8_110, low_graded _, fixed_honest (S := gate.S) _, fixed_carries (S := gate.S) _, (directCases _ _).2 _,
    trivial, rfl, rfl, one_pos, room, room, room, card_bits _, (bits_pow gate.toForm (card_bits 136) (by decide)).2, (bits_pow gate.toForm (card_bits 136) (by decide)).1,
    gate_page, rfl, rfl, rfl, show 2 ^ 46 / 2 ≤ 2 ^ 64 by norm_num, gate_holds.1.1⟩
/-- The same set with no guess counted. -/
@[reducible] def gateZero : LeanForm := { gate with t := 0, co := .derived (), sa := .hashed }
/-- The premises of the control on guesses. -/
theorem met_unguessed : gateZero.co = .derived () ∧ gateZero.t = 0 ∧
    (Outer.leak (S := gateZero.S) gateZero.R).hiding.rel ((1 : Gf 128), (), fun _ _ => ()) 1 := ⟨rfl, rfl, gate_holds.1.1⟩
/-- The same set with commitments of 256 bits. -/
@[reducible] def gateLong : LeanForm := 
  { G := Crt.even 8 110, Tail := Fin 128, Pad := Empty, Com := Long, dm := 0, ln := 4, z := sizes (2 ^ 46 / 2) 64,
    co := .derived (), t := 1, Head := Fin 128, R := low (.inl 0), sa := .hashed }
abbrev longOuter := Outer.fixed (S := gateLong.S) gateLong.R ((), fun _ _ => ())
abbrev longDoom : gateLong.R.Doom (2 ^ (-128 : ℤ)) := gateLong.R.flatDoom rfl _
abbrev longEnd : Ending gateLong.X := .two
/-- Extraction with no third hash, at 8 trees, 110 bits and 256-bit commitments. -/
theorem met_two_extracts : let F := gateLong
    longEnd.Ok (S := F.S) F.R ∧ Function.Injective F.G.lift ∧ F.R.Graded (F.dm + 1) ∧ F.R.Boolean ∧ longOuter.Reads longDoom ∧
    longOuter.Carries ∧ (F.z.binds ∨ F.sa.Room (2 ^ 256)) ∧ (2 ^ 256 : ℝ) ≤ card F.z.D ∧ (2 ^ 256 : ℝ) ≤ card F.Com :=
  ⟨⟨⟨nofun⟩, rfl⟩, gate_page.inj, low_graded _, low_boolean _, fixed_reads (S := gateLong.S) (low_flat _) _ _,
    fixed_carries (S := gateLong.S) _, .inr room, room, room⟩
end Real

namespace Witness
abbrev refDoom : ref.R.Doom (2 ^ (-128 : ℤ)) := ref.R.flatDoom rfl _
theorem ref_page : ref.toForm.Page 121 := ⟨Real.card_gf, rfl, ref_bits, (Real.card_bits 256).ge, exact₁.1.inj⟩
theorem ref_served : refOuter.hiding.rel (1 : Gf 128) 1 := ⟨ref_true, fun y hy _ e => by
  obtain rfl := (PMF.mem_support_pure_iff ..).1 hy
  exact one_ne_zero (congrFun e (0 : Fin 832))⟩
/-- Extraction, completeness and hiding with a short salt, at the set of ref.py for Ascon with one hash. -/
theorem met_one : let F := ref
    refEnd.Ok (S := F.S) F.R ∧ F.toForm.Page 121 ∧ F.z.num = 2 ^ 128 ∧ F.z.den = 2 ^ (128 + 9) ∧ F.z.num * 2 ^ 9 ≤ F.z.den ∧
    F.dm < 2 ^ 126 ∧ (121, 9, F.toForm.d) ∈ refSets ∧ F.G.Exact ∧ Function.Injective F.G.lift ∧ F.R.Graded (F.dm + 1) ∧ F.R.Flat ∧
    F.R.Boolean ∧ refOuter.Reads refDoom ∧ refOuter.Dooms refDoom ∧ refOuter.Carries ∧ refOuter.Honest ∧
    refOuter.hiding.Direct (fun _ w => w) (fun _ => ((), fun _ _ => ())) ∧ F.co = .derived () ∧ F.sa = .hashed ∧ F.z.binds ∧ 0 < F.t ∧
    (F.z.binds ∨ F.sa.Room (2 ^ 256)) ∧ (2 ^ 256 : ℝ) ≤ card F.z.D ∧ 2 ^ 256 ≤ card F.Com ∧ (2 ^ 256 : ℝ) ≤ card F.Com ∧
    (2 ^ 256 : ℝ) ≤ card F.Com ^ F.G.τ ∧ card F.Seed = 2 ^ 128 ∧ card F.Com = 2 ^ 256 ∧ refOuter.hiding.rel (1 : Gf 128) 1 :=
  ⟨ref_ok, ref_page, rfl, rfl, (pow_add 2 128 9).ge, by norm_num, by decide, exact₁.1, exact₁.1.inj, Real.high_graded _, Real.high_flat _,
    Real.high_boolean _, fixed_reads (S := ref.S) (Real.high_flat _) _ _, fixed_dooms (S := ref.S) (Real.high_flat _) _ _ (Real.high_boolean _),
    fixed_carries (S := ref.S) _, fixed_honest (S := ref.S) _, (directCases _ _).2 _, rfl, rfl, rfl, by decide, .inl rfl, Real.room,
    (Real.card_bits _).ge, Real.room, (bits_pow ref.toForm (Real.card_bits 256) (by decide)).2, Real.card_bits _, Real.card_bits _, ref_served⟩
/-- The same set with a hashed salt of 256 bits. -/
@[reducible] def salted : Whole := { ref with
  z := ⟨Bits (Fin 256), Unit, Bits (Fin 256), Unit, 2 ^ 32, 2 ^ 128, 2 ^ (128 + 9), false, true⟩, co := .derived (), sa := .hashed }
abbrev saltedEnd : Ending salted.X := .one (2 ^ 7) cut
abbrev saltedOuter := (Outer.fixed (S := salted.S) salted.R ((), fun _ _ => ())).hiding
/-- Hiding on one tree with one hash, where a salt of 256 bits keeps proofs apart. -/
theorem met_one_hides : let F := salted
    saltedEnd.Ok (S := F.S) F.R ∧ saltedOuter.Direct (fun _ w => w) (fun _ => ((), fun _ _ => ())) ∧ F.G.Exact ∧ F.R.Graded (F.dm + 1) ∧
    F.co.Unkeyed ∧ 0 < F.t ∧ Apart F.sa F.co (min (2 ^ card F.Tail) (card F.Seed)) (2 ^ 256) ∧ (2 ^ 256 : ℝ) ≤ card F.z.D ∧
    (2 ^ 256 : ℝ) ≤ card F.Com ^ F.G.τ ∧ saltedOuter.rel (1 : Gf 128) 1 :=
  ⟨ref_ok, (directCases _ _).2 _, exact₁.1, Real.high_graded _, trivial, by decide, Real.room, Real.room, (bits_pow salted.toForm (Real.card_bits 256) (by decide)).2,
    ref_served⟩

abbrev Told := Script (S := ref.S) ref.R (Bits (Fin 128))
instance : Fintype ref.S.First := haveI : Fintype ref.S.Fix := inferInstance; inferInstance
set_option synthInstance.maxSize 512 in
instance : Fintype Told := inferInstanceAs (Fintype ((Gf 128 × Bits (Fin 128) × ref.S.First × Unit) ×
  Option ((Fin 4 → Gf 128) × (Fin 4 → Gf 128) × Unit) × (Fin 1 → Option Unit) × Option ((Fin 8 → Gf 128) × Gf 128)))
def told (s : Gf 128) (σ : Bits (Fin 128)) : Told := ((s, σ, (0, 0, 0), ()), .none, fun _ => .none, .none)
instance : Nonempty Told := ⟨told 0 0⟩
/-- The set of ref.py, whose points hold whole transcripts, with g ground bits. -/
@[reducible] def runs (g : ℕ) : Whole := { ref with
  z := ⟨Bits (Fin 128), Unit, Told, Unit, 2 ^ 32, 2 ^ 128, 2 ^ (128 + g), false, true⟩, co := .derived (), sa := .hashed }
abbrev runsEnd (g : ℕ) : Ending (runs g).X := .one (2 ^ 7) cut
def runsScript (g : ℕ) : Script (S := (runs g).S) (runs g).R (runs g).z.Salt ↪ (runs g).z.D := .refl _
theorem runs_page (g) : (runs g).toForm.Page 121 := ⟨Real.card_gf, rfl, ref_bits, le_trans
  (by rw [card_prod, Real.card_gf, Real.card_bits, ← pow_add]) (card_le_of_injective (fun x : Gf 128 × Bits (Fin 128) => told x.1 x.2)
    fun _ _ e => Prod.ext (congrArg (·.1.1) e) (congrArg (·.1.2.1) e)), exact₁.1.inj⟩
abbrev runsOuter (g : ℕ) := Outer.fixed (S := (runs g).S) (runs g).R ((), fun _ _ => ())
open QWitness in
abbrev gateOuter := Outer.fixed (S := gate.S) gate.R ((), fun _ _ => ())
open QWitness in
/-- Completeness on a running transcript: the slim proof at 9 trees and 112 bits with no third hash, and one tree with one hash. -/
theorem met_running : (∃ (μ : Ending gate.X) (e : Script (S := gate.S) gate.R gate.z.Salt ↪ gate.z.D), μ.Ok (S := gate.S) gate.R ∧
      gate.G.Exact ∧ gate.R.Graded (gate.dm + 1) ∧ gateOuter.Honest ∧ gateOuter.Carries ∧ Nonempty (Faker (gate.runsAt μ e))) ∧
    let F := runs 9
    (runsEnd 9).Ok (S := F.S) F.R ∧ F.G.Exact ∧ F.R.Graded (F.dm + 1) ∧ (runsOuter 9).Honest ∧ (runsOuter 9).Carries ∧
      Nonempty (Faker (F.runsAt (runsEnd 9) (runsScript 9))) :=
  let ⟨_, ⟨e⟩⟩ := leanEndQuantum.2.2.2 gate 112 (by norm_num) gate_page.bits rfl rfl
  ⟨⟨.least _ e, .refl _, ⟨⟨nofun⟩, rfl⟩, Crt.exact_9_112, Real.low_graded _, fixed_honest (S := gate.S) _, fixed_carries (S := gate.S) _,
      ⟨gate.runFakerAt _ _⟩⟩,
    ref_ok, exact₁.1, Real.high_graded _, fixed_honest (S := (runs 9).S) _, fixed_carries (S := (runs 9).S) _, ⟨(runs 9).runFakerAt _ _⟩⟩
end Witness

namespace Cipher
abbrev gateDoom : gate.R.Doom (2 ^ (-128 : ℤ)) := gate.R.flatDoom rfl _
/-- With AES trees and no third hash, at 8 trees, 110 bits and 17-byte commitments. -/
theorem met_two : let P := gate
    P.dm = 0 ∧ P.nh = 0 ∧ P.Ok ∧ P.Sound ∧ P.G.Exact ∧ P.R.Graded 1 ∧ Aes.Holds P.G (2 ^ P.c) (2 ^ (126.3 : ℝ)) (2 ^ (-140 : ℝ)) ∧
    2 * P.thr * 2 ^ 64 ≤ card P.G.Chal ∧ P.thr ≤ 2 ^ 64 ∧ Finite P.St ∧ Finite P.Y ∧ Finite P.Lane ∧
    (Outer.leak (S := P.S) P.R).Honest ∧ (Outer.leak (S := P.S) P.R).Carries ∧
    (Outer.fixed (S := P.S) P.R ((), fun _ _ => ())).Dooms gateDoom ∧ ∃ A : Names P fun _ : Unit => P.St, A.Ok ∧ ∀ s, A.name s = false := by
  obtain ⟨ex, -, ch, -⟩ := Crt.exact_sets (8, 110) (by decide)
  have ch {i : Fintype gate.G.Chal} : @card _ i = 2 ^ 110 := (@Nat.card_eq_fintype_card _ i).symm.trans ch
  have few : (Set.range gate.quad).ncard ≤ 2 := by
    rw [← Set.image_univ]; exact (Set.ncard_image_le Set.finite_univ).trans (by simp)
  have lists : Real.logb 2 (Set.range gate.quad).ncard ≤ 2 ^ 50 := by
    generalize (Set.range gate.quad).ncard = m at few
    interval_cases m <;> norm_num
  refine ⟨rfl, rfl, gate_ok.1, ⟨gate_ok.1, ex.inj, gate_ok.2, by decide, Set.finite_range _, lists⟩, ex, gate_ok.2,
    Aes.sets (8, 110) (by decide) _ ⟨rfl, by decide⟩ _ le_rfl, le_of_le_of_eq (by decide) ch.symm, by decide, inferInstance, inferInstance,
    inferInstance, fun _ _ h y hy => by cases (PMF.mem_support_pure_iff _ _).1 hy; exact h,
    ⟨fun _ _ _ _ _ _ => trivial, fun _ _ _ _ _ => trivial⟩, fun s n m a _ => ?_, Witness.names_exist gate false⟩
  cases s
  · exact (n ⟨0, (gate_holds gateDoom).1.1⟩).elim
  · exact (gate_holds gateDoom).1.2
/-- A proof of zeros. -/
def zeroProof : Proof (opsTwo gate) := Real.zeros _ () (fun _ => 0) () () ⟨0, by decide⟩
/-- One call for a salt, and then a proof of zeros for the false statement. -/
def asker : Prog (Z gate ⊕ Empty) (Two (V gate) fun _ => Unit) (gate.St × Proof (opsTwo gate)) := .ask (.inl (.inl (.salt true))) fun _ => .ret (true, zeroProof)
def asker' : Nizk.World (fun _ : Empty => Unit) (V gate) (gate.St × Proof (opsTwo gate)) := .ask (.inr (.inl (.salt true))) fun _ => .ret (true, zeroProof)
/-- There a simulator exists, and players with one hash call fit any quantum counts. -/
theorem met_players : Nonempty (Faker (opsTwo gate)) ∧ Law.Calls Sum.isLeft asker 1 ∧ Law.Calls Sum.isRight asker' 1 ∧
    ∀ a q d, Select.Player a Qrom.all q d 1 asker ∧ Qrom.Counted (Sum.elim a Qrom.all) Sum.isRight 1 q d 1 asker' :=
  have a : Law.Calls Sum.isRight asker' 1 := ⟨le_rfl, fun _ => trivial⟩
  ⟨⟨twoFaker (faker gate)⟩, ⟨le_rfl, fun _ => trivial⟩, a, fun _ _ _ =>
    ⟨(Qrom.Counted.classical (show Law.Calls _ asker 1 from ⟨le_rfl, fun _ => trivial⟩)).mono (Nat.zero_le 1) (Nat.zero_le _) (Nat.zero_le _) le_rfl,
      (Qrom.Counted.classical a).mono (Nat.zero_le 1) (Nat.zero_le _) (Nat.zero_le _) le_rfl⟩⟩
/-- The same player where the hashes cover a name. -/
def namer (A : Names gate fun _ : Unit => gate.St) :
    Prog ((Z gate ⊕ Unit) ⊕ Empty) (Two (Two (V gate) fun _ => gate.St) fun _ => Unit) (gate.St × Proof A.opsTwo) :=
  .ask (.inl (.inl (.inl (.salt true)))) fun _ => .ret (true, Real.zeros _ () (fun _ => 0) () () (⟨0, by decide⟩ : Fin (2 ^ 32)))
/-- It fits the counts of the named form. -/
theorem met_namer (A) : Law.Calls (Sum.elim Sum.isLeft fun _ => false) (namer A) 1 ∧ ∀ a q d, Select.Player a Sum.isLeft q d 1 (namer A) :=
  have c : Law.Calls (Sum.elim Sum.isLeft fun _ => false) (namer A) 1 := ⟨le_rfl, fun _ => trivial⟩
  ⟨c, fun _ _ _ => (Qrom.Counted.classical c).mono (Nat.zero_le 1) (Nat.zero_le _) (Nat.zero_le _) le_rfl⟩
end Cipher
/-- Simulators exist for each form and ending, and proofs at the sets of lean.py and ref.py. -/
theorem met_types : (∀ (F : LeanForm) μ, Nonempty (Faker (F.opsAt μ))) ∧ (∀ (F : Whole) μ, Nonempty (Faker (F.opsAt μ))) ∧
    (∀ μ, Nonempty (Proof (Real.gate.opsAt μ))) ∧ ∀ μ, Nonempty (Proof (Witness.ref.opsAt μ)) :=
  have k : Fin (2 ^ 32) := ⟨0, by norm_num⟩
  ⟨fun F μ => ⟨F.fakerAt μ⟩, fun F μ => ⟨F.fakerAt μ⟩, fun _ => ⟨Real.zeros _ () (fun _ => 0) () () k⟩, fun _ => ⟨Real.zeros _ () [] () () k⟩⟩
end Vrf.Vole
