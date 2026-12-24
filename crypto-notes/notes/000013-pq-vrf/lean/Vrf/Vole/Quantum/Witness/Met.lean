import Vrf.Vole.Quantum.Witness.Small
import Vrf.Vole.Endings.Witness.Met
import Vrf.Vole.Sound.Witness.Met
import Vrf.Math.SteadyLaws
import Vrf.Math.Tables
/-! # The premises of soundness against quantum queries, listed -/
noncomputable section
namespace Vrf.Vole.QWitness
open Classical Common Gadget Fintype Select Vrf.Math Qrom

/-! ## Players -/
section
variable {Z G α : Type} {V : Z → Type} {RG : G → Type}
/-- One call at z, and then the output x. -/
def asks (z : Z) (x : α) : Prog (Z ⊕ G) (Two V RG) α := .ask (.inl z) fun _ => .ret x
def asks' (z : Z) (x : α) : Prog (G ⊕ Z) (Two RG V) α := .ask (.inr z) fun _ => .ret x
theorem asks_player (a o) (z : Z) (x : α) (q d : ℕ) : Player a o q d 1 (asks (V := V) (RG := RG) z x) :=
  (Counted.classical (show Law.Calls _ (asks z x) 1 from ⟨Bool.toNat_le _, fun _ => trivial⟩)).mono (Nat.zero_le 1) (Nat.zero_le _) (Nat.zero_le _) le_rfl
theorem asks_counted (a) (z : Z) (x : α) (q d : ℕ) : Counted a Sum.isRight 1 q d 1 (asks' (V := V) (RG := RG) z x) :=
  (Counted.classical (show Law.Calls _ (asks' z x) 1 from ⟨Bool.toNat_le _, fun _ => trivial⟩)).mono (Nat.zero_le 1) (Nat.zero_le _) (Nat.zero_le _) le_rfl
end
theorem closed_tabled (a) : Quantum.Tabled Env.closed a := (Quantum.Lifting.mixtures.1 _ _ _).1 _

/-! ## The forms on a running transcript -/
def script' : Script (S := F'.S) F'.R F'.z.Salt ↪ F'.z.D := .refl _
theorem page' : F'.toForm.Page 112 := have p := Real.lean_page 136
  ⟨p.field, rfl, p.bits, (Real.card_bits 256).ge.trans (card_le_of_injective script fun _ _ e => congrArg (·.1.2.1) e), p.inj⟩
theorem shaped' : F'.Shaped (9, 112, 17) := ⟨rfl, Real.card_bits _, by decide⟩
/-- The slim proof at 9 trees, 112 bits and 17-byte commitments, with points that hold whole transcripts. -/
theorem met_lean : ∃ x : Fin F'.G.τ → ℕ, F'.toForm.Page 112 ∧ F'.toForm.Ground 112 ∧ (9, 112, 17) ∈ Count.sets ∧ F'.Shaped (9, 112, 17) ∧
    Function.Injective F'.G.lift ∧ F'.R.Graded (F'.dm + 1) ∧ card F'.Head = 128 ∧ 2 ^ 136 ≤ card F'.Com ∧ F'.G.τ ≤ 32 ∧ (∀ i, F'.G.n i < 64) ∧
    (∀ i, Margin (2 ^ (F'.G.n i + 1)) (card F'.Com) (x i)) ∧ Nonempty (Script (S := F'.S) F'.R F'.z.Salt ↪ F'.z.D) ∧
    Nonempty (F'.R.Doom (2 ^ (-128 : ℤ))) ∧ (∃ s, doom.False s () ()) ∧ F'.sa.Room (2 ^ 256) ∧ ∀ C, C = Vole.running (S := F'.S) F'.R F'.X script' ∨ C = Vole.digests (S := F'.S) F'.R F'.X →
      Nonempty (Proof (leanOps F'.G F'.z C F'.sa F'.co)) :=
  have m : (9, 112, 17) ∈ Count.sets := by decide +kernel
  let ⟨x, a, b, c, d, _⟩ := shaped'.margin m
  ⟨x, page', grinds _ _ (by norm_num) rfl rfl, m, shaped', page'.inj, Real.graded _, card_fin _, a, b, c, d, ⟨script'⟩, ⟨doom⟩, falsity.1, Real.room,
    fun C h => by rcases h with rfl | rfl <;> exact ⟨Real.zeros _ () (fun _ => 0) () () ⟨0, by decide⟩⟩⟩
open Witness in
/-- One tree at 121 bits and degree 9, with 128-bit seeds, 256-bit commitments and such points: 11 ground bits give 2^-128, and 9 are ref.py's. -/
theorem met_whole : (∀ g, let F := runs g
      F.toForm.Page 121 ∧ F.z.num * 2 ^ g ≤ F.z.den ∧ (runsEnd g).Ok (S := F.S) F.R ∧ Function.Injective F.G.lift ∧ F.R.Graded (F.dm + 1) ∧
      card F.Seed = 2 ^ 128 ∧ card F.Com = 2 ^ 256 ∧ (F.z.binds ∨ F.sa.Room (2 ^ 256)) ∧
      Nonempty (Script (S := F.S) F.R F.z.Salt ↪ F.z.D) ∧ Nonempty (F.R.Doom (2 ^ (-128 : ℤ)))) ∧
    (runs 11).toForm.Ground 121 ∧ (121, 9, (runs 9).toForm.d) ∈ refSets :=
  ⟨fun g => ⟨runs_page g, (pow_add 2 128 g).ge, ref_ok, exact₁.1.inj, Real.high_graded _, Real.card_bits _, Real.card_bits _, .inl rfl,
    ⟨runsScript g⟩, ⟨refDoom⟩⟩, show 9 * 2 ^ 128 * 2 ^ 128 ≤ 2 ^ 121 * 2 ^ (128 + 11) by norm_num, by decide⟩

/-! ## Any public-coin proof: the slim proof is one -/
section
variable {Z α : Type} {V : Z → Type} [∀ z, Fintype (V z)] (ν : (z : Z) → PMF (V z)) (verify : α → Prog Z V Bool) (untrue : α → Prop)
/-- The premises of Running on the proof, the chain and the planting. -/
def RunMet (n r r₀ : ℕ) (ε ε₀ : ℝ) : Prop := ∃ (K Y : Type) (view : Table V → α → Y) (C : Select.Chain V K (J := 0) fun _ => Unit)
  (_ : ∀ k, Fintype (C.Cell k)) (o : K → Bool) (m : Z → Bool) (win : Table V → Y → Prop) (names : Y → Finset K),
  let P : PublicCoin V α Y := ⟨verify, untrue, view⟩
  C.Ok ν o ε ∧ Planted ν m win ε₀ (r₀ * ε₀) ∧ (∀ z, m z → ¬ o (C.cell z)) ∧ (∀ y, (names y).card ≤ r) ∧
  P.Ok (fun z => m z || o (C.cell z)) n ∧ P.Forces ν fun g y => win g y ∨ ∃ k ∈ names y, C.lucky g Fin.elim0 k
/-- The premises of Chained. -/
def ChainMet (J n r₀ : ℕ) (ε ε₀ M : ℝ) : Prop := ∃ (K Y : Type) (view : Table V → α → Y) (D : Fin J → Type) (_ : ∀ i, Fintype (D i))
  (_ : ∀ i, Nonempty (D i)) (C : Select.Chain V K D) (_ : ∀ k, Fintype (C.Cell k)) (o : K → Bool) (m : Z → Bool) (win : Table V → Y → Prop)
  (script : Table V → Y → (Fin J → Z) × K), let P : PublicCoin V α Y := ⟨verify, untrue, view⟩
  (∀ i, M ≤ card (D i)) ∧ C.Ok ν o ε ∧ C.Apart ∧ Planted ν m win ε₀ (r₀ * ε₀) ∧ (∀ z, m z → ¬ o (C.cell z)) ∧
  (∀ g g' y, (∀ z, m z → g' z = g z) → script g' y = script g y ∧ (win g' y ↔ win g y)) ∧
  P.Ok (fun z => m z || o (C.cell z)) n ∧ P.Forces ν fun g y => win g y ∨ C.Hit g (script g y).1 (script g y).2
end
section
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {z : Sizes} {N NO Tops : Type} [Fintype NO] [Nonempty NO] [Fintype Tops] [Nonempty Tops]
  {T : Trees S (Pt.Ans (R := R) (X := z.space S N NO Tops)) z.Salt} {e : Tops ≃ T.Tops} {co : Coins z.Key z.Sent} {n ε₀ ε : ℝ}
  (D : R.Doom ε) (inj : Function.Injective S.lift) (gr : R.Graded (S.dm + 1))
include inj gr
theorem running_met {sa} (μ : Ending (z.space S N NO Tops)) (ok : μ.Ok R) (c) (K : Counts (hashed T e (μ.running R c) sa co) n ε₀) :
    RunMet Pt.law (fun x : R.St × Proof (hashed T e (μ.running R c) sa co) => μ.verify _ x.1 x.2)
      (fun x => D.False x.1 x.2.later.m0 x.2.later.m1) (nv S R) (R.more + 3) K.r₀ (roundErr S z n ε) ε₀ :=
  ⟨_, _, (μ.coin _ D).view, μ.runChain D K.PS n c, fun k => inferInstanceAs (Fintype (Select.Fib Pt.cell k)), fun k => !k.free, K.m, K.win,
    fun y => ((μ.named_running c).seen y.2 y.1).names,
    Ending.runChain_ok D n (fun g g' k => (K.near g g' fun y hy => k y (K.free y hy)).1) c, K.planted, K.apart, fun _ => View.names_card _,
    μ.coin_ok _ D K.small _, fun g x _ acc no => by
      obtain ⟨a, -, b⟩ := Ending.forces (μ.named_running c) D ok inj gr K acc no seen_cutTo
      exact b.imp_right fun ⟨k, hk, w⟩ => ⟨k, (congrArg (k ∈ ·.names) a).mpr hk, _, μ.running_script c _ _ _ _ _ _ _, w⟩⟩
theorem chained_met (μ : Ending (z.space S N NO Tops)) (ok : μ.Ok R) (K : Counts (hashed T e (μ.chain R) .hashed co) n ε₀) {M : ℝ}
    (hS : M ≤ card z.Salt) (hD : M ≤ card z.D) :
    ChainMet Pt.law (fun x : R.St × Proof (hashed T e (μ.chain R) .hashed co) => μ.verify _ x.1 x.2)
      (fun x => D.False x.1 x.2.later.m0 x.2.later.m1) (R.more + 4) (nv S R) K.r₀ (roundErr S z n ε) ε₀ M := by
  let mix (g u : Table (Pt.Ans (R := R) (X := z.space S N NO Tops))) : Table (Pt.Ans (R := R) (X := z.space S N NO Tops)) := fun y => if K.m y then g y else u y
  refine ⟨_, _, (μ.coin _ D).view, _, _, _, μ.digChain D K.PS n True id .hashed, fun k => inferInstanceAs (Fintype (Select.Fib Pt.cell k)),
    fun k => !k.free, K.m, K.win,
    fun g y => (fun i => (μ.named_chain.seen y.2 y.1).link i, (μ.named_chain.seen y.2 y.1).pick μ D K.PS n (mix g y.2)), Fin.cases hS fun _ => hD,
    Ending.digChain_ok D n (fun g g' k => (K.near g g' fun y hy => k y (K.free y hy)).1) (fun _ => PMF.map_id _) (.inr (.inl trivial)),
    digChain_apart D K.PS n True id .hashed, K.planted, K.apart, fun g g' y k => ⟨?_, (K.near g g' k).2 y⟩, μ.coin_ok _ D K.small _,
    fun g x _ acc no => ?_⟩
  · beta_reduce; rw [show mix g' y.2 = mix g y.2 from funext fun y => if_ctx_congr .rfl (k y) fun _ => rfl]
  · obtain ⟨a, r, b⟩ := Ending.forces μ.named_chain D ok inj gr K acc no seen_cutTo
    refine b.imp_right fun w => ?_
    simp only [Ending.coin, a]
    generalize cutTo g _ = u at r
    exact μ.digChain_hit D K.PS n id .hashed trivial (fun _ => rfl) (fun i hi => μ.chain_out _ _ _ _ _ _ _ hi)
      (View.pick_hits (K.near g (mix g u) fun y hy => if_pos hy).1 (fun y hy rd => by simp only [mix, r y hy rd, ite_self]) w)
end
section
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)} (O : Ops R (Pt R X) Pt.Ans) {ε : ℝ} (D : R.Doom ε)
/-- These premises for the verifier of O, whose untrue outputs are the false statements. -/
def runAt := RunMet Pt.law (fun x : R.St × Proof O => O.verify x.1 x.2) (fun x => D.False x.1 x.2.later.m0 x.2.later.m1) (nv S R)
def chainAt (J : ℕ) := ChainMet Pt.law (fun x : R.St × Proof O => O.verify x.1 x.2) (fun x => D.False x.1 x.2.later.m0 x.2.later.m1) J (nv S R)
end
theorem lean_met (F : LeanForm) {b y} (D : F.R.Doom (2 ^ (-128 : ℤ))) (P : F.toForm.Page b) (hg : F.toForm.Ground b) (hh : card F.Head = 128)
    (gr : F.R.Graded (F.dm + 1)) (hy : y ∈ Count.sets) (sh : F.Shaped y) : ∃ ε ≤ (1 / 2 ^ 128 : ℝ), 0 ≤ ε ∧
    (∀ e, runAt (S := F.S) (F.running e) D (F.R.more + 3) 1 ε (1 / 2 ^ 134)) ∧ (F.sa = .hashed → F.sa.Room (2 ^ 256) →
      chainAt (S := F.S) F.ops D (F.R.more + 4) 1 ε (1 / 2 ^ 134) (2 ^ 256)) := by
  obtain ⟨x, a, b, c, d, k⟩ := sh.margin hy
  refine ⟨_, roundErr_two (S := F.S) P.field P.lines P.bits hg k, roundErr_nonneg .., fun e => running_met (S := F.S) D P.inj gr .plain trivial e
    (leanCounts F _ ((Ending.plain).small_running (S := F.S) e F.small) x hh a b c d), fun h r => ?_⟩
  have K := leanCounts F _ ((Ending.plain).small_chain (S := F.S) F.small) x hh a b c d
  obtain ⟨G, Head, R, sa⟩ := F
  obtain rfl : sa = .hashed := h
  exact chained_met (S := G.G.lean Head G.Tail G.Pad G.Com G.dm G.ln) D P.inj gr .plain trivial
    (leanCounts ⟨G, Head, R, .hashed⟩ _ K.small x hh a b c d) r (room_cast P.digest)
/-- The verifier of the slim proof at 9 trees, 112 bits and 17-byte commitments meets them with ε ≤ 2^-128 and ε₀ = 2^-134, on a running
transcript and with four digests of 256 bits. -/
theorem met_adaptive :
    (∃ ε ≤ (1 / 2 ^ 128 : ℝ), 0 ≤ ε ∧ runAt (S := F'.S) (F'.running script') doom (F'.R.more + 3) 1 ε (1 / 2 ^ 134)) ∧
    ∃ ε ≤ (1 / 2 ^ 128 : ℝ), 0 ≤ ε ∧ chainAt (S := F.S) F.ops doom (F.R.more + 4) 1 ε (1 / 2 ^ 134) (2 ^ 256) :=
  have m : (9, 112, 17) ∈ Count.sets := by decide +kernel
  ⟨(lean_met F' doom page' (grinds _ _ (by norm_num) rfl rfl) (card_fin _) (Real.graded _) m shaped').imp fun _ h => ⟨h.1, h.2.1, h.2.2.1 _⟩,
    (lean_met F doom (Real.lean_page _) (grinds _ _ (by norm_num) rfl rfl) (card_fin _) (Real.graded _) m Real.shaped).imp
      fun _ h => ⟨h.1, h.2.1, h.2.2.2 rfl Real.room⟩⟩

/-! ## Leaves from a cipher -/
section
open Toy Symmetric.Keys
variable (D : Type) [Fintype D] [Nonempty D] (num den : ℕ) [NeZero den]
@[reducible] def zd : Sizes := ⟨Bits (Fin 96), Bits (Fin 96), D, Unit, 1, num, den, false, true⟩
abbrev Xd := (zd D num den).space Sc Unit Unit (Sc.Leaves Blk)
variable {D num den}
abbrev opsd (b : Pos ⊕ Pos ↪ Blk) (C : (Xd D num den).Chain Rc) := ciphered (X := Xd D num den) (flat _) (.refl _) (leaf b) C (.bare (.refl _)) .fresh
theorem cipher_brief (b) (μ : Ending (Xd D num den)) (C s π) (hC : C = μ.chain Rc ∨ ∃ c, C = μ.running Rc c) :
    NoDraw (μ.verify (opsd b C) s π) ∧ Law.Calls Qrom.all (μ.verify (opsd b C) s π) 136 := by
  have sm : (hashed (X := Xd D num den) (flat _) (.refl _) (Vole.digests Rc _) (.bare (.refl _)) .fresh).Small :=
    small_digests (fun _ _ _ => .pure _ _) (fun _ _ _ _ => .pure _ _) (fun _ _ _ _ => .inr (Option.some_ne_none _)) fun _ _ _ => .pure _ _
  have sC : (hashed (X := Xd D num den) (flat _) (.refl _) C (.bare (.refl _)) .fresh).Small := by
    rcases hC with rfl | ⟨c, rfl⟩
    exacts [Ending.small_chain _ sm, Ending.small_running _ c sm]
  have lf (σ i j s) : Brief (leaf b σ i j s) 2 := (Brief.call _).bind fun _ => (Brief.call _).bind fun _ => .pure _ 0
  have := (brief_cipheredAt (z := zd D num den) (μ := μ) (T := flat _) (e := .refl _) (sa := .bare (.refl _)) (co := .fresh) (a := 0) (c := 5)
    (fun _ _ _ => .pure _ _) lf s (fun _ _ _ _ => sC.replay ..) sC.last π).mono (show _ ≤ 136 by simp [Shape.width])
  exact ⟨this.1, this.2.law⟩
theorem graded_c : Rc.Graded (Sc.dm + 1) :=
  ⟨fun s _ _ _ _ => ⟨.C (s : K), (Polynomial.natDegree_C _).trans_le (Nat.zero_le _), fun _ => Polynomial.eval_C.symm⟩,
    fun _ _ _ _ _ _ => ⟨0, Nat.zero_le _, fun _ => Polynomial.eval_zero.symm⟩⟩
/-- Distinct blocks for all positions. -/
def blocks : Pos ⊕ Pos ↪ Blk := (Function.Embedding.nonempty_of_card_le (by simp [ZMod.card])).some
theorem blocks_once (y) : {x : Pos | () = () ∧ (blocks (.inl x) = y ∨ blocks (.inr x) = y)}.ncard ≤ 1 :=
  (Set.ncard_le_one (Set.toFinite _)).2 fun p ⟨_, a⟩ p' ⟨_, a'⟩ => by
    rcases a with a | a <;> rcases a' with a' | a' <;> cases blocks.injective (a.trans a'.symm) <;> rfl
abbrev Said := Script (S := Sc) Rc (Bits (Fin 96))
instance : Fintype Sc.First := haveI : Fintype Sc.Fix := inferInstance; inferInstance
set_option synthInstance.maxSize 512 in
instance : Fintype Said := inferInstanceAs (Fintype ((K × Bits (Fin 96) × Sc.First × Unit) ×
  Option ((Fin 4 → K) × (Fin 4 → K) × Unit) × (Fin 1 → Option Unit) × Option ((Fin 0 → K) × K)))
instance : Nonempty Said := ⟨(((0 : K), 0, (0, 0, 0), ()), none, fun _ => none, none)⟩
variable (D num den) in
/-- The premises of CipherEndLeaves, with r = 1 and n = 136. -/
structure CipherMet (μ : Ending (Xd D num den)) : Prop where
  (ok : μ.Ok Rc) (lift : Function.Injective Sc.lift) (graded : Rc.Graded (Sc.dm + 1)) (seeds : card Sc.Seed ≤ card Blk)
  (room : ∀ i j, @card Pos i ≤ @card Blk j ^ 2) (apart : ∀ x, blocks (.inl x) ≠ blocks (.inr x))
  once : ∀ y, {x : Pos | () = () ∧ (blocks (.inl x) = y ∨ blocks (.inr x) = y)}.ncard ≤ 1
  com : ∀ (E : Unit × Blk → Equiv.Perm Blk) σ i j s, (val (cipher E) (leaf blocks σ i j s)).1 =
    (E ((), s) (blocks (.inl (σ, ⟨i, j⟩))), E ((), s) (blocks (.inr (σ, ⟨i, j⟩))))
  calls : ∀ C s π, C = μ.chain Rc ∨ (∃ c, C = μ.running Rc c) → NoDraw (μ.verify (opsd blocks C) s π) ∧
    Law.Calls Qrom.all (μ.verify (opsd blocks C) s π) 136
  (binds : (zd D num den).binds) (proof : Nonempty (Proof (opsd blocks (μ.chain Rc))))
  proof' : ∀ c, Nonempty (Proof (opsd blocks (μ.running Rc c)))
theorem cipher_met {μ : Ending (Xd D num den)} (ok : μ.Ok Rc) : CipherMet D num den μ :=
  ⟨ok, iso.injective, graded_c, (card_congr (.refl _)).le, card_room, (fun _ e => nomatch blocks.injective e), blocks_once,
    fun _ _ _ _ _ => rfl, cipher_brief _ μ, rfl, ⟨Real.zeros _ (0 : Bits (Fin 96)) (fun _ _ => 0) () () (0 : Fin 1)⟩,
    fun _ => ⟨Real.zeros _ (0 : Bits (Fin 96)) (fun _ _ => 0) () () (0 : Fin 1)⟩⟩
/-- At 128-bit blocks, 96-bit salts, 32 groups of two leaves, a field of 2^32 elements and the relation s = 0, which has no witness bits:
with digests of 256 bits and on a running transcript, for the plain ending and for one hash. -/
theorem met_cipher : (CipherMet Long 1 1 .plain ∧ (2 ^ 256 : ℝ) ≤ card Long) ∧
    (CipherMet Said 1 1 .plain ∧ Nonempty (Script (S := Sc) Rc (zd Said 1 1).Salt ↪ (zd Said 1 1).D)) ∧
    ∃ (n : ℕ) (e : Fin n ≃ Fin 1 × Sc.Chal), n = 2 ^ 32 ∧ CipherMet Long n (2 ^ 40) (.one 1 e) ∧ CipherMet Said n (2 ^ 40) (.one 1 e) :=
  have w : 2 * max 2 (Sc.dm + 1) < card Sc.K := by
    rw [show @card Sc.K Sc.finK = 2 ^ 32 from Subsingleton.elim (Sc.finK) _ ▸ card_K]; exact (by norm_num : 2 * max 2 (0 + 1) < 2 ^ 32)
  have k (n) (h : n = 2 ^ 32) : ∃ e : Fin n ≃ Fin 1 × Sc.Chal, n = 2 ^ 32 ∧ CipherMet Long n (2 ^ 40) (.one 1 e) ∧
      CipherMet Said n (2 ^ 40) (.one 1 e) :=
    let ⟨e⟩ : Nonempty (Fin n ≃ Fin 1 × Sc.Chal) := cut_one (card_Ch'.trans h.symm); ⟨e, h, cipher_met (one_ok w), cipher_met (one_ok w)⟩
  ⟨⟨cipher_met trivial, Real.room⟩, ⟨cipher_met trivial, ⟨.refl _⟩⟩, (⟨_, rfl⟩ : ∃ n, n = 2 ^ 32).imp k⟩

/-! ## Any public-coin proof with leaves from the primitive -/
section
variable {U Z Z' Cm α : Type} {V : Z → Type} {V' : Z' → Type} [∀ z, Fintype (V z)] (ω : PMF U) (t : U → Table V') (ν : (z : Z) → PMF (V z))
  (verify : α → Prog (Z' ⊕ Z) (Two V' V) Bool) (untrue : α → Prop) (amb : U → Cm → Prop)
/-- The premises of RunningIdeal. -/
def RunIdealMet (n r r₀ m : ℕ) (ε ε₀ : ℝ) : Prop := ∃ (K Y : Type) (view : Table (Two V' V) → α → Y) (cell : Z → K)
  (lucky : U → Table V → K → Prop) (_ : ∀ k, Fintype {z // cell z = k}) (o : K → Bool) (named : Y → Finset Cm) (names : Y → Finset K),
  let P : PublicCoin (Two V' V) α Y := ⟨verify, untrue, view⟩
  let C u : Select.Chain V K (J := 0) fun _ => Unit := ⟨cell, nofun, nofun, nofun, nofun, fun g _ => lucky u g⟩
  (∀ u, (C u).Ok ν o ε) ∧ (∀ Ω τ, Even (Ω := Ω) ω t τ (fun u _ => amb u) r₀ ε₀) ∧ (∀ y, (named y).card ≤ m) ∧ (∀ y, (names y).card ≤ r) ∧
  P.Ok (Sum.elim Qrom.all (o ∘ cell)) n ∧ P.ForcesIdeal t ν fun u g y => (∃ c ∈ named y, amb u c) ∨ ∃ k ∈ names y, lucky u g k
/-- The premises of ChainedIdeal. -/
def ChainIdealMet (J n r₀ m : ℕ) (ε ε₀ M : ℝ) : Prop := ∃ (K Y : Type) (view : Table (Two V' V) → α → Y) (D : Fin J → Type)
  (_ : ∀ i, Fintype (D i)) (_ : ∀ i, Nonempty (D i)) (C : U → Select.Chain V K D) (_ : ∀ u k, Fintype ((C u).Cell k)) (o : K → Bool)
  (o₁ k : Z → Bool) (named : Y → Finset Cm) (script : U → Table V → Y → (Fin J → Z) × K),
  let P : PublicCoin (Two V' V) α Y := ⟨verify, untrue, view⟩
  (∀ i, M ≤ card (D i)) ∧ (∀ u, (C u).Ok ν o ε ∧ o ∘ (C u).cell = o₁) ∧ {z | k z}.Finite ∧ (∀ z, k z → ¬ o₁ z) ∧
  (∀ u g g' y, (∀ z, k z → g' z = g z) → script u g' y = script u g y) ∧ (∀ Ω τ, Even (Ω := Ω) ω t τ (fun u _ => amb u) r₀ ε₀) ∧
  (∀ y, (named y).card ≤ m) ∧ P.Ok (Sum.elim Qrom.all o₁) n ∧
  P.ForcesIdeal t ν fun u g y => (∃ c ∈ named y, amb u c) ∨ (C u).Hit g (script u g y).1 (script u g y).2
end
section
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {z : Sizes} {N NO Tops A κ B : Type} [Fintype NO] [Nonempty NO] [Fintype Tops] [Nonempty Tops]
  [Fintype κ] [Fintype B] [Nonempty B] (T : Trees S (fun _ : κ × Bool × B => B) z.Salt) (e : Tops ≃ T.Tops)
  (leaf : z.Salt → (i : Fin S.τ) → Idx (S.n i) → S.Seed → Prog (κ × Bool × B) (fun _ => B) (S.Tape i))
  (sa : Salting R.St z.Sent z.Salt) (co : Coins z.Key z.Sent) (μ : Ending (z.space S N NO Tops)) {ε : ℝ} (D : R.Doom ε)
  (key : A × S.Seed ↪ κ) (pt : z.Salt × (Σ i, Idx (S.n i)) → A) (b b' : z.Salt × (Σ i, Idx (S.n i)) → B) (n : ℕ) (ε₀ : ℝ)
/-- Two seeds give the commitment c.2 at the position c.1. -/
def doubled (E : κ → Equiv.Perm B) (c : (z.Salt × Σ i, Idx (S.n i)) × B × B) : Prop :=
  Twice fun k => E (key (pt c.1, k)) (b c.1) = c.2.1 ∧ E (key (pt c.1, k)) (b' c.1) = c.2.2
/-- These premises for a verifier with leaves from a cipher. -/
def runIdealAt (c) := RunIdealMet (ciphers κ B) cipher Pt.law
  (fun x : R.St × Proof (ciphered (X := z.space S N NO Tops) T e leaf (μ.running R c) sa co) => μ.verify _ x.1 x.2)
  (fun x => D.False x.1 x.2.later.m0 x.2.later.m1) (doubled key pt b b') n (R.more + 3) 3 S.width (roundErr S z (card S.Chal) ε) ε₀
def chainIdealAt := ChainIdealMet (ciphers κ B) cipher Pt.law
  (fun x : R.St × Proof (ciphered (X := z.space S N NO Tops) T e leaf (μ.chain R) sa co) => μ.verify _ x.1 x.2)
  (fun x => D.False x.1 x.2.later.m0 x.2.later.m1) (doubled key pt b b') (R.more + 4) n 3 S.width (roundErr S z (card S.Chal) ε) ε₀
variable {T e leaf sa co μ D key pt b b' n ε₀} (cut : S.Com ↪ B × B) (ok : μ.Ok R) (inj : Function.Injective S.lift) (gr : R.Graded (S.dm + 1))
  (hl : ∀ E σ i j s, cut (val (cipher E) (leaf σ i j s)).1 = (E (key (pt (σ, ⟨i, j⟩), s)) (b (σ, ⟨i, j⟩)), E (key (pt (σ, ⟨i, j⟩), s)) (b' (σ, ⟨i, j⟩))))
  (hard : ∀ Ω τ, Even (Ω := Ω) (ciphers κ B) cipher τ (fun u _ => doubled key pt b b' u) 3 ε₀)
  (brief : ∀ C s π, C = μ.chain R ∨ (∃ c, C = μ.running R c) → NoDraw (μ.verify (ciphered (X := z.space S N NO Tops) T e leaf C sa co) s π) ∧
    Law.Calls Qrom.all (μ.verify (ciphered (X := z.space S N NO Tops) T e leaf C sa co) s π) n)
include ok inj gr hl hard brief
theorem runIdeal_met (c) : runIdealAt T e leaf sa co μ D key pt b b' n ε₀ c := by
  let PS := onePS T e sa co leaf (μ.running R c)
  have fr (u) : Free (PS u) := fun g g' k => onePS_near u fun y hy => k y (label_free hy)
  refine ⟨_, _, (μ.coin _ D).view, Pt.cell, fun u g k => (μ.runChain D (PS u) (card S.Chal) c).lucky g Fin.elim0 k,
    fun k => inferInstanceAs (Fintype (Select.Fib Pt.cell k)), fun k => !k.free, shownComs cut,
    fun y => ((μ.named_running c).seen' y.2 y.1).names, fun u => ?_, hard, fun _ => Finset.card_image_le.trans (card_leaves ..).le,
    fun _ => View.names_card _, coin_ok' D (fun s π => brief _ s π (.inr ⟨c, rfl⟩)) _, fun u g x _ acc no => ?_⟩
  · have k := Ending.runChain_ok (μ := μ) D (card S.Chal) (fr u) c
    exact ⟨fun _ => nofun, nofun, fun _ _ _ _ _ => id, fun g m y l => ⟨(k.last g m y l).1, nofun⟩, k.rare⟩
  · obtain ⟨a, -, b⟩ := cipher_forces (μ.named_running c) hl D ok inj gr acc no seen_cutTo
    exact b.imp_right fun ⟨k, hk, w⟩ => ⟨k, (congrArg (k ∈ ·.names) a).mpr hk, _, μ.running_script c _ _ _ _ _ _ _, w⟩
theorem chainIdeal_met {c} (hs : sa = .bare c) (bind : z.binds) {M : ℝ} (hD : M ≤ card z.D) :
    chainIdealAt T e leaf sa co μ D key pt b b' n ε₀ M := by
  let PS := onePS T e sa co leaf (μ.chain R)
  have fr (u) : Free (PS u) := fun g g' k => onePS_near u fun y hy => k y (label_free hy)
  let κ₀ : z.Salt → z.D := fun _ => Classical.arbitrary _
  let mix (g : Table (Pt.Ans (R := R) (X := z.space S N NO Tops))) (U : Table (Two (fun _ : κ × Bool × B => B) Pt.Ans)) :
    Table (Pt.Ans (R := R) (X := z.space S N NO Tops)) := fun y => if isLabel y then g y else U (.inr y)
  refine ⟨_, _, (μ.coin _ D).view, _, inferInstance, inferInstance, fun u => μ.digChain D (PS u) (card S.Chal) False κ₀ sa,
    fun _ k => inferInstanceAs (Fintype (Select.Fib Pt.cell k)), fun k => !k.free, fun y => !y.cell.free, isLabel, shownComs cut,
    fun u g y => (fun i => (μ.named_chain.seen' y.2 y.1).link i, (μ.named_chain.seen' y.2 y.1).pick μ D (PS u) (card S.Chal) (mix g y.2)),
    Fin.cases hD fun _ => hD, fun u => ⟨Ending.digChain_ok D _ (fr u) nofun (.inl bind), rfl⟩, finite_label,
    fun y hy => by cases y <;> first | (cases hy; done) | exact Bool.false_ne_true, fun u g g' y k => ?_, hard,
    fun _ => Finset.card_image_le.trans (card_leaves ..).le, coin_ok' D (fun s π => brief _ s π (.inl rfl)) _,
    fun u g x _ acc no => ?_⟩
  · beta_reduce; rw [show mix g' y.2 = mix g y.2 from funext fun y => if_ctx_congr .rfl (k y) fun _ => rfl]
  · obtain ⟨a, r, b⟩ := cipher_forces μ.named_chain hl D ok inj gr acc no seen_cutTo
    refine b.imp_right fun w => ?_
    simp only [Ending.coin, a]
    generalize cutTo (tabs cipher id (u, g)) _ = U at r
    exact μ.digChain_hit D (PS u) _ κ₀ sa (by subst hs; trivial) nofun (fun i hi => μ.chain_out _ _ _ _ _ _ _ hi)
      (View.pick_hits (onePS_near u fun y hy => if_pos hy) (fun y hy rd => by simp only [mix, r y hy rd, ite_self]) w)
end
theorem twins_even (Ω τ) : Even (Ω := Ω) (ciphers (Unit × Blk) Blk) cipher τ (fun u _ => doubled (S := Sc) (z := zd D num den) (A := Unit)
    (.refl (Unit × Blk)) (fun _ => ()) (blocks ∘ .inl) (blocks ∘ .inr) u) 3 (1 / 2 ^ 128) := by
  have := rowA Ω _ Unit _ Blk _ τ (.refl (Unit × Blk)) (fun _ : Pos => ()) (blocks ∘ .inl) (blocks ∘ .inr) 1 (card_congr (.refl _)).le
    (card_room _ _) (fun _ e => nomatch blocks.injective e) le_rfl fun _ => blocks_once
  rwa [show ((1 : ℕ) / card Blk : ℝ) = 1 / 2 ^ 128 by rw [Real.card_bits]; norm_num] at this
abbrev doomc : Rc.Doom 0 := Rc.flatDoom rfl 0
/-- The same instance meets them, with ε₀ = 1/2^128 from RowA and a round error of at most 2^-30. -/
theorem met_ideal : runIdealAt (S := Sc) (z := zd Said 1 1) (N := Unit) (NO := Unit) (flat _) (.refl _) (leaf blocks) (.bare (.refl _)) .fresh .plain
      doomc (.refl _) (fun _ => ()) (blocks ∘ .inl) (blocks ∘ .inr) 136 (1 / 2 ^ 128) (.refl _) ∧
    chainIdealAt (S := Sc) (z := zd Long 1 1) (N := Unit) (NO := Unit) (flat _) (.refl _) (leaf blocks) (.bare (.refl _)) .fresh .plain
      doomc (.refl _) (fun _ => ()) (blocks ∘ .inl) (blocks ∘ .inr) 136 (1 / 2 ^ 128) (2 ^ 256) ∧
    roundErr Sc (zd Said 1 1) (card Sc.Chal) 0 ≤ 1 / 2 ^ 30 ∧ roundErr Sc (zd Long 1 1) (card Sc.Chal) 0 ≤ 1 / 2 ^ 30 ∧ doomc.False (1 : K) () () :=
  ⟨runIdeal_met (S := Sc) (z := zd Said 1 1) (μ := .plain) (pt := fun _ => ()) (b := blocks ∘ .inl) (b' := blocks ∘ .inr) (key := .refl _)
      (leaf := leaf blocks) (.refl _) trivial iso.injective graded_c (fun _ _ _ _ _ => rfl) twins_even (cipher_brief blocks .plain) _,
    chainIdeal_met (S := Sc) (z := zd Long 1 1) (μ := .plain) (pt := fun _ => ()) (b := blocks ∘ .inl) (b' := blocks ∘ .inr) (key := .refl _)
      (leaf := leaf blocks) (.refl _) trivial iso.injective graded_c (fun _ _ _ _ _ => rfl) twins_even (cipher_brief blocks .plain) rfl rfl Real.room,
    by simp only [roundErr, card_K, card_Ch']; norm_num, by simp only [roundErr, card_K, card_Ch']; norm_num,
    fun _ _ => .inl ⟨(), one_ne_zero⟩⟩
/-- Under the cipher that is the identity for all keys, two seeds give one commitment. -/
theorem met_doubled : doubled (S := Sc) (z := zd Long 1 1) (A := Unit) (.refl (Unit × Blk)) (fun _ => ()) (blocks ∘ .inl) (blocks ∘ .inr)
    (fun _ => .refl _) ((0, ⟨0, 0⟩), blocks (.inl (0, ⟨0, 0⟩)), blocks (.inr (0, ⟨0, 0⟩))) :=
  ⟨0, 1, zero_ne_one, ⟨rfl, rfl⟩, rfl, rfl⟩
end

/-! ## A pinned value, with the slim proof as the check -/
abbrev Nil : Empty → Type := fun _ => Unit
abbrev Calls := Two (Pt.Ans (S := F.S) (R := F.R) (X := F.X)) Nil
/-- The key is a bit b, the public key is b^9 in the field, and the value is 1 + b. -/
@[reducible] def oneBitVrf : Core.Verifier (Pt (S := F.S) F.R F.X ⊕ Empty) Calls :=
  ⟨Gf 128, Unit, Gf 128, Proof F.ops, fun k _ π => (fun ok => if ok then some (1 + k) else none) <$> Core.left (F.ops.verify k π)⟩
theorem plain_left (s π) : NoDraw (Core.left (R' := Nil) (F.ops.verify s π)) := noDraw_via (fun _ => noDraw_call _) (F.small.verify s π).1
def oneBitPin : Pin oneBitVrf (F.R.St × Proof F.ops) F2 :=
  ⟨fun c => pure ((c.1, c.2.2), 1 + c.1), fun x => Core.left (F.ops.verify x.1 x.2), fun x => doom.False x.1 () (),
    fun k b => pure (algebraMap F2 (Gf 128) b ^ 9 = k), fun b _ _ => pure (1 + algebraMap F2 (Gf 128) b),
    fun _ => trivial, fun x => plain_left x.1 x.2, fun _ _ => trivial, fun _ _ _ => trivial⟩
theorem oneBitPin_ok : oneBitPin.Ok := fun g ⟨k, _, π⟩ => by
  refine ⟨noDraw_map _ (plain_left k π), fun v e => ?_, fun n => ?_⟩
  · rw [val_map] at e
    split at e
    · exact ⟨(Option.some.inj e).symm, ‹_›⟩
    · cases e
  · by_contra h
    refine n (fixed_dooms (S := F.S) (Real.flat _) (Real.say _) _ (Real.boolean _) k (fun ⟨w, hw⟩ => h ?_) () () trivial)
    rcases Real.holds_bit _ hw with rfl | rfl
    · exact ⟨0, show algebraMap F2 (Gf 128) 0 ^ 9 = 0 by simp, show 1 + algebraMap F2 (Gf 128) 0 = 1 + 0 by simp⟩
    · exact ⟨1, show algebraMap F2 (Gf 128) 1 ^ 9 = 1 by simp, show 1 + algebraMap F2 (Gf 128) 1 = 1 + 1 by simp⟩
def zeroProof : Proof F.ops := Real.zeros _ () (fun _ => 0) () () ⟨0, by decide⟩
/-- One call for a salt, and then one claim. -/
def claimer : Unit → Prog _ Calls (List oneBitVrf.Claim) := fun _ => asks (.salt (0 : Gf 128) ()) [(0, (), zeroProof)]
/-- The bound of the slim proof with four digests. -/
def slim (F : LeanForm) (q d h : ℕ) : ℝ := work F.S F.R q d h / 2 ^ 134 + chainBound (work F.S F.R q d h) (1 / 2 ^ 128) (2 ^ 256) 4
/-- The premises of PinnedBy and Pinned at 9 trees and 112 bits, for a key of one bit and any quantum counts. -/
theorem met_pinned : ∃ T : oneBitVrf.Truth, F.ops.QSound (.random Pt.law) doom (slim F) ∧
    Steady (Core.beside (.random (Pt.law (S := F.S) (R := F.R) (X := F.X))) (Env.closed : Env Empty Nil)) ∧ oneBitPin.Ok ∧
    oneBitPin.Fits T oneBitPin.twice ∧ (∀ x, oneBitPin.check x = Core.left (F.ops.verify x.1 x.2)) ∧
    (∀ x, oneBitPin.untrue x → doom.False x.1 x.2.later.m0 x.2.later.m1) ∧ (∃ x, oneBitPin.untrue x) ∧
    (∀ a q d, Player a Qrom.all q d 1 (claimer ())) ∧ Core.Short 1 claimer ∧ (∀ o c, Law.Calls o (oneBitPin.parse c) 0) ∧
    (∀ s π, Law.Calls Qrom.all (F.ops.verify s π) 213632) ∧ (∀ x, Law.Calls Sum.isLeft (oneBitPin.check x) 213632) ∧
    Nonempty (Inhabited (F.R.St × Proof F.ops)) := by
  obtain ⟨plain, fits⟩ := (@pinned _ _ _ _ oneBitVrf oneBitPin ⟨((0 : Gf 128), zeroProof)⟩).1
  obtain ⟨s, hs⟩ := falsity.1
  have c (s π) : Law.Calls Qrom.all (F.ops.verify s π) 213632 :=
    Real.lean_nv 136 ▸ ((Ending.plain (X := F.X)).brief_verify (S := F.S) F.small s π).2.law
  exact ⟨_, digests.1, steady_of_whole (Core.Proof.whole_beside (Core.Proof.whole_random _) (Core.Proof.whole_fixed _)), oneBitPin_ok, fits, fun _ => rfl, fun _ => id, ⟨(s, zeroProof), hs⟩,
    fun _ _ _ => asks_player .., fun _ => le_rfl, fun _ _ => trivial, c, fun x => Nizk.calls_via_one (fun _ => Hop.calls_one _) (c ..),
    ⟨⟨((0 : Gf 128), zeroProof)⟩⟩⟩

/-! ## Players, and the games of Vrf.Nizk -/
theorem lean_proof (F : LeanForm) (C : F.X.Chain F.R) (m : F.R.M0) (a : F.R.Msg) (k : Fin C.counters) : Nonempty (Proof (leanOps F.G F.z C F.sa F.co)) :=
  ⟨Real.zeros _ (Classical.arbitrary F.z.Sent) (fun _ => 0) m a k⟩
theorem whole_proof (F : Vole.Whole) (C : F.X.Chain F.R) (m : F.R.M0) (a : F.R.Msg) (k : Fin C.counters) :
    Nonempty (Proof (wholeOps F.G F.z F.tree F.cap C F.sa F.co)) := ⟨Real.zeros _ (Classical.arbitrary F.z.Sent) [] m a k⟩
/-- A player against the verifier of O, beside no side world, that makes one call at z. -/
def Plays {S : Shape} {R : Rel S.K S.Wit S.Pad} {Z : Type} {V : Z → Type} (O : Ops R Z V) (z : Z) : Prop := ∃ x : R.St × Proof O,
  ∀ a q d, Player a Qrom.all q d 1 (asks (V := V) (RG := Nil) z x) ∧ Counted (Sum.elim a Qrom.all) Sum.isRight 1 q d 1 (asks' (V := V) (RG := Nil) z x)
theorem plays {S : Shape} {R : Rel S.K S.Wit S.Pad} {Z : Type} {V : Z → Type} {O : Ops R Z V} (z : Z) (s : R.St) (h : Nonempty (Proof O)) :
    Plays O z := ⟨(s, h.some), fun _ _ _ => ⟨asks_player .., asks_counted ..⟩⟩
open Witness in
/-- Players that ask for a salt exist against each form, chain and ending at the sizes above, within any quantum counts. -/
theorem met_players : (∀ a, Quantum.Tabled (Env.closed : Env Empty Nil) a) ∧
    (∀ μ, Plays (S := F.S) (F.opsAt μ) (.salt (0 : Gf 128) ())) ∧ (∀ μ e, Plays (S := F'.S) (F'.runsAt μ e) (.salt (0 : Gf 128) ())) ∧
    (∀ μ, Plays (S := Real.gate.S) (Real.gate.opsAt μ) (.salt (0 : Gf 128) ())) ∧ (∀ μ e, Plays (S := gate.S) (gate.runsAt μ e) (.salt (0 : Gf 128) ())) ∧
    (∀ μ, Plays (S := ref.S) (ref.opsAt μ) (.salt (0 : Gf 128) ())) ∧
    (∀ g μ, Plays (S := (runs g).S) ((runs g).opsAt μ) (.salt (0 : Gf 128) ()) ∧
      ∀ e, Plays (S := (runs g).S) ((runs g).runsAt μ e) (.salt (0 : Gf 128) ())) ∧
    ∀ (D : Type) [Fintype D] [Nonempty D] (num den : ℕ) [NeZero den] (μ : Ending (Xd D num den)) (b),
      Plays (S := Sc) (opsd b (μ.chain Rc)) (.inl (((), 0), true, 0)) ∧ ∀ c, Plays (S := Sc) (opsd b (μ.running Rc c)) (.inl (((), 0), true, 0)) :=
  have k : Fin (2 ^ 32) := ⟨0, by norm_num⟩
  ⟨closed_tabled, fun _ => plays _ (0 : Gf 128) (lean_proof F _ () () k), fun _ _ => plays _ (0 : Gf 128) (lean_proof F' _ () () k),
    fun _ => plays _ (0 : Gf 128) (lean_proof Real.gate _ () () k), fun _ _ => plays _ (0 : Gf 128) (lean_proof gate _ () () k),
    fun _ => plays _ (0 : Gf 128) (whole_proof ref _ () () k),
    fun g _ => ⟨plays _ (0 : Gf 128) (whole_proof (runs g) _ () () k), fun _ => plays _ (0 : Gf 128) (whole_proof (runs g) _ () () k)⟩,
    fun _ _ _ _ _ _ _ _ => ⟨plays _ (0 : Toy.K) ⟨Real.zeros _ (0 : Bits (Fin 96)) (fun _ _ => 0) () () (0 : Fin 1)⟩,
      fun _ => plays _ (0 : Toy.K) ⟨Real.zeros _ (0 : Bits (Fin 96)) (fun _ _ => 0) () () (0 : Fin 1)⟩⟩⟩
/-- The premises under which the bounds pass to Vrf.Nizk: at 9 trees and 112 bits, and with no third hash at 8 trees and 110 bits. -/
theorem met_system : ((Real.leanOuter 136).Dooms doom ∧ Nonempty (Faker F.ops) ∧ F.ops.QSound (.random Pt.law) doom (slim F)) ∧
    Real.gateOuter.Dooms Real.gateDoom ∧ Nonempty (Faker (Real.gate.opsAt Real.gateEnd)) ∧
      Real.gateEnd.QSound (S := Real.gate.S) (Real.gate.opsAt Real.gateEnd) (.random Pt.law) Real.gateDoom (slim Real.gate) :=
  ⟨⟨fixed_dooms (S := F.S) (Real.flat _) _ _ (Real.boolean _), ⟨F.faker⟩, digests.1⟩,
    fixed_dooms (S := Real.gate.S) (Real.low_flat _) _ _ (Real.low_boolean _), ⟨Real.gate.fakerAt _⟩, two⟩
open Toy in
/-- The broken proofs meet the bound 1. The controls show that no bound below 1 - 2^-20 is met. -/
theorem met_controls : (Toy.F 0 Long Long).ops.QSound (.random Pt.law) (R.flatDoom rfl 0) (fun _ _ _ => 1) ∧
    (Toy.F 4 Unit Long).ops.QSound (.random Pt.law) (R.flatDoom rfl 0) (fun _ _ _ => 1) ∧
    (Toy.F 4 Long Unit).ops.QSound (.random Pt.law) (R.flatDoom rfl 0) (fun _ _ _ => 1) ∧
    (Ending.two).QSound (X := F₄.X) (F₄.opsAt .two) (.random Pt.law) (R.flatDoom rfl 0) fun _ _ _ => 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> exact fun _ _ _ _ _ _ _ _ _ _ => Env.pr_le_one _ _
/-- The verifier that reads both points accepts on each table. -/
theorem met_reads (g) : val g ((reads true).verify ()) = true := rfl
end Vrf.Vole.QWitness
