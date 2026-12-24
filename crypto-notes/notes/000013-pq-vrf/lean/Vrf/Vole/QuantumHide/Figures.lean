import Vrf.Vole.QuantumHide.Pins
import Vrf.Vole.QuantumHide.Witness
import Vrf.Vole.QuantumHide.Cipher
/-! # The gaps in numbers: keyed and fresh coins, one heap, and derived coins -/
noncomputable section
namespace Vrf.Vole.QHide
open Classical Common Gadget Shape Fintype Nizk Qrom Witness Quantum
open Vrf.Qrom.Normal.Trees.Witness (finite_pt)
open CipherWitness (start Node)
attribute [local implicit_reducible] hashed hashedFaker
section
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)} {T : Trees S (Pt.Ans (R := R) (X := X)) X.Salt} {e C sa co}
/-- Each player with one hash call a slot, 2^64 requests and the work 2^100, requests included, has advantage 2^-13 at most. -/
def Small (F : Faker (hashed T e C sa co)) (more : (hashed T e C sa co).Tells F) : Prop :=
  ∀ (G : Type) (RG : G → Type) (E : Env G RG) wit p (q d h n : ℕ), Math.Steady E → wit.Valid → Plays 1 q d h n p →
    n ≤ 2 ^ 64 → Core.work q d (h + n + 1) ≤ 2 ^ 100 → |gap F more E wit p| ≤ 1 / 2 ^ 13
theorem small_of {F : Faker (hashed T e C sa co)} {more one ε} (H : QHides F more one ε)
    (b : ∀ W n W', 0 ≤ W → W ≤ 2 ^ 100 → 0 ≤ n → n ≤ 2 ^ 64 → 0 ≤ W' → W' ≤ 2 ^ 100 → ε W n W' ≤ 1 / 2 ^ 13) : Small F more :=
  fun G RG E wit p q d h n hE hw hp hn hW => (gapPin _ _ _ _ _ _ _ _ F more one ε G RG E wit p 1 q d h n H hE hw hp (.inl le_rfl)).trans
    (b _ _ _ (sq_nonneg _) (le_trans (by rw [Nat.cast_one, one_mul]; unfold Core.work; gcongr; linarith [n.cast_nonneg (α := ℝ)]) hW)
      n.cast_nonneg (by exact_mod_cast hn) (sq_nonneg _) hW)
end
abbrev Below (ε : (stuck W n W' : ℝ) → ℝ) : Prop := ∀ s W n W', s ≤ 1 / 2 ^ 173 → 0 ≤ W → W ≤ 2 ^ 100 → 0 ≤ n → n ≤ 2 ^ 64 → 0 ≤ W' →
  W' ≤ 2 ^ 100 → ε s W n W' ≤ 1 / 2 ^ 13
theorem lean_small {F : LeanForm} {C d n one ε} (H : F.QHides C d n one ε) (s : (leanFaker F.G F.z C d n F.sa F.co).stuck ≤ 1 / 2 ^ 173)
    (b : Below ε) : Small (S := F.S) (leanFaker F.G F.z C d n F.sa F.co) (F.tells C _) := small_of H fun _ _ _ => b _ _ _ _ s
theorem whole_small {F : Whole} {C d n one ε} (H : F.QHides C d n one ε)
    (s : (1 - Vole.valid F.G F.z (Fits F.G F.tree F.cap)) ^ F.z.counters ≤ 1 / 2 ^ 173) (b : Below ε) :
    Small (S := F.S) (wholeFaker F.G F.z F.tree F.cap C d n F.sa F.co) (.none _) :=
  small_of H fun _ _ _ => b _ _ _ _ ((hashedStuck ..).trans_le s)
theorem pw {a b : ℕ} (h : a ≤ b) : (1 : ℝ) / 2 ^ b ≤ 1 / 2 ^ a := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two h)
theorem root {W x y : ℝ} {k : ℕ} (w : 0 ≤ W) (hW : W ≤ 2 ^ k) (y0 : 0 ≤ y) (h : x ≤ y ^ 2 / 2 ^ k) : √(W * x) ≤ y := Real.sqrt_le_iff.2 ⟨y0, by
  calc _ ≤ W * (y ^ 2 / 2 ^ k) := by gcongr
    _ ≤ 2 ^ k * (y ^ 2 / 2 ^ k) := by gcongr
    _ = _ := by field_simp⟩
theorem tiny {x : ℝ} (h : x ≤ 1 / 2 ^ 1044) : x ≤ 1 / 2 ^ 173 := h.trans (pw (by omega))
theorem salted_le {η β load stuck W n m : ℝ} (a : η ≤ 1 / 2 ^ 252) (b : β ≤ 1 / 2 ^ 103) (c : load ≤ 1 / 2 ^ 256) (d : stuck ≤ 1 / 2 ^ 173)
    (w : 0 ≤ W) (hW : W ≤ 2 ^ 100) (n0 : 0 ≤ n) (hn : n ≤ 2 ^ 64) (hm : m ≤ 1 / 2 ^ 55) :
    salted (2 ^ 128) η β load stuck W n m + chained 3 (2 ^ 256) W n ≤ 1 / 2 ^ 13 := by
  have r1 := root (x := 1 / 2 ^ 128) (y := 1 / 2 ^ 14) w hW (by positivity) (by norm_num)
  have r2 := root (y := 1 / 2 ^ 76) w hW (by positivity) (a.trans (by norm_num))
  have r3 := root (y := 1 / 2 ^ 78) w hW (by positivity) (c.trans (by norm_num))
  have r4 := root (x := n / 2 ^ 256) (y := 1 / 2 ^ 46) w hW (by positivity) ((div_le_div_of_nonneg_right hn (by positivity)).trans (by norm_num))
  have s : n * stuck ≤ 2 ^ 64 * (1 / 2 ^ 173) := (mul_le_mul_of_nonneg_left d n0).trans (by gcongr)
  have t : n ^ 2 ≤ (2 ^ 64) ^ 2 := by gcongr
  rw [mul_one_div] at r1; rw [← mul_div_assoc] at r4
  rw [salted, chained]; norm_num at *; linarith
theorem met {W : ℝ} (w : 0 ≤ W) (hW : W ≤ 2 ^ 100) : W ^ 2 / 2 ^ 256 ≤ 1 / 2 ^ 56 :=
  (div_le_div_of_nonneg_right (pow_le_pow_left₀ w hW 2) (by positivity)).trans (by norm_num)
theorem runs_le {stuck W n : ℝ} (d : stuck ≤ 1 / 2 ^ 173) (w : 0 ≤ W) (hW : W ≤ 2 ^ 100) (n0 : 0 ≤ n) (hn : n ≤ 2 ^ 64) :
    √(W * (1 / 2 ^ 128 + stuck)) + 2 * (n * stuck) + √(W / 2 ^ 256) ≤ 1 / 2 ^ 13 := by
  have r1 := root (x := 1 / 2 ^ 128 + stuck) (y := 3 / 2 ^ 15) w hW (by positivity) (by norm_num at d ⊢; linarith)
  have r3 := root (x := 1 / 2 ^ 256) (y := 1 / 2 ^ 78) w hW (by positivity) (by norm_num)
  have s : n * stuck ≤ 2 ^ 64 * (1 / 2 ^ 173) := (mul_le_mul_of_nonneg_left d n0).trans (by gcongr)
  rw [mul_one_div] at r3; norm_num at *; linarith

/-! ## Correlated trees -/
/-- A relation of degree 9 with finitely many statements and messages, and no further round. -/
def Suits {K W : Type} [Field K] (R : Rel K W Empty) : Prop := R.Graded 9 ∧ Finite R.St ∧ Finite R.M0 ∧ Finite R.Msg ∧ R.more = 0
section
variable {t : ℕ} (R : Rel G.K (Fin 128 ⊕ Fin t) Empty)
/-- Nine trees and 112 bits, for any relation on 128 + t bits. -/
@[reducible] def slim (z : Sizes) (co : Coins z.Key z.Sent) (sa : Salting R.St z.Sent z.Salt) : LeanForm :=
  { G, Tail := Fin t, Pad := Empty, Com := Bits (Fin 136), dm := 8, ln := 4, z, co, t := 1, Head := Fin 128, R, sa }
/-- Labels that cover the commitments, and coins under a 256-bit key. -/
@[reducible] def slimKeyed (Salt D : Type) [Fintype Salt] [Fintype D] [Nonempty Salt] [Nonempty D] (sa : Salting R.St Unit Salt) : LeanForm :=
  slim R ⟨Salt, Unit, D, Long, 2 ^ 32, 2 ^ 48 / 9, 2 ^ 64, true, true⟩ (.keyed () 0) sa
variable {R}
theorem slim_finite (h : Suits R) (z co sa) : Finite (Pt (S := (slim R z co sa).S) R (slim R z co sa).X) :=
  @finite_pt _ _ _ h.2.1 h.2.2.1 h.2.2.2.1 inferInstance (inferInstanceAs (Finite (Option _)))
theorem slim_stuck {z co sa} (C d n) (h1 : z.counters = 2 ^ 32) (h2 : z.num = 2 ^ 48 / 9) (h3 : z.den = 2 ^ 64) : let F := slim R z co sa
    (leanFaker F.G F.z (R := F.R) (Com := F.Com) (dm := F.dm) (ln := F.ln) C d n F.sa F.co).stuck ≤ 1 / 2 ^ 1044 := by
  have := leanFigure G (sizes z.num) 112 9 0 (by omega) (by omega) (by omega) le_rfl (Crt.exact_sets (9, 112) (by decide)).2.2.1
    rfl h2 rfl (by rw [Fintype.card_fun, ZMod.card, Fintype.card_fin])
  rw [stall, min_eq_left (Nat.succ_le_of_lt card_pos), Nat.cast_succ, Nat.cast_zero, zero_add, one_mul, Vole.valid] at this
  dsimp only at this
  rw [← h1, ← h3] at this
  exact (hashedStuck ..).trans_le this
/-- Keyed coins, on a running transcript and with digests, for each such relation. -/
theorem figure (h : Suits R) : (∀ (Salt D : Type) [Fintype Salt] [Fintype D] [Nonempty Salt] [Nonempty D] i e,
      let F := slimKeyed R Salt D (.direct i); let C := running (S := F.S) F.R F.X e
      Small (S := F.S) (leanFaker F.G F.z C e rfl F.sa F.co) (F.tells C _)) ∧
    let F := slimKeyed R Long Long .hashed; Small (S := F.S) F.faker (F.tells _ _) := by
  refine ⟨fun Salt D _ _ _ _ i e => ?_, ?_⟩
  · have := leanRuns (slimKeyed R Salt D (.direct i)) e ⟨Crt.exact_9_112, h.1, slim_finite h .., trivial⟩ rfl
    simp only [meet, Coins.load, add_zero, bits, card_fin, mul_one_div] at this
    rw [max_eq_left (by norm_num)] at this
    exact lean_small this (tiny (slim_stuck _ _ _ rfl rfl rfl)) fun _ _ _ _ s w hW n0 hn _ _ => runs_le s w hW n0 hn
  · have := (leanSalted (slimKeyed R Long Long .hashed) 128 ⟨Crt.exact_9_112, h.1, slim_finite h .., trivial⟩ rfl (by simp [ZMod.card])).2
    simp only [meet, Coins.load, zero_add, bits, card_fin, h.2.2.2.2] at this
    obtain ⟨a, b⟩ := leanSizes (slimKeyed R Long Long .hashed) (card_fin _) (le_refl 9) (by show ∑ i, (G.n i + 1) ≤ 128; decide) (by simp [ZMod.card])
    exact lean_small this (tiny (slim_stuck _ _ _ rfl rfl rfl)) fun _ _ _ _ s w hW n0 hn w' hW' =>
      salted_le a (b.trans (pw (by omega))) le_rfl s w hW n0 hn ((met w' hW').trans (pw (by omega)))
end
/-- Fresh coins with a sent nonce of 256 bits, a hashed salt and digests. -/
theorem fresh_figure {t : ℕ} {R : Rel G.K (Fin 128 ⊕ Fin t) Empty} (h : Suits R) :
    let F := slim R ⟨Long, Long, Long, Unit, 2 ^ 32, 2 ^ 48 / 9, 2 ^ 64, true, true⟩ .fresh .hashed
    Small (S := F.S) F.faker (F.tells _ _) := by
  have := (leanSalted (slim R ⟨Long, Long, Long, Unit, 2 ^ 32, 2 ^ 48 / 9, 2 ^ 64, true, true⟩ .fresh .hashed) 128
    ⟨Crt.exact_9_112, h.1, slim_finite h .., trivial⟩ rfl (by simp [ZMod.card])).2
  simp only [meet, Coins.load, bits, card_fin, h.2.2.2.2] at this
  obtain ⟨a, b⟩ := leanSizes (slim R ⟨Long, Long, Long, Unit, 2 ^ 32, 2 ^ 48 / 9, 2 ^ 64, true, true⟩ .fresh .hashed) (card_fin _) (le_refl 9)
    (by show ∑ i, (G.n i + 1) ≤ 128; decide) (by simp [ZMod.card])
  refine lean_small this (tiny (slim_stuck _ _ _ rfl rfl rfl)) fun _ _ n _ s w hW n0 hn w' hW' =>
    salted_le a (b.trans (pw (by omega))) (by positivity) s w hW n0 hn ?_
  have := met w' hW'; have := met n0 (hn.trans (by norm_num))
  rw [div_right_comm]; norm_num at *; linarith [sq_nonneg n]
/-- A nonce with M values costs Q²/M on a running transcript, and 2 Q²/M in the forms with any salt. -/
theorem fresh_cost {St Sent Salt : Type} [Fintype Sent] [Fintype Salt] (e : St × Sent ↪ Salt) (N η β stuck W n W' : ℝ) :
    let m := meet (Key := Unit) (.direct e) .fresh n W'
    2 * m = n ^ 2 / card Sent ∧ salted N η β 0 stuck W n m = salted N η β 0 stuck W n 0 + 2 * n ^ 2 / card Sent := by
  simp only [meet, salted]; constructor <;> ring

/-! ## One tree: the heap of ref.py, with openings of 106 seeds at most -/
@[reducible] def heaped (Salt D : Type) [Fintype Salt] [Fintype D] [Nonempty Salt] [Nonempty D] (sa : Salting (Math.Gf 128) Unit Salt) : Whole :=
  { start with z := ⟨Salt, Unit, D, Long, 2 ^ 32, 1, 2 ^ 9, true, true⟩, co := .keyed () 0, sa }
theorem tree_fine (Salt D) [Fintype Salt] [Fintype D] [Nonempty Salt] [Nonempty D] (sa) : (heaped Salt D sa).Fine :=
  ⟨exact₁.1, Real.graded _, @finite_pt _ _ _ (inferInstanceAs (Finite (Math.Gf 128))) (inferInstanceAs (Finite Unit))
    (inferInstanceAs (Finite Unit)) (inferInstanceAs (Finite Node)) (inferInstanceAs (Finite (Option _))), trivial, rfl⟩
/-- The same heap for any relation on its bits. -/
@[reducible] def heapedOn (R : Rel start.G.K (Empty ⊕ start.Tail) Empty) (Salt D : Type) [Fintype Salt] [Fintype D] [Nonempty Salt] [Nonempty D]
    (sa : Salting R.St Unit Salt) : Whole :=
  { start with z := ⟨Salt, Unit, D, Long, 2 ^ 32, 1, 2 ^ 9, true, true⟩, co := .keyed () 0, R, sa }
theorem heap_fine {R} (h : Suits R) (Salt D) [Fintype Salt] [Fintype D] [Nonempty Salt] [Nonempty D] (sa) : (heapedOn R Salt D sa).Fine :=
  ⟨exact₁.1, h.1, @finite_pt _ _ _ h.2.1 h.2.2.1 h.2.2.2.1 (inferInstanceAs (Finite Node)) (inferInstanceAs (Finite (Option _))), trivial, rfl⟩
/-- The salt names the statement and the transcript runs, or the salt and the digests are hashes of 256 bits. -/
theorem whole_figure {R} (h : Suits R) : (∀ (Salt D : Type) [Fintype Salt] [Fintype D] [Nonempty Salt] [Nonempty D] i e,
      let F := heapedOn R Salt D (.direct i)
      Small (S := F.S) (wholeFaker F.G F.z F.tree F.cap (running (S := F.S) F.R F.X e) e rfl F.sa F.co) (.none _)) ∧
    let F := heapedOn R Long Long .hashed; Small (S := F.S) F.faker (.none _) := by
  refine ⟨fun Salt D _ _ _ _ i e => ?_, ?_⟩
  · have := wholeRuns (heapedOn R Salt D (.direct i)) e (heap_fine h ..) rfl
    simp only [meet, Coins.load, add_zero, bits, mul_one_div] at this
    rw [max_eq_left (one_div_le_one_div_of_le (by positivity) (by rw [← pow_mul]; exact pow_le_pow_right₀ one_le_two (by decide)))] at this
    exact whole_small this CipherWitness.rate fun _ _ _ _ s w hW n0 hn _ _ => runs_le s w hW n0 hn
  · have := (wholeSalted (heapedOn R Long Long .hashed) (heap_fine h ..)).2
    simp only [meet, Coins.load, zero_add, bits, h.2.2.2.2] at this
    have c := wholeSizes (heapedOn R Long Long .hashed) (Real.card_bits _) (Real.card_bits _) (Real.card_bits _)
      ((List.Nodup.length_le_card CipherWitness.tree_formed.1).trans (CipherWitness.card_leaf.trans_le (by norm_num)))
    exact whole_small this CipherWitness.rate fun _ _ _ _ s w hW n0 hn w' hW' =>
      salted_le (by norm_num) c le_rfl s w hW n0 hn ((met w' hW').trans (pw (by omega)))
/-- All bits are bits and one of them is 1, under each of 2^256 statements. -/
@[reducible] def tagged {K W : Type} [Field K] [Fintype W] (w₀ : W) : Rel K W Empty :=
  plain (St := Long) (NQ := W) (NH := Unit) (fun _ k x => x k ^ 2 - x k) fun _ _ x => x w₀ ^ 9 - 1
theorem tagged_suits {K W : Type} [Field K] [Fintype W] (w₀ : W) : Suits (tagged (K := K) w₀) :=
  ⟨⟨fun _ _ k => (Real.graded w₀).quad (1 : K) () k, fun _ _ l k => (Real.graded w₀).high (1 : K) () l k⟩, inferInstanceAs (Finite Long),
    inferInstanceAs (Finite Unit), inferInstanceAs (Finite Unit), rfl⟩
/-- A relation with 2^256 statements suits both forms. Any set T of them is served, and a salt that names the statement and a
running transcript exist. -/
theorem many_met {Q : Type} {RQ : Q → Type} (T : Set Long) : card Long = 2 ^ 256 ∧
    (let R := tagged (K := G.K) (W := Fin 128 ⊕ Fin 712) (.inl 0); let F := slimKeyed R (Long × Unit) Long (.direct (.refl _))
      Suits R ∧ Wits.Valid (S := F.S) (R := R) (RG := RQ) (fun s => pure (if s ∈ T then some (1, (), fun _ _ => ()) else none)) ∧
      Finite (Script (S := F.S) R (Long × Unit))) ∧
    let R := tagged (K := start.G.K) (W := Empty ⊕ start.Tail) (.inr (0 : Fin 840)); let F := heapedOn R (Long × Unit) Long (.direct (.refl _))
      Suits R ∧ Wits.Valid (S := F.S) (R := R) (RG := RQ) (fun s => pure (if s ∈ T then some (1, (), fun _ _ => ()) else none)) ∧
      Finite (Script (S := F.S) R (Long × Unit)) := by
  refine ⟨Real.card_bits _, ⟨tagged_suits _, fun s => ⟨trivial, fun y e => ?_⟩, ?_⟩, tagged_suits _, fun s => ⟨trivial, fun y e => ?_⟩, ?_⟩
  · cases (Option.ite_none_right_eq_some.1 e).2
    exact ⟨Real.holds_one (K := G.K) _, fun _ e => one_ne_zero (congrFun e (0 : Fin 128))⟩
  · let S := G.lean (Fin 128) (Fin 712) Empty (Bits (Fin 136)) 8 4
    have : Fintype S.First := haveI : Fintype S.Fix := inferInstance; inferInstance
    exact inferInstanceAs (Finite ((Long × (Long × Unit) × S.First × Unit) × Option ((Fin 4 → G.K) × (Fin 4 → G.K) × Unit) ×
      (Fin 1 → Option Unit) × Option ((Fin 8 → G.K) × G.K)))
  · cases (Option.ite_none_right_eq_some.1 e).2
    exact ⟨Real.holds_one (K := start.G.K) _, fun _ e => one_ne_zero (congrFun e (0 : Fin 840))⟩
  · exact inferInstanceAs (Finite ((Long × (Long × Unit) × start.S.First × Unit) × Option ((Fin 4 → G₁.K) × (Fin 4 → G₁.K) × Unit) ×
      (Fin 1 → Option Unit) × Option ((Fin 8 → G₁.K) × G₁.K)))

/-! ## Derived coins -/
section
variable (F : LeanForm) {G : Type} {RG : G → Type} (E : Env G RG) (wit : Wits (S := F.S) F.R RG) (r : F.z.Sent)
abbrev Foe := Attacker Unit (Ask G (Pt (S := F.S) F.R F.X) F.R.St Unit) (Ask.Reply RG Pt.Ans (Proof F.ops)) Prop
/-- The chance beside the simulator that draws salts. -/
def anew (p : Asker RG (Pt.Ans (S := F.S) (R := F.R) (X := F.X)) F.R.St Unit (Proof F.ops) Prop) : ℝ :=
  (rom E Pt.law).Pr ((resalted (hashedTells F.faker (F.tells _ F.faker)) r p).via wit.answer)
/-- The finder has chance 0 if the attacker asks for the proof and then hashes the statement, or hashes a false statement. It has chance 1
if the attacker hashes a true statement first. -/
theorem found_pins [Fintype F.R.St] (A : Foe F (RG := RG)) (s) : let ask := Ask.prove s (); let salt := Ask.hash (Pt.salt (S := F.S) s r)
    let P := anew F E wit r (finder wit (Pt.salt (S := F.S) · r) A)
    (A.tree () = script (.ret True) [ask, salt] → wit = (fun _ => wit s) → Leaves (·.isSome) (wit s) → P = 0) ∧
    (A.tree () = script (.ret True) [salt] → wit = (fun _ => pure .none) → P = 0) ∧
    (A.tree () = script (.ret True) [salt, ask, salt] → wit = (fun _ => wit s) → Leaves (·.isSome) (wit s) → P = 1) := by
  intro ask salt P
  have key {l} (hA : A.tree () = script (.ret True) l) (v : Prop) (h : ∀ s, Leaves (·.isSome ↔ v) (wit s)) :=
    leaves_via (leaves_map_iff (f := Prod.fst) (B := (· ↔ Early (Pt.salt (S := F.S) · r) (fun _ => v) l)).2
    (leaves_served (((finderPins _ _ _ _ _ _ _ wit (Pt.salt (S := F.S) · r) A l).1 hA).1 (fun _ => v) h)
      (anewHost (hashedTells F.faker (F.tells _ F.faker)) r) [])) wit.answer
  have all (e : wit = fun _ => wit s) (h : Leaves (·.isSome) (wit s)) (s') : Leaves (·.isSome ↔ True) (wit s') :=
    congrFun e s' ▸ leaves_mono h fun _ => iff_true_intro
  refine ⟨fun hA e h => pr_zero _ (leaves_mono (key hA True (all e h)) fun a i t => ?_),
    fun hA e => pr_zero _ (leaves_mono (key hA False fun _ => by rw [e]; exact Iff.intro nofun nofun) fun a i t => ?_),
    fun hA e h => pr_one _ (leaves_mono (key hA True (all e h)) fun a i => i.2 ⟨[], s, _, rfl, trivial, List.not_mem_nil⟩)⟩
  · obtain ⟨_ | ⟨_, _ | ⟨_, _ | _⟩⟩, s', b, e, -, n⟩ := i.1 t <;> unfold ask salt at e <;> cases e
    exact n (.head _)
  · exact (i.1 t).choose_spec.choose_spec.choose_spec.2.1
end
theorem derived_le {q d h n P u : ℝ} (d0 : 0 ≤ d) (h0 : 0 ≤ h) (n0 : 0 ≤ n) (p0 : 0 ≤ P) (s0 : 0 ≤ u) (s : u ≤ 1 / 2 ^ 200)
    (a : q * d * n ≤ 2 ^ 110) (b : d ≤ 2 ^ 20) (c : h ≤ 2 ^ 64) (e : n ≤ 2 ^ 40) : let J : ℝ := 4 * (0 : ℕ) + 14
    let x := 2 * J * √(q * d * n / 2 ^ 256); let ε := J * (h * n / 2 ^ 256 + n ^ 2 / 2 ^ 256) + 2 * n * u
    √(4 * d + 1) * (√(P + ε) + x) + x + ε ≤ 2049 * √P + 1 / 2 ^ 57 := by
  intro J x ε
  have j : J = 14 := by simp [J]
  have r : √(q * d * n / 2 ^ 256) ≤ 1 / 2 ^ 73 := Real.sqrt_le_iff.2 ⟨by positivity, (div_le_div_of_nonneg_right a (by positivity)).trans (by norm_num)⟩
  have x1 : x ≤ 28 / 2 ^ 73 := by simp only [x, j]; linarith
  have x0 : 0 ≤ x := by positivity
  have y : √(4 * d + 1) ≤ 2049 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  have z : ε ≤ 1 / 2 ^ 148 :=
    le_trans (b := J * (2 ^ 64 * 2 ^ 40 / 2 ^ 256 + (2 ^ 40) ^ 2 / 2 ^ 256 : ℝ) + 2 * 2 ^ 40 * (1 / 2 ^ 200)) (by unfold ε; gcongr) (by norm_num [j])
  have z0 : 0 ≤ ε := by positivity
  clear_value ε x
  have w : √(P + ε) ≤ √P + 1 / 2 ^ 74 := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [Real.sq_sqrt p0, Real.sqrt_nonneg P]⟩
  exact le_trans (b := 2049 * (√P + 1 / 2 ^ 74 + 28 / 2 ^ 73) + 28 / 2 ^ 73 + 1 / 2 ^ 148) 
    (by have v0 := Real.sqrt_nonneg (P + ε); generalize √(P + ε) = v at w v0; gcongr) (by linarith)
instance : Fintype py.R.St := inferInstanceAs (Fintype Unit)
/-- With lean.py's choices on each such relation, q d n ≤ 2^110, d ≤ 2^20, h ≤ 2^64 and n ≤ 2^40, the gap is at most 2049 √P + 2^-57 for
the finder's chance P. At P = 2^-58, which is q d / 2^128 for q = 2^50 and d = 2^20, this is below 2^-17. -/
theorem derived_figure {t : ℕ} {R : Rel G.K (Fin 128 ⊕ Fin t) Empty} [Fintype R.St] (hR : Suits R) :
    let F := slim R (sizes (2 ^ 48 / 9)) (.derived ()) .hashed
    ∀ {Q : Type} {RQ : Q → Type} (E : Env Q RQ) (wit : Wits (S := F.S) F.R RQ) (A : Foe F (RG := RQ)) (q d h n : ℕ),
    Math.Steady E → wit.Valid → A.Meets hashC (Law.Plain oraC · 1) q d h → Law.Calls proveC (A.tree ()).skel n →
    q * d * n ≤ 2 ^ 110 → d ≤ 2 ^ 20 → h ≤ 2 ^ 64 → n ≤ 2 ^ 40 →
    let P := anew F E wit () (finder wit (Pt.salt (S := F.S) · ()) A)
    let gap := |(rom E Pt.law).Pr ((A.shadow ()).via (proving wit F.ops.prove)) - anew F E wit () (A.shadow ())|
    gap ≤ 2049 * √P + 1 / 2 ^ 57 ∧ (P ≤ 1 / 2 ^ 58 → gap ≤ 1 / 2 ^ 17) := by
  intro F Q RQ E wit A q d h n hE hw hA hn a b c e P gap
  have m : F.R.more = 0 := hR.2.2.2.2
  have k₀ := leanDerived F () Q RQ E wit A q d h n (2 ^ 256) Crt.exact_9_112 hR.1 (slim_finite hR ..) rfl rfl (by positivity)
    (bits 256).ge (bits 256).ge hE hw (by convert hA using 4 with x _ x <;> cases x <;> rfl) (by convert hn using 2 with x; cases x <;> rfl)
  rw [m] at k₀
  have k : gap ≤ 2049 * √P + 1 / 2 ^ 57 := k₀.trans
    (derived_le (u := F.faker.stuck) d.cast_nonneg h.cast_nonneg n.cast_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      ((slim_stuck _ _ _ rfl rfl rfl).trans (pw (by omega))) (by exact_mod_cast a) (by exact_mod_cast b) (by exact_mod_cast c) (by exact_mod_cast e))
  refine ⟨k, fun hP => k.trans ?_⟩
  have : √P ≤ 1 / 2 ^ 29 := Real.sqrt_le_iff.2 ⟨by positivity, hP.trans (by norm_num)⟩
  clear_value P
  linarith
/-- An attacker that asks for a proof and then hashes the statement meets the counts, and the finder's term is zero. -/
theorem derived_served : let wit : Wits (S := py.S) py.R fun _ : Empty => Unit := fun _ => pure (some (1, (), fun _ _ => ()))
    let A : Foe py := ⟨bare, fun _ => 1, fun _ => script (.ret True) [.prove () (), .hash (.salt () ())]⟩
    wit.Valid ∧ A.Meets hashC (Law.Plain oraC · 1) 0 0 1 ∧ Law.Calls proveC (A.tree ()).skel 1 ∧
      anew py (.fixed nofun) wit () (finder wit (Pt.salt (S := py.S) · ()) A) = 0 :=
  ⟨valid, ⟨mass_bare, fun _ => ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩, ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩,
    (found_pins py _ _ () _ ()).1 rfl rfl rfl⟩
end Vrf.Vole.QHide
