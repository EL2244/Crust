import Vrf.Symmetric.Proof.Loose
import Vrf.Symmetric.Statement.AsconSecret
import Vrf.Symmetric.Ascon.Proof.Frame
import Vrf.Vole.AesHide.Main
import Vrf.Vole.Hide.Main
import Vrf.Vole.AesHide.Witness.Premises
/-! # The Ascon VRF is pseudorandom if the listing game is hard -/
noncomputable section
namespace Vrf.Symmetric
open Classical Vrf.Core Function Vole Fintype
open Common hiding right
open Nizk (World own)

theorem recast_recast {Z : Type} {V : Z → Type} {S : Shape} {R : Rel S.K S.Wit S.Pad} {O : Ops R Z V} {n n' : R.St → R.St}
    {p : Prog Z V (Option (Proof (naming O n)))} {p' : Prog Z V (Option (Proof (naming O n')))} (h : Option.map recast <$> p = p') :
    p = Option.map recast <$> p' := by
  rw [← h, Functor.map_map]; exact (id_map p).symm.trans (congrArg (· <$> p) (funext fun | none => rfl | some _ => rfl))
theorem renamings : Renaming := by
  refine ⟨fun F W K U U' name M once t σ s w hs h h' e hσ => ?_, fun P name t t' σ s w hy hσ => ?_⟩
  · change _ = _ <$> (F.ops.system F.faker U F.co.once F.t).prove s w
    simp only [ Ops.system, via_bind, via_sample, _root_.map_bind, h, h', e, id]
    exact bind_congr fun y => recast_recast ((prove_via (lean_blind F) (fun z hz => hashedSubjects.relay_none hz) (n' := id) (x := (s, y.2))
      (lean_sees F hs (σ := fun s => pure (σ s)) (s := name s) (congrArg pure hσ)) y.1).trans (via_self _))
  · simp only [AsconVrf.aesSystem, Cipher.system₂, Ops.system, via_bind, via_sample, _root_.map_bind]
    refine bind_congr fun y => recast_recast ((prove_via cipher_blind (fun z hz => saltSubjects.relay_none ?_) (n' := id) (x := (s, y.2))
      (cipher_sees (fun z hz => saltSubjects.relay_none ?_) hy ?_) y.1).trans (via_self _))
    · rcases z with z | z; (cases z <;> first | rfl | cases hz); rfl
    · rcases z with z | z; (cases z <;> first | rfl | cases hz); rfl
    · simp only [Subjects.relay, saltSubjects, Option.elim_some, pure_bind, id_map]; rw [hσ]; rfl

namespace AsconVrf
variable {In Z Z' : Type} {V : Z → Type} {V' : Z' → Type} {X : Keys.Expand T V'} {e : (z : Z') → Prog Z V (V' z)} {he h₁ h₂}
  {m : Z → Bool} {j : ℕ} (c₁ : ∀ d, Law.Calls m ((X.x₁ d).via e) j) (c₂ : ∀ d, Law.Calls m ((X.x₂ d).via e) j)
theorem run_right {α} (p : Prog Z' V' α) : run (X := X) (In := In) e (right p) = right (p.via e) := by
  simp only [run, Core.right, via_via, via_call]
theorem run_hash (z) : Law.Calls (Sum.elim (fun _ => false) m) (run (In := In) e (X.hash _ z)) 0 := ⟨le_rfl, fun _ => trivial⟩
theorem run_bind {α β} (p : X.Run (fun _ : PK × In => Block) α) (f : α → X.Run _ β) : run e (p >>= f) = run e p >>= fun a => run e (f a) :=
  via_bind ..
include c₁ c₂
theorem read_calls (pk) : Law.Calls (Sum.elim (fun _ => false) m) ((frame X In e he h₁ h₂).read pk) (2 * j) := by
  simp only [Keys.Expand.read, run_bind, run_right]
  exact Hop.calls_le (run_hash _) (fun _ => Hop.calls_add (run_hash _) fun _ => Hop.calls_add (run_hash _) fun _ =>
    Hop.calls_add (calls_right (c₁ _)) fun _ => Hop.calls_add (m := 0) (calls_right (c₂ _)) fun _ => trivial) (by omega)
theorem keygen_calls : Law.Calls (Sum.elim (fun _ => false) m) (frame X In e he h₁ h₂).keygen (2 * j) := by
  refine fun s _ k _ => Law.calls_map.2 ?_
  simp only [Keys.Expand.commit, run_bind, run_right]
  exact Hop.calls_le (run_hash _) (fun _ => Hop.calls_add (Hop.calls_add (run_hash _) fun _ => calls_right (c₁ _)) fun _ =>
    Hop.calls_add (m := 0) (Hop.calls_add (run_hash _) fun _ => calls_right (c₂ _)) fun _ => trivial) (by omega)
omit c₁ c₂
theorem isRight_eq {G : Type} : (Sum.isRight : G ⊕ Z → Bool) = Sum.elim (fun _ => false) fun _ => true := funext fun c => by cases c <;> rfl
attribute [local irreducible] Law.Calls in
theorem stream_calls (P : Cipher.Params) (m : Cipher.Z P → Bool) (j : ℕ) (h : ∀ c, (m (.inr (.inr c))).toNat ≤ j) (d) :
    Law.Calls m ((expand.x₁ d).via (shared P)) (320 * j) := by
  have (n : ℕ) (c : Fin n → _) : Law.Calls m ((each n fun i => left (call (R := fun _ : Math.Bits 256 × Bool × Math.Bits 128 => Math.Bits 128)
      (d, true, c i))).via (shared P)) (n * j) := by
    rw [via_each]; exact Hop.calls_each fun _ => Hop.calls_call _ (h _)
  exact via_map (shared P) _ _ ▸ Law.calls_map.2 (this 320 _)
theorem bad_keys (E : Env _ (Two (Ans X In) V)) (hE : Math.Steady E) (he h₁ h₂) :
    E.Pr ((¬ offset ·.2 ≠ 0) <$> (frame X In e he h₁ h₂).keygen) ≤ 1 / 2 ^ 128 := by
  refine hE.one fun g => ?_
  rw [Math.fixed_pr, ← mass_offset 0, mass, ← mean_ind_true, ← mean_ind]
  simp only [Math.fixed_map, Math.fixed_seq, Math.fixed_sample, mean_map, mean_bind, mean_const, not_not]
  rfl
theorem crateSecret : CrateSecret := fun In _ u _ ν hc hw hν A q n hA => by
  obtain ⟨ok, ex, -⟩ := sets In u hc hw
  have hW : Whole (Env.random (law expand In)) := Proof.whole_random _
  have a := stream_calls (params In u)
  have : Finite (St In) := Finite.of_injective (fun s => (s.pk, s.x, s.y, s.d, s.h)) (by rintro ⟨⟩ ⟨⟩ ⟨⟩; rfl)
  have := hidden _ _ _ _ _ _ _ _ (aesFrame In (params In u)) _ _ (aesSystem (params In u) Stmt.name 0) (Cipher.system₂ (params In u) (2 * ν))
    saltSubjects dress (aesWorld In u) _ (wary _) (fun _ => True) True (0 : Block) (Cipher.hideErr₂ (params In u) ν)
    (steady_of_tabled (Proof.whole_tabled (Proof.whole_beside hW (Proof.whole_beside (Proof.whole_random _)
      (Proof.whole_beside (Proof.whole_table ..) (Proof.whole_table ..)))) _))
    ((looseWorlds _ _ _ (Proof.whole_tabled hW _)).2.2 _ hW) (fun σ s w => renamings.2 (params In u) Stmt.name _ _ σ s w rfl)
    (keygen_calls (j := 320 * 0) (a _ 0 fun _ => le_rfl) (a _ 0 fun _ => le_rfl))
    (read_calls (j := 320 * 0) (a _ 0 fun _ => le_rfl) (a _ 0 fun _ => le_rfl))
    (honest _ _ _ _ _ _ _ (fun _ _ _ h => holds_witness h) fun _ => rfl)
    ⟨fun z => !(z matches .inr (.inr _)), fun z hz => ?_, keygen_calls (j := 320 * 0) (a _ 0 fun _ => le_rfl) (a _ 0 fun _ => le_rfl),
      read_calls (j := 320 * 0) (a _ 0 fun _ => le_rfl) (a _ 0 fun _ => le_rfl)⟩ (fun _ => rfl)
    (fun s s' h => by rcases h with rfl | ⟨rfl, -⟩ <;> rfl)
    (fun _ g s w => ⟨_, (Math.fixed_seq ..).trans ((congrArg (PMF.bind · _) (Math.fixed_sample ..)).trans ((PMF.pure_bind ..).trans
      (fixed_eq_val g (Cipher.noDraw_prove _ _))))⟩) (absurd trivial)
    (fun B q n f => ((watchCounts.2 _ _ _ B).symm ▸ Cipher.hides₂ _ ν inferInstance inferInstance inferInstance ok ex
      (constraints In u.G.K).2.1 hν _ _ _ B q n f :)) _ (unif Cipher.Dg) A q n (2 * (320 * 1)) (2 * (320 * 1))
    (isRight_eq ▸ keygen_calls (a _ 1 fun _ => le_rfl) (a _ 1 fun _ => le_rfl))
    (isRight_eq ▸ read_calls (a _ 1 fun _ => le_rfl) (a _ 1 fun _ => le_rfl)) hA.1 hA.2
  · rw [Nizk.pr_zero _ (Hop.leaves_map _ fun _ => not_not.2 trivial), add_zero] at this
    exact this
  · rcases z with z | z | z
    exacts [absurd rfl hz, absurd rfl hz, ⟨rfl, fun u v => (congrArg (List.take _) (List.flatMap_eq_nil_iff.2 fun y _ => by cases y.2 <;> rfl)).trans List.take_nil⟩]
section
variable (In) (G : Gadget) (c : ℕ) (s : Sizes)
theorem hash_keygen {m} : Law.Calls (Sum.elim (fun _ => false) m) (hashFrame In V).keygen 0 :=
  keygen_calls (X := direct) (e := (·.elim)) (he := (·.elim)) (h₁ := fun _ => trivial) (h₂ := fun _ => trivial) (j := 0) (fun _ => trivial) fun _ => trivial
theorem hash_read {m} (pk) : Law.Calls (Sum.elim (fun _ => false) m) ((hashFrame In V).read pk) 0 :=
  read_calls (X := direct) (e := (·.elim)) (he := (·.elim)) (h₁ := fun _ => trivial) (h₂ := fun _ => trivial) (j := 0) (fun _ => trivial) (fun _ => trivial) pk
theorem hashed_le (co t) {ε} (H : (leanHiding (lean In G c s co t) ((), fun _ _ => ())).Hides Pt.law ε) (A q n) (hA : Spends A q n) :
    ((hashed In G c s co).system ((hashed In G c s co).lasting 1 false true)).pseudorandom
      (beside (hashWorld In G c s) (.random fun _ => unif Cipher.Dg)) (fun _ => unif Cipher.Dg) A ≤
      ε q n + 1 / 2 ^ 128 + (hashFrame In _).keyed.listing (hashWorld In G c s) (hashedLister In G c s co t A) := by
  have hT := Proof.whole_tabled (Proof.whole_random (law direct In)) fun _ => true
  have hE : Math.Steady (hashWorld In G c s) := fun ι _ p a b h => by
    simp only [hashWorld, (Via.rom _).pr, via_self]; exact steady_of_tabled (Qrom.Normal.tabled_beside hT _) ι p a b h
  have := hidden _ _ _ _ _ _ _ _ (hashFrame In _) _ _ (hashSystem (lean In G c s co 0) ((), fun _ _ => ()) Stmt.name)
    (leanHiding (lean In G c s co t) ((), fun _ _ => ())) hashedSubjects dress (hashWorld In G c s) _ .none (offset · ≠ 0) False
    (0 : Block) _ hE ((looseWorlds _ _ _ hT).1 _ _ _ _ _ hashedSubjects_law)
    (fun σ s w => renamings.1 (lean In G c _ co t) _ _ _ _ _ _ _ _ σ s w rfl rfl rfl rfl) (isRight_eq ▸ hash_keygen In) (isRight_eq ▸ hash_read In)
    ((framed In _ _ _ _ _ _ _ _ _ G _ _).2.2 _ _ _ _).2 ⟨fun _ => true, fun _ h => absurd rfl h, hash_keygen In, hash_read In⟩ (fun _ => rfl)
    (fun s s' h => by rcases h with rfl | ⟨rfl, -⟩ <;> rfl) False.elim (fun _ _ => rfl)
    (fun B q n f => ((watchCounts.1 _ _ _ _ _ _ _ B).1.symm ▸ H _ _ _ B q n f :)) _ (unif Cipher.Dg) A q n 0 0
    (isRight_eq ▸ hash_keygen In) (isRight_eq ▸ hash_read In) hA.1 hA.2
  have b := bad_keys (hashWorld In G c s) hE (e := (·.elim)) (·.elim) (fun _ => trivial) fun _ => trivial
  exact this.trans ((add_le_add_right b _).trans_eq (add_right_comm ..))
end
theorem hashedSecret : HashedSecret := fun In G c s co t M ex hu ht h0 ap hD hC => by
  have H := leanHidesDirect (lean In G c s co t) _ _ _ _ _ _ M ((directCases _ _).2 ((), fun _ _ => ())) ex (constraints In G.K).2.1 hu ht h0
    (by simpa using ap) hD (by simpa using hC)
  exact hashed_le In G c s co t H
theorem hashedFigure : HashedFigure := fun In G c b s r ex h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ A q n hA => by
  have H := leanHidesAt (lean In G c s (.derived r) 1) _ _ _ _ _ _ r b 9 ((directCases _ _).2 ((), fun _ _ => ())) ex (constraints In G.K).2.1
    rfl rfl (show (2 : ℝ) ^ 256 ≤ card s.Salt by rw [h₁]; norm_num) h₂
    (by simpa [← pow_mul] using Nat.pow_le_pow_right two_pos h₃) h₄ h₅ (by decide) le_rfl h₆ h₇ h₈ h₉
  refine ⟨hashed_le In G c s _ 1 H.1 A q n hA, fun l h pk hl hh => ?_⟩
  have := reductionCounts _ _ _ _ _ _ _ _ (hashFrame In _) _ _ (hashSystem (lean In G c s (.derived r) 0) ((), fun _ _ => ()) Stmt.name)
    (leanHiding (lean In G c s (.derived r) 1) ((), fun _ _ => ())) hashedSubjects dress .none False (0 : Block) _ (unif Cipher.Dg) A q n l h 0 pk
    (isRight_eq ▸ hash_read In) hA.1 hA.2 hl hh
  exact ⟨this.1, Law.calls_mono (this.2.1 0 fun _ => le_rfl) (by omega), (this.2.2.1 1 0 H.2 fun _ _ => trivial).imp fun _ h => by omega⟩
theorem crate_sizes (In : Type) (u : Setting) (h : u.Crate) :
    Cipher.keys (params In u) ≤ 2 ^ 10 ∧ 10 ^ 5 ≤ Cipher.nvHide (params In u) ∧ 2 ^ 41 ≤ (params In u).thr := by
  obtain ⟨G, b, c, _, _, _, _, _⟩ := u
  obtain ⟨⟨τ, b', c'⟩, hs, hG, hb, hc⟩ := h
  dsimp only at hG hb hc; subst hG hb hc
  have e : card (Crt.even τ b).E = 312 := Nat.card_eq_fintype_card.symm.trans Crt.card_products
  have f : ∀ x ∈ [(9, 112, 136), (14, 117, 152), (7, 109, 136)],
      ∑ i : Fin x.1, (Crt.depth x.1 x.2.1 i - 1 + (x.2.2 + 712 + 12 * (Crt.depth x.1 x.2.1 i - 1 + 1) + 127) / 128 + 1) + 2 * 312 ≤ 2 ^ 10 ∧
      10 ^ 5 ≤ ∑ i : Fin x.1, 2 ^ (Crt.depth x.1 x.2.1 i - 1 + 2) * ((x.2.2 + 712 + 12 * (Crt.depth x.1 x.2.1 i - 1 + 1) + 127) / 128 + 2) + 8288 ∧
      2 ^ 41 ≤ 2 ^ (x.2.1 - 64) / 9 := by decide +kernel
  obtain ⟨f₁, f₂, f₃⟩ := f _ hs
  refine ⟨by rw [Cipher.keys, e]; exact f₁, f₂.trans ?_, f₃⟩
  have g (a e k : ℕ) : a + 8288 ≤ a + 4 * e + 4 * (128 + 712 + 8 + 904) + 1280 + k + 16 := by omega
  exact g ..
theorem hideErr_le (P : Cipher.Params) (hk : Cipher.keys P ≤ 2 ^ 10) (hn : 10 ^ 5 ≤ Cipher.nvHide P) (hc : 2 ≤ card P.G.Chal)
    (lo : 2 ^ 41 ≤ P.thr) (hi : P.thr ≤ 2 ^ 64) (q n ν : ℕ) (e : ℝ) (h : n ≤ 2 ^ 64) (hν : ν = 2 ∧ e = 1 / 2 ^ 36 ∨ ν = 4 ∧ e = 0) :
    Cipher.hideErr₂ P ν q n ≤ e +
      (q + 3 * n * Cipher.nvHide P) / 2 ^ 131 + (ν * (q + 3 * n * Cipher.nvHide P) / 2 ^ 128) ^ 2 := by
  have c : (2 : ℝ) ≤ card P.G.Chal := by exact_mod_cast hc
  have l : (2 : ℝ) ^ 41 ≤ P.thr := by exact_mod_cast lo
  have u : (P.thr : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hi
  have c1 : 1 / (card P.G.Chal : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le zero_lt_two c
  have c0 : 0 ≤ 1 / (card P.G.Chal : ℝ) := by positivity
  have b : (Cipher.faker P).stuck ≤ 1 / 2 ^ 128 := (Cipher.stuck_le P hi (by omega) _ rfl).trans
    (Cipher.pow_small (by clear hk hn h hc lo hi hν; nlinarith) (by clear hk hn h hc lo hi hν; nlinarith) _ rfl)
  have k : (Cipher.keys P : ℝ) ≤ 2 ^ 10 := by exact_mod_cast hk
  have v : (10 : ℝ) ^ 5 ≤ Cipher.nvHide P := by exact_mod_cast hn
  have n' : (n : ℝ) ≤ 2 ^ 64 := by exact_mod_cast h
  have n0 : (0 : ℝ) ≤ n := by positivity
  have a : Cipher.crowd P ν n ≤ e + n / 2 ^ 128 := by
    rcases hν with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have : (n.choose 3 : ℝ) ≤ n ^ 3 / 6 := by
        simpa only [show (Nat.factorial 3 : ℝ) = 6 by norm_num [Nat.factorial]] using Nat.choose_le_pow_div (α := ℝ) 3 n
      calc _ ≤ (2 ^ 64) ^ 3 / 6 * (2 ^ 10) ^ (2 + 1) / (2 ^ 128 : ℝ) ^ 2 := by
            rw [Cipher.crowd]; gcongr; exact this.trans (by gcongr)
        _ ≤ _ := le_add_of_le_of_nonneg (by norm_num) (by positivity)
    have : (n.choose 5 : ℝ) ≤ n ^ 5 := by exact_mod_cast Nat.choose_le_pow n 5
    calc _ ≤ n ^ 5 * (2 ^ 10) ^ (4 + 1) / (2 ^ 128 : ℝ) ^ 4 := by rw [Cipher.crowd]; gcongr
      _ = n * n ^ 4 * (2 ^ 10) ^ (4 + 1) / (2 ^ 128 : ℝ) ^ 4 := by ring
      _ ≤ n * (2 ^ 64) ^ 4 * (2 ^ 10) ^ (4 + 1) / (2 ^ 128 : ℝ) ^ 4 := by gcongr
      _ ≤ _ := by linarith
  have hν' : (ν : ℝ) ≤ 4 := by rcases hν with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num
  simp only [Cipher.hideErr₂]
  generalize hN : (q + 3 * n * Cipher.nvHide P : ℝ) = N
  have N₁ : 3 * n * 10 ^ 5 ≤ N := by rw [← hN]; exact le_add_of_nonneg_of_le (by positivity) (by gcongr)
  have := mul_le_mul_of_nonneg_left b n0
  have : (3 * ν * n * Cipher.keys P : ℝ) ≤ 3 * 4 * n * 2 ^ 10 := by gcongr
  have := mul_le_mul_of_nonneg_right n' (show 0 ≤ N by linarith)
  linarith
attribute [local irreducible] Law.Calls Ends Cipher.hideErr₂ Cipher.nvHide in
theorem crateFigure : CrateFigure := fun In _ u _ ν e hc hw hν A q n hA => by
  obtain ⟨k, v, lo⟩ := crate_sizes In u hc
  obtain ⟨-, -, -, ch, -, hi, -⟩ := sets In u hc hw
  refine ⟨fun h => (crateSecret In u ν hc hw (by omega) A q n hA).trans (add_le_add_left ?_ _), fun l h pk hl hh => ?_⟩
  · refine (hideErr_le _ k v (ch ▸ Nat.le_self_pow (fun e => ?_) 2) lo hi _ n ν e h hν).trans_eq (by push_cast; rfl)
    rw [show (params In u).thr = 2 ^ (u.b - 64) / 9 from rfl, e] at lo; exact absurd lo (by decide)
  have a := stream_calls (params In u)
  have := reductionCounts _ _ _ _ _ _ _ _ (aesFrame In (params In u)) _ _ (aesSystem (params In u) Stmt.name 0) (Cipher.system₂ (params In u) (2 * ν))
    saltSubjects dress (wary _) True (0 : Block) _ (unif Cipher.Dg) A q n l h (2 * (320 * 1)) pk
    (isRight_eq ▸ read_calls (a _ 1 fun _ => le_rfl) (a _ 1 fun _ => le_rfl)) hA.1 hA.2 hl hh
  refine ⟨this.1, Law.calls_mono (this.2.1 1 fun z => ?_) (le_of_eq (by rw [one_mul, add_assoc])), this.2.2.1 (2 * ν) _ (fun _ _ => List.length_take_le ..) fun s π => Cipher.calls_verify (P := params In u) s π⟩
  rcases z with z | z; (cases z <;> simp [wary, Cipher.salted]); simp [wary, Cipher.salted]
end AsconVrf
end Vrf.Symmetric
