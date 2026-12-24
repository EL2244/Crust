import Vrf.Symmetric.AnyKey.Proof.Ascon
import Vrf.Vole.Aes.Main
import Vrf.Vole.Proof.CompleteFigures
/-! # The Ascon VRF of the crate -/
noncomputable section
namespace Vrf.Symmetric.AsconVrf
open Classical Vrf.Core Vole Qrom Effort Fintype
open Common hiding beside right
open Quantum (Tabled)
open Nizk (World own)
variable {In : Type} {P : Cipher.Params}

theorem whole_ideal : Whole (Cipher.ideal P) :=
  Proof.whole_beside (Proof.whole_random _) (Proof.whole_beside (Proof.whole_table ..) (Proof.whole_table ..))
theorem whole_aes (u : Setting) : Whole (aesWorld In u) := Proof.whole_beside (Proof.whole_random _) whole_ideal
abbrev Apart (In : Type) (P : Cipher.Params) :=
  Two (Two (Ans expand In) Aes256) (Two (Cipher.Pt.Ans (P := P)) fun _ : Cipher.Blk × Bool × Cipher.Blk => Cipher.Blk)
/-- The oracles of the key, AES-256 among them, go first. -/
def apart : (c : Hash In ⊕ Cipher.Z P) → Prog _ (Apart In P) (Two (Ans expand In) (Cipher.V P) c)
  | .inl z => call (R := Apart In P) (.inl (.inl z))
  | .inr (.inl z) => call (R := Apart In P) (.inr (.inl z))
  | .inr (.inr (.inl c)) => call (R := Apart In P) (.inr (.inr c))
  | .inr (.inr (.inr c)) => call (R := Apart In P) (.inl (.inr (.inl c)))
theorem via_cipher {κ X : Type} [Fintype κ] [Fintype X] (i : Fintype (κ → Equiv.Perm X)) : Via (idealCipher κ X)
    (table (Keys.pair (unif (κ → Equiv.Perm X)) (.pure ())) (Keys.tabs Keys.cipher fun _ (_ : Empty) => ()))
    fun x => call (R := Two (fun _ => X) fun _ => Unit) (.inl x) := by
  obtain rfl : i = Pi.instFintype := Subsingleton.elim ..
  exact ((Via.left (E' := nothing)).trans (Via.tables (unif _) _ (.pure ()) _ (t := Keys.tabs Keys.cipher fun _ (_ : Empty) => ())
    (fun _ _ => rfl) fun _ _ => rfl)).congr fun _ => via_call ..
theorem via_apart : Via (beside (.random (law expand In)) (Cipher.ideal P)) (beside (beside (.random (law expand In))
    (table (Keys.pair (unif _) (.pure ())) (Keys.tabs Keys.cipher fun _ _ => ()))) (beside (.random Cipher.ν) (idealCipher _ _))) apart := by
  refine ((((Via.unassoc.trans Via.swap).trans ((via_cipher _).onLeft _)).onRight' _).trans Via.unassoc).congr fun x => ?_
  rcases x with x | x | x | x <;>
    simp only [Via.onRight, Via.unassocMap, Proof.swap, Proof.onLeft, Core.right, left, via_call, apart]
attribute [local irreducible] Law.Calls
theorem calls_stream {o n A} (c : Fin n → _) (r : _ → A) (d) : Law.Calls o (Keys.stream (V' := fun _ : Empty => Unit) c r d) n :=
  lawCalls_map _ (lawCalls_mono (Hop.calls_each (k := n) (n := 1) fun i =>
    Hop.calls_one (R := Two (fun _ => Math.Bits 128) fun _ : Empty => Unit) (.inl (d, true, c i))) (mul_one _).le)
theorem calls_pure {Q α : Type} {R : Q → Type} {o} (a : α) : Law.Calls o (pure a : Prog Q R α) 0 := by unfold Law.Calls; trivial
instance (x : Hash In) : Fintype (Ans expand In x) := by rcases x with (_ | _ | _) | _ <;> infer_instance
/-- Reading a statement costs 640 calls of AES-256, and no other call of the proof's oracles. -/
theorem calls_stmt {o : Cipher.Z P → Bool} {k} (ho : ∀ c, (o (.inr (.inr c))).toNat ≤ k) (pk x y) :
    Law.Calls (Sum.elim (fun _ => false) o) ((aesFrame In P).stmt pk x y) (k * 640) := by
  have f {α} (p : Prog _ (Ans expand In) α) : Law.Calls (Sum.elim (fun _ => false) o) (left (R' := Cipher.V P) p) 0 :=
    Nizk.calls_via_zero (fun _ => by exact Hop.calls_call _ le_rfl) p
  suffices h : Law.Calls Sum.isRight (expand.read (fun _ : PK × In => Block) pk) 640 by
    have rd : Law.Calls (Sum.elim (fun _ => false) o) (run (In := In) (shared P) (expand.read _ pk)) (k * 640) := by
      unfold run
      with_reducible refine Hop.calls_via h fun z => ?_
      rcases z with z | c | c
      exacts [f _, Hop.calls_call (R := Two (Ans expand In) (Cipher.V P)) (.inr (.inr (.inr c))) (by simpa using ho c), c.elim]
    with_reducible exact (aesFrame In P).calls_stmt rd x y
  have r (d) : Law.Calls Sum.isRight (Core.right (R := Ans expand In) (Keys.stream (V' := fun _ : Empty => Unit) Keys.counter Keys.rows d)) 320 :=
    Proof.calls_right.2 (calls_stream ..)
  have h (z) : Law.Calls Sum.isRight (expand.hash (fun _ : PK × In => Block) z) 0 := Hop.calls_call _ le_rfl
  exact lawCalls_bind (a := 0) (h _) fun _ => lawCalls_bind (a := 0) (h _) fun _ => lawCalls_bind (a := 0) (h _) fun _ =>
    lawCalls_bind (a := 320) (b := 320) (r _) fun _ => lawCalls_bind (b := 0) (r _) fun _ => calls_pure _
theorem shared_mono {W ε ε' M : ℝ} {J} (hW : 0 ≤ W) (hM : 0 ≤ M) (h : ε ≤ ε') : Select.sharedBound W ε M J ≤ Select.sharedBound W ε' M J := by
  unfold Select.sharedBound; gcongr
theorem crate_holds {u : Setting} (h : u.Crate) : ∃ B : ℝ, B ≤ 128 ∧ Aes.Holds u.G (2 ^ u.c) (2 ^ B) (2 ^ (-140 : ℝ)) ∧ 2 ^ 32 ≤ 2 ^ (u.b - 64) / 9 := by
  obtain ⟨s, hs, hG, hb, hc⟩ := h
  have sh (τ b) (h : ∀ i, 0 < Crt.depth τ b i) : Aes.Shares (Crt.even τ b) τ b := ⟨rfl, fun i => Nat.sub_add_cancel (h i)⟩
  rw [hG, hb, hc]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact ⟨_, by norm_num, Aes.Main.crate.1 _ (sh _ _ (by decide)) _ le_rfl, by norm_num⟩
  · exact ⟨_, by norm_num, Aes.Main.crate.2.1 _ (sh _ _ (by decide)) _ le_rfl, by norm_num⟩
  · exact ⟨_, by norm_num, Aes.Main.crate.2.2 _ (sh _ _ (by decide)) _ le_rfl, by norm_num⟩
theorem crateAnyKey (H : Cipher.SoundNamed) : CrateAnyKey := fun In u hu hw => by
  obtain ⟨ok, ex, -, -, -, -, fg⟩ := sets In u hu hw
  obtain ⟨B, hB, holds, thr⟩ := crate_holds hu
  obtain ⟨flat, gr, bo, -⟩ := constraints In u.G.K
  let P := params In u
  have one : Set.range P.quad ⊆ {fun n x => quad x n} := by rintro _ ⟨s, rfl⟩; rfl
  have snd : P.Sound := ⟨ok, ex.inj, gr, thr, (Set.finite_singleton _).subset one, by
    have : ((Set.range P.quad).ncard : ℝ) ≤ 1 := by exact_mod_cast (Set.ncard_le_ncard one).trans (Set.ncard_singleton _).le
    exact (Real.logb_nonpos one_lt_two (Nat.cast_nonneg _) this).trans (by positivity)⟩
  have er : Cipher.err P (2 ^ B) ≤ 1.00001 / 2 ^ 128 := by
    have n : ((2 : ℝ) ^ B) ^ 3 / 6 / 2 ^ 512 ≤ 1 / 2 ^ 128 := by
      have : (2 : ℝ) ^ B ≤ 2 ^ 128 := by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le one_le_two (by exact_mod_cast hB)
      calc _ ≤ ((2 : ℝ) ^ 128) ^ 3 / 6 / 2 ^ 512 := by gcongr
        _ ≤ _ := by rw [show 512 = 128 * 4 from rfl, pow_mul]; generalize hx : (2 : ℝ) ^ 128 = x
                    have : 0 < x := hx ▸ by positivity
                    rw [div_div, div_le_div_iff₀ (by positivity) this]; nlinarith [pow_pos this 4]
    have m : (max 2 ((P.dm : ℝ) + 1)) = 9 := by norm_num [P]
    calc _ ≤ (1 + 1 / 2 ^ 19) * (1 / 2 ^ 128 : ℝ) := by
          unfold Cipher.err; rw [m]; gcongr; exact max_le n (max_le le_rfl fg)
      _ ≤ _ := by norm_num
  have e140 : (2 : ℝ) ^ (-140 : ℝ) = 1 / 2 ^ 140 := by rw [Real.rpow_neg zero_le_two, one_div, ← Real.rpow_natCast]; norm_num
  have e0 : 0 ≤ Cipher.err P (2 ^ B) := mul_nonneg (by positivity) (le_max_of_le_right (le_max_of_le_left (by positivity)))
  have hE := Proof.whole_tabled (whole_aes (In := In) u) all
  have r : (Sum.isRight : Hash In ⊕ Cipher.Z P → Bool) = Sum.elim (fun _ => false) all := funext fun | .inl _ | .inr _ => rfl
  have c₁ (pk x y) : Law.Calls Sum.isRight ((aesFrame In P).stmt pk x y) 640 := r ▸ calls_stmt (k := 1) (fun _ => le_rfl) pk x y
  have v (s π) : (aesSystem P Stmt.name 0).verify s π = (naming (R := P.R) (Cipher.ops P) Stmt.name).verify s π := if_pos trivial
  have bv (s π) : Brief ((aesSystem P Stmt.name 0).verify s π) (Cipher.nv P) := v s π ▸ brief_cipher ..
  refine anyKey_of_firm hE (fun e m A f l => le_trans ((aesFrame In P).firm (aesSystem P Stmt.name 0) hE
    (framed In _ _ _ _ expand _ _ _ _ u.G (Bits (Fin u.c)) _).1 (fun s π => (bv s π).1) c₁ (fun s π => calls_own (bv s π))
    (s := fun e => cipherErr P 640 (2 ^ B) (2 ^ (-140 : ℝ)) e + 1 / 2 ^ 1000) (fun e => ?_)
    (fun e => (aesFrame In P).sound_cipher H Stmt.name _ (.refl _) v (fun _ => rfl) (failing P.R rfl)
      (fun s h => (flatSound P.S P.R flat _ bo).1 s h () () trivial) snd holds (by norm_num) c₁ (calls_stmt (k := 0) fun _ => le_rfl) _ e)
    (fun e m A => ambiguous_le (Keys.theoremACounter _ _ _ _ _ _) _ _ _ (Proof.whole_tabled (Proof.whole_beside (Proof.whole_random _)
      (Proof.whole_table ..)) _) via_apart (fun | .inl _ | .inr (.inl _) | .inr (.inr (.inl _)) | .inr (.inr (.inr _)) => reads_call rfl le_rfl)
      (fun _ => rfl) (fun | .inl _ => rfl) _ e m A) e m A f l) ?_) _
  · refine add_nonneg ?_ (div_nonneg zero_le_one (pow_nonneg zero_le_two _))
    have := e.work_nonneg (2 * 640 + Cipher.nv P + 1)
    cases e <;> simp only [cipherErr, Select.sharedBound] <;> positivity
  refine add_le_add (add_le_add ?_ le_rfl) (le_of_eq (by ring))
  cases e with
  | classical h =>
    have : ((h + m * (640 + Cipher.nv P) : ℕ) + (2 * 640 + Cipher.nv P + 13 : ℕ) : ℝ) = h + ((m + 1) * (640 + Cipher.nv P) + 653 : ℕ) := by
      push_cast; ring
    simp only [cipherErr, add, Effort.work, this, e140]
    refine add_le_add ?_ le_rfl
    calc _ ≤ _ * (1.00001 / 2 ^ 128 + 1 / 2 ^ 140 : ℝ) := by gcongr
      _ ≤ _ * (1.001 / 2 ^ 128 : ℝ) := by gcongr; norm_num
      _ = _ := by ring
  | quantum q d h =>
    have : h + m * (640 + Cipher.nv P) + (2 * 640 + Cipher.nv P + 1) = h + ((m + 1) * (640 + Cipher.nv P) + 641) := by ring
    simp only [cipherErr, add, Effort.work, this, e140, mul_one_div]
    exact add_le_add le_rfl (shared_mono (sq_nonneg _) (pow_nonneg zero_le_two _) er)
theorem crateCorrect : CrateCorrect := fun In u hu hw => by
  obtain ⟨-, ex, -, ch, -, th, -⟩ := sets In u hu hw
  obtain ⟨fl, gr, bo, -⟩ := constraints In u.G.K
  let P := params In u
  have hO := plain_naming (Cipher.ops_plain (P := P)) Stmt.name
  obtain ⟨hv, hA⟩ := fixed_accepts (O := naming (R := P.R) (Cipher.ops P) Stmt.name) Cipher.ops_correct hO ex gr ((), fun _ _ => ())
    (Faker.naming (Cipher.faker P) _) True 0
  obtain ⟨-, -, ca, ho, -⟩ := flatSound P.S P.R fl ((), fun _ _ => ()) bo
  refine (aesFrame In P).correct _ (Proof.whole_tabled (whole_aes u) _)
    ((framed In _ _ _ _ expand _ _ _ _ u.G (Bits (Fin u.c)) _).2.2 _ _ _ _).1 hv hA (fun B => ?_) _
  let : Fintype (naming (R := P.R) (Cipher.ops P) Stmt.name).C.D := inferInstanceAs (Fintype Cipher.Dg)
  refine (incomplete_all (O := naming (R := P.R) (Cipher.ops P) Stmt.name) Cipher.ops_correct hO ex gr ho ca (Cipher.tabled P)
    (Φ := Cipher.Φ P (List.finRange _)) Cipher.Φ_step Cipher.Φ_one (Even.pow_nonneg ⟨2 ^ 31, by norm_num⟩ _)
    (Cipher.Φ_start (List.nodup_finRange _) List.length_finRange th) _ _ _ _ B).trans ?_
  obtain ⟨s, hs, -, hb, -⟩ := hu
  have b : 109 ≤ u.b ∧ u.b ≤ 128 := by rw [hb]; clear hb; revert s; decide
  have := (stallFigures u.b 9 b.1 b.2 (by norm_num) le_rfl).2
  have c : (card Cipher.Dg : ℝ) = 2 ^ 256 := by rw [card_fun, ZMod.card, card_fin]; norm_cast
  rw [Nat.card_eq_fintype_card, show card P.G.Chal = 2 ^ u.b from ch, Nat.cast_pow, Nat.cast_ofNat]
  calc _ ≤ (2 : ℝ) ^ 256 * (1 / 2 ^ 1300) := mul_le_mul c.le this (Even.pow_nonneg ⟨2 ^ 31, by norm_num⟩ _) (by positivity)
    _ = _ := by rw [show 1300 = 256 + 1044 from rfl, pow_add]; field_simp
end Vrf.Symmetric.AsconVrf
