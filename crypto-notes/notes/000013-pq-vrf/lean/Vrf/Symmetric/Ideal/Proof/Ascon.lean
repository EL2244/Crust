import Vrf.Symmetric.Ideal.Proof.Games
import Vrf.Symmetric.Statement.AsconIdeal
import Vrf.Symmetric.Keys.Proof.Binds
/-! # The Ascon VRF as a mode -/
noncomputable section
namespace Vrf.Symmetric.AsconVrf
open Common hiding right
open Classical Vrf.Core Vrf.Ascon Matrix Qrom Function Fintype
open Vole (val val_via val_bind val_map val_pure val_call noDraw_via noDraw_call noDraw_map fixed_eq_val)
open Keys (Key lift place half)
set_option exponentiation.threshold 600
variable {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} (X : Keys.Expand T V') (In : Type) (e : (z : Z') → Prog Z V (V' z))

theorem card_block : card Block = 2 ^ 320 := by simp [Block, State, Lane]
theorem halves_inj : Injective fun s : Block => (half 0 s, half 1 s) := fun s t h => funext fun i => funext fun j => by
  have hj := ZMod.val_lt j
  have key (b : Fin 2) (r : Fin 160) (u : 160 * b.val + r.val = 64 * i.val + j.val) (s : Block) : half b s r = s i j := by
    have e1 : (⟨(160 * b.val + r.val) / 64, by omega⟩ : Fin 5) = i := Fin.ext (by simp only; omega)
    have e2 : ((160 * b.val + r.val : ℕ) : ZMod 64) = j := by
      rw [u, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, show ((64 : ℕ) : ZMod 64) = 0 from rfl, zero_mul, zero_add]
    rw [half, e1, e2]
  by_cases c : 64 * i.val + j.val < 160
  · rw [← key 0 ⟨_, c⟩ (by simp) s, ← key 0 ⟨_, c⟩ (by simp) t, (Prod.mk.inj h).1]
  · rw [← key 1 ⟨64 * i.val + j.val - 160, by omega⟩ (by simp; omega) s, ← key 1 ⟨64 * i.val + j.val - 160, by omega⟩ (by simp; omega) t, (Prod.mk.inj h).2]
def halves : Block ≃ Math.Bits 160 × Math.Bits 160 :=
  .ofBijective _ ((bijective_iff_injective_and_card _).2 ⟨halves_inj, by rw [card_block]; simp⟩)
def placeHom : Key →+ Block := .mk' place fun a b => by
  funext i j; fin_cases i <;> simp [place]; split <;> simp
def maskHom : Key →+ Block := .mk' mask fun a b => by
  rw [mask, mask, mask, ← lin_add]; congr 1; funext i; simp only [Ascon.put, Pi.add_apply]; split_ifs <;> simp
theorem place_inj : Injective place := fun a b h => Prod.ext (congrFun h 0) (Prod.ext (congrFun h 4) (funext fun j => by
  have := congrFun (congrFun h 2) (j.val : ZMod 64)
  have hj : (j.val : ZMod 64).val = j.val := ZMod.val_cast_of_lt (by omega)
  simpa [place, hj] using this))
theorem mask_ker : Nat.card maskHom.ker ≤ 256 := by
  have z (k : maskHom.ker) : k.1.1 = 0 ∧ k.1.2.1 = 0 := by
    have : Ascon.put 3 (k.1.1, k.1.2.1) = 0 := by
      rw [← unlin_lin (Ascon.put 3 _), show lin (Ascon.put 3 (k.1.1, k.1.2.1)) = 0 from k.2]; funext i j; simp [unlin, spread]
    exact ⟨congrFun this 3, congrFun this 4⟩
  refine (Nat.card_le_card_of_injective (fun k : maskHom.ker => k.1.2.2) fun a b h => Subtype.ext
    (Prod.ext ((z a).1.trans (z b).1.symm) (Prod.ext ((z a).2.trans (z b).2.symm) h))).trans (by simp)
theorem mask_range : Nat.card maskHom.range ≤ 2 ^ 128 :=
  (Nat.card_le_card_of_surjective (fun k : Ascon.Key Math.F2 => (⟨lin (Ascon.put 3 k), (k.1, k.2, 0), rfl⟩ : maskHom.range))
    fun ⟨_, k, h⟩ => ⟨(k.1, k.2.1), Subtype.ext h⟩).trans (by simp [Ascon.Key, Lane])
theorem offset_share (g) : mass (unif Key) {k | offset k = g} ≤ 1 / 2 ^ 128 := by
  have inj : Set.InjOn (fun k : Key => k.2.2) {k | offset k = g} := fun a ha b hb h => Keys.lift_inj (funext fun c => by
    have o (n : ℕ) (hn : n < 128) : lift a ⟨n, by omega⟩ = lift b ⟨n, by omega⟩ := congrFun (ha.trans hb.symm) ⟨n, hn⟩
    by_cases c1 : c.val < 128
    · exact o c c1
    by_cases c2 : c.val < 192
    · have u := o (c - 128) (by omega); have v := o (c - 64) (by omega)
      have e1 : ((c.val - 128 : ℕ) : ZMod 64) = c.val := by
        rw [Nat.cast_sub (by omega), show ((128 : ℕ) : ZMod 64) = 0 from rfl, sub_zero]
      have e2 : ((c.val - 64 : ℕ) : ZMod 64) = c.val := by
        rw [Nat.cast_sub (by omega), show ((64 : ℕ) : ZMod 64) = 0 from rfl, sub_zero]
      simp only [lift, show c.val - 128 < 64 by omega, if_true, e1, e2, show ¬ c.val - 64 < 64 by omega,
        show c.val - 64 < 128 by omega, if_false] at u v
      simp [lift, c1, c2, show ¬ c.val < 64 by omega, u, v]
    · simp [lift, c1, c2, show ¬ c.val < 64 by omega, show a.2.2 = b.2.2 from h])
  refine (Modes.set_le _ (k := 256) ?_).trans (by rw [Keys.card_selfKey]; norm_num)
  rw [← inj.encard_image]
  exact (Set.encard_le_encard (Set.subset_univ _)).trans (by simp)

instance (z : Hash In) : Fintype (Ans X In z) := by rcases z with (_ | _ | _) | _ <;> infer_instance
def first (s : Math.Bits 128) : Prog _ (Two (Ans X In) V) Mat := run e (X.hash _ (.first s) >>= fun d => right (X.x₁ d))
def second (s : Math.Bits 128) (p : Math.Bits 160) : Prog _ (Two (Ans X In) V) Mat := run e (X.hash _ (.second s p) >>= fun d => right (X.x₂ d))
@[reducible] def mode : Ideal.Mode (Ans X In) V (Vole.Bits (Fin 128)) where
  X := Block
  Key := Key
  S := Math.Bits 128
  R := Math.Bits 160 × Math.Bits 160
  In := In
  inn := placeHom
  out := maskHom
  offset := offset
  seedAt s := .inl (.point s)
  inputAt pk x := .inr (pk, x)
  block | .inl (.point _), v => v | .inr _, v => v | _, _ => 0
  counts | .inl (.point _) | .inr _ => true | _ => false
  commit s k := do
    let z := back 11 1 (← call (R := OnP X In) (.inr (true, (← left (run e (X.hash _ (.point s)))) + place k)))
    let p₁ := half 0 z + (← left (first X In e s)) *ᵥ lift k
    pure (p₁, half 1 z + (← left (second X In e s p₁)) *ᵥ lift k)
  target pk := do
    let a ← first X In e pk.1; let b ← second X In e pk.1 pk.2.1
    pure fun k => fwd 11 1 (halves.symm (pk.2.1 + a *ᵥ lift k, pk.2.2 + b *ᵥ lift k))
variable {X e} (he : ∀ z, NoDraw (e z)) (h₁ : ∀ d, NoDraw (X.x₁ d)) (h₂ : ∀ d, NoDraw (X.x₂ d))
theorem calls_via {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} {o : Q' → Bool} {f : (x : Q) → Prog Q' R' (R x)}
    (hf : ∀ x, Law.Calls o (f x) 0) (p : Prog Q R α) : Law.Calls o (p.via f) 0 := by
  induction p with
  | ret a => trivial
  | draw p k ih => exact fun b _ => ih b
  | ask x k ih => exact Modes.calls_seq (hf x) le_rfl ih
include he in
theorem run_plain {α : Type} (z) (x : X.Ans z → Prog Z' V' α) (hx : ∀ d, NoDraw (x d)) (hz : ∀ s, z ≠ .point s) :
    let p : Prog _ (Two (Ans X In) V) α := run e (X.hash _ z >>= fun d => right (x d))
    NoDraw p ∧ Law.Calls (Sum.elim (mode X In e).counts fun _ => false) p 0 := by
  refine ⟨noDraw_via (fun | .inl _ => fun _ => trivial | .inr z => noDraw_via (fun _ => noDraw_call _) (he z))
    (noDraw_bind (noDraw_call _) fun d => noDraw_via (fun _ => noDraw_call _) (hx d)), ?_, fun d => ?_⟩
  · cases z <;> first | exact le_rfl | exact absurd rfl (hz _)
  · refine Modes.calls_le (k := 0) ?_ (Nat.zero_le _)
    show Law.Calls _ ((right (x d)).via _) 0
    rw [right, via_via]
    refine calls_via (fun z => ?_) _
    rw [via_call]
    exact calls_via (f := fun z => call (R := Two (Ans X In) V) (.inr z)) (fun _ => ⟨le_rfl, fun _ => trivial⟩) _
include he h₁ h₂
theorem mode_ok : (mode X In e).Ok (law X In) := by
  have a (s) := run_plain In he (.first s) X.x₁ h₁ fun _ h => nomatch h
  have b (s p) := run_plain In he (.second s p) X.x₂ h₂ fun _ h => nomatch h
  refine ⟨place_inj, fun pk => ⟨fun x y h => (Prod.mk.inj (Sum.inr.inj h)).2, fun _ h => nomatch h⟩, fun _ => ⟨rfl, PMF.map_id _⟩,
    fun _ _ => ⟨rfl, PMF.map_id _⟩, fun pk => ⟨noDraw_bind (a _).1 fun _ => noDraw_bind (b ..).1 fun _ => trivial,
      Modes.calls_seq (a _).2 le_rfl fun _ => Modes.calls_seq (b ..).2 le_rfl fun _ => trivial⟩, fun g s k => ?_, fun g P s k r h => ?_⟩
  · simp only [val_bind, val_pure]
    exact ((Equiv.prodShear (.addRight (val g (first X In e s) *ᵥ lift k)) fun p =>
      .addRight (val g (second X In e s p) *ᵥ lift k)).trans (halves.symm.trans (rounds 11 1))).bijective
  · have l {α : Type} {p : Prog _ (Two (Ans X In) V) α} (h : NoDraw p) : NoDraw (left (R' := fun _ : Bool × Block => Block) p) :=
      noDraw_via (fun _ => noDraw_call _) h
    rw [fixed_eq_val _ (noDraw_bind (l (p := run e (X.hash _ (.point s))) fun _ => trivial) fun _ => noDraw_bind (noDraw_call _) fun _ =>
      noDraw_bind (l (a _).1) fun _ => noDraw_bind (l (b ..).1) fun _ => Vole.noDraw_pure _ :
      NoDraw ((mode X In e).commit s k))]
    simp only [val_bind, val_pure] at h
    simp only [val_bind, val_pure, left, val_via, val_call, both, if_true]
    erw [← h, (inverse 11 1 _).1]
    have u := halves.apply_symm_apply (r.1 + val g (first X In e s) *ᵥ lift k, r.2 + val g (second X In e s r.1) *ᵥ lift k)
    generalize halves.symm _ = w at u ⊢
    rw [show half 0 w = _ from congrArg Prod.fst u, show half 1 w = _ from congrArg Prod.snd u]
    simp only [add_assoc, Math.bits_add_self, add_zero]
theorem fat_le {E : Env Z V} (hE : Whole E) : (mode X In e).fat (law X In) E 2 ≤ fat X In e E := by
  refine Proof.pr_le (Ideal.tabled hE) fun g => ?_
  rw [← mean_ind_true, ← mean_ind_true, LawfulMonad.bind_assoc, LawfulMonad.bind_assoc, Ideal.mean_fixed_sample,
    Ideal.mean_fixed_sample]
  refine mean_mono _ fun pk _ => ?_
  rw [Vole.fixed_bind_val g ((mode_ok In he h₁ h₂).plain pk).1, Vole.fixed_bind_val g (plain_read X In he h₁ h₂ pk)]
  refine (mean_pure _ _).le.trans ((ind_mono ?_).trans (mean_pure _ _).ge)
  rintro ⟨x, hx⟩
  refine ⟨pk.2.1 + (halves (back 11 1 x)).1, pk.2.2 + (halves (back 11 1 x)).2, hx.trans_le (Set.ncard_le_ncard fun k hk => ?_)⟩
  simp only [val_bind, val_pure, Set.mem_ofPred_eq] at hk
  rw [← hk, (inverse 11 1 _).1, Equiv.apply_symm_apply]
  simp only [Set.mem_ofPred_eq, ← add_assoc, Math.bits_add_self, zero_add, first, second, run, Keys.Expand.read, via_bind,
    val_bind, via_pure, val_pure, and_self]
omit he h₁ h₂ in
theorem loads : (mode X In e).Load 3 2 load ∧ (mode X In e).Guess (1 / 2 ^ 128) := by
  have k : (Nat.card maskHom.ker : ℝ) ≤ 256 := by exact_mod_cast mask_ker
  refine ⟨⟨by norm_num, ?_, ?_⟩, offset_share⟩
  · rw [Keys.card_selfKey, load]; norm_num
  · rw [Keys.card_selfKey, load]; exact (div_le_div_of_nonneg_right (b := 258) (by push_cast; linarith) (by positivity)).trans (by norm_num)
theorem bridge {E : Env Z V} (hE : Whole E) {n : ℕ} {W : ℝ} : (mode X In e).Load 3 2 load ∧ (mode X In e).Guess (1 / 2 ^ 128) ∧
    (mode X In e).rare 3 n W + (mode X In e).fat (law X In) E 2 ≤ rare n W + fat X In e E := by
  have r : (Nat.card maskHom.range : ℝ) ≤ 2 ^ 128 := by exact_mod_cast mask_range
  refine ⟨(loads In).1, (loads In).2, add_le_add ?_ (fat_le In he h₁ h₂ hE)⟩
  · simp only [Ideal.Mode.rare, rare, Keys.card_selfKey, card_block]
    refine add_le_add (add_le_add ?_ (le_of_eq ?_)) (le_of_eq (by norm_num))
    · rw [div_eq_mul_one_div (n.choose 2 : ℝ)]
      exact mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right r (by positivity)).trans (by norm_num)) (by positivity)
    · push_cast; ring
omit he h₁ h₂
theorem keygen_eq : (keyedOn X In e).keygen = (mode X In e).keyed.keygen := by
  simp only [_root_.map_bind, map_pure, first, second]
theorem marksL (c) : let S := (keyedOn X In e).values.guessing; let S' := (mode X In e).keyed.values.guessing
    S.mark c = S'.mark c ∧ onP (S := S) c = Ideal.Mode.onP (S := S') c ∧ onH (S := S) c = Ideal.Mode.onH (S := S') c ∧
      requests (S := S) c = Ideal.Mode.requests (S := S') c ∧ guesses (S := S) c = Ideal.Mode.guesses (S := S') c := by
  rcases c with ((((_ | _ | _) | _) | _) | _) | _ | _ | _ <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem marksT (c) : let S := (keyedOn X In e).tested; let S' := (mode X In e).keyed.tested
    S.mark c = S'.mark c ∧ onP (S := S) c = Ideal.Mode.onP (S := S') c ∧ onH (S := S) c = Ideal.Mode.onH (S := S') c ∧
      requests (S := S) c = Ideal.Mode.requests (S := S') c ∧ guesses (S := S) c = Ideal.Mode.guesses (S := S') c := by
  rcases c with ((((_ | _ | _) | _) | _) | _) | _ | _ | _ <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem regen {Q K : Type} {A : Q → Type} (C : Keyed Q A K) {k v o} (h : k = C.keygen) (h' : v = C.value) (h'' : o = C.offset) (E) :
    (∀ B, (⟨C.PK, C.Key, C.In, C.Val, k, v, o⟩ : Keyed Q A K).listing E B = C.listing E B) ∧ ∀ ν η B,
      (⟨C.PK, C.Key, C.In, C.Val, k, v, o⟩ : Keyed Q A K).telling E ν η B = C.telling E ν η B := by
  subst h h' h''; exact ⟨fun _ => rfl, fun _ _ _ => rfl⟩
theorem value_eq : (keyedOn X In e).value = (mode X In e).keyed.value := rfl
theorem world_eq (E) : idealWorld X In E = (mode X In e).world (law X In) E := rfl
theorem games (E) : (∀ B, (keyedOn X In e).listing E B = (mode X In e).keyed.listing E B) ∧
    ∀ ν η B, (keyedOn X In e).telling E ν η B = (mode X In e).keyed.telling E ν η B :=
  regen (mode X In e).keyed (keygen_eq In) (value_eq In) rfl E
end Vrf.Symmetric.AsconVrf
