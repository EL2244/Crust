import Standards.Sp80090c.Lemmas
import Theorems.Sp80090cSecond.Processes

/-! # SP 800-90C: the two texts agree

A process that runs on a device is a `Call` of the first text. -/
namespace Standards.Sp80090cSecond.Agree
open Sp80090a (Flag Mechanism DRBG Source)
open Sp80090a.Flag Call
open Plan (ask)
variable {σ α β : Type} {k : Nat}

/-! ## 2 and 3.1 -/

def method : Sp80090c.Method → Method
  | .Method_1 => .Method_1
  | .Method_2 => .Method_2

theorem counts (m S) : (method m).counts S = m.counts S.physical := by
  cases m <;> simp [method, Method.counts, Sp80090c.Method.counts]

theorem FullEntropy (n h) : FullEntropy n h ↔ Sp80090c.FullEntropy n h := by
  simp only [Sp80090cSecond.FullEntropy, Sp80090c.FullEntropy]; norm_num [mul_comm]

section
variable {l : Nat} {S : Fin l → EntropySource}

def outputs (T : List (Event S)) : List (Sp80090c.Output ℚ) := T.filterMap fun
  | ⟨i, .output X⟩ => some ⟨(S i).physical, (S i).ES_entropy, X⟩
  | _ => none

theorem entropy (m) (T : List (Event S)) : entropy (method m) T = Sp80090c.entropy m (outputs T) ∧
    concatenation T = (outputs T).flatMap (·.bits) := by
  simp only [Sp80090c.entropy, show @OfNat.ofNat ℚ 0 Sp80090b.numeral = 0 from rfl, ← List.sum_eq_foldl]
  induction T with
  | nil => exact ⟨rfl, rfl⟩
  | cons e T ih =>
    obtain ⟨i, _ | _ | _⟩ := e <;> cases c : m.counts (S i).physical <;>
      simp_all [outputs, Sp80090cSecond.entropy, concatenation, Event.entropy, Event.bits, counts]

/-- The first text leaves open which outputs are used. -/
theorem outcome (n m failed) (T : List (Event S)) :
    let failed' := (outcome n (method m) failed T).2
    (outcome n (method m) failed T).1 =
      if Sp80090c.mayContinue m (.ofFn fun i => ((S i).physical, i ∉ failed')) then
        (Sp80090c.provided n m (outputs (T.filter (·.1 ∉ failed')))).elim (.error ERROR_FLAG) .ok
      else .error CATASTROPHIC_ERROR_FLAG := by
  simp only [Sp80090cSecond.outcome, Sp80090c.mayContinue, Sp80090c.provided, entropy, counts]
  generalize failed ++ _ = failed'
  split_ifs <;> simp_all [(entropy m _).2]
  all_goals grind

end

/-! ## 2.8 -/

abbrev run (R : Device σ) (p : Plan α) : Sp80090c.Call σ α := p.run R

theorem run_bind (R : Device σ) (p : Plan α) (f : α → Plan β) : run R (p >>= f) = run R p >>= fun a => run R (f a) := by
  funext x
  simp only [Sp80090c.bind_apply, run, Sp80090cSecond.run_bind]
  rcases p.run R x with ⟨_ | _, _⟩ <;> rfl

theorem run_pure (R : Device σ) (a : α) : run R (pure a) = pure a ∧ run R (.refuse : Plan α) = throw ERROR_FLAG :=
  ⟨rfl, rfl⟩

theorem run_map (R : Device σ) (f : α → β) (p : Plan α) : run R (f <$> p) = f <$> run R p := by
  simp only [map_eq_pure_bind, run_bind, run_pure]

theorem run_bind_map {γ} {R : Device σ} {p : Plan α} {g : γ → α} {c} (h : run R p = g <$> c) (f : α → Plan β) :
    run R (p >>= f) = c >>= fun x => run R (f (g x)) := by rw [run_bind, h, bind_map_left]

theorem map_apply (f : α → β) (c : Sp80090c.Call σ α) (x) : (f <$> c) x = (c x).map (·.map f) id := by
  rw [map_eq_pure_bind, Sp80090c.bind_apply]; rcases c x with ⟨_ | _, _⟩ <;> rfl

theorem of_toList {n} {c c' : Sp80090c.Call σ (Vector Bool n)} (h : (·.toList) <$> c = (·.toList) <$> c') : c = c' := by
  funext x
  have := congrFun h x
  simp only [map_apply] at this
  rcases e : c x with ⟨_ | _, _⟩ <;> rcases e' : c' x with ⟨_ | _, _⟩ <;> simp_all [Except.map, Vector.toList_inj]

abbrev design (d : Design) : Sp80090c.Design := ⟨d.M, d.seedlen⟩

/-- The four designs, each for all limits that its definition admits. -/
theorem designs (H E c P) : (∀ h, design (.other (Sp80090a.Hash_DRBG H P h)) = .Hash_DRBG H P h) ∧
    (∀ h, design (.other (Sp80090a.HMAC_DRBG H P h)) = .HMAC_DRBG H P h) ∧
    (∀ h, design (.CTR_DRBG E c P h) = .CTR_DRBG E c P h) ∧
    (∀ h, design (.other (Sp80090a.CTR_DRBG_df E c P h)) = .CTR_DRBG_df E c P h) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

open Sp80090a in
/-- The premises are met at the limits of the examples B.1 to B.4 of SP 800-90A. -/
theorem designs_examples (c : CounterLength AES_128) (hc : c.val = 128) :
    (∃ h, design (.other (Hash_DRBG SHA1 B1.M.toLimits h)) = .Hash_DRBG SHA1 B1.M.toLimits h) ∧
    (∃ h, design (.other (HMAC_DRBG SHA256 B2.M.toLimits h)) = .HMAC_DRBG SHA256 B2.M.toLimits h) ∧
    (∃ h, design (.CTR_DRBG AES_128 c B4.M.toLimits h) = .CTR_DRBG AES_128 c B4.M.toLimits h) ∧
    (∃ h, design (.other (CTR_DRBG_df AES_128 c B3.M.toLimits h)) = .CTR_DRBG_df AES_128 c B3.M.toLimits h) :=
  ⟨⟨by unfold Sp80090a.Table2; decide, (designs _ AES_128 c _).1 _⟩,
   ⟨by unfold Sp80090a.Table2; decide, (designs _ AES_128 c _).2.1 _⟩,
   ⟨by unfold Sp80090a.Table3; rw [hc]; decide, (designs SHA1 ..).2.2.1 _⟩,
   ⟨by unfold Sp80090a.Table3; rw [hc]; decide, (designs SHA1 ..).2.2.2 _⟩⟩

theorem amount (d : Design) : d.amount .instantiate = (design d).seed_bits ∧ d.amount .reseed = (design d).reseed_bits := by
  obtain ⟨_, _ | _⟩ := d <;> exact ⟨rfl, rfl⟩

theorem limited (d : Design) : design d.limited = (design d).limited := by
  simp only [design, Design.limited, Sp80090c.Design.limited, ge_iff_le, ← Nat.not_lt, ite_not]; rfl

def request (R : Device σ) (source : RandomnessSource) : Sp80090c.Request σ := fun n s => run R (source.seeding n s)

theorem source (d : Design) (purpose) (S : RandomnessSource) (R : Device σ) :
    d.source purpose S.seeding R = Sp80090c.Get_randomness_source_input (d.amount purpose) (request R S) := by
  funext s lo hi _
  refine (run_bind ..).trans (congrArg _ (funext fun X => ?_))
  unfold Sp80090c.accept; split <;> rfl

section
variable (d : Design) (seed reseed : Source d.M.unit σ) {X : Bits} (h : d.M.unit ∣ len(X))

theorem DRBG_Instantiate (s) : d.drbg (k := k) seed reseed (.DRBG_Instantiate s X) =
    (Fin.val <$> Sp80090c.DRBG_Instantiate seed s X h :) := by
  funext D; simp only [Design.drbg, h, dite_true, map_apply]; rfl

theorem DRBG_Generate (i n s) :
    d.drbg (k := k) seed reseed (.DRBG_Generate i n s X) = Sp80090c.DRBG_Generate reseed i n s X h := by
  funext D; exact dif_yes h ..

theorem DRBG_Reseed (i) : d.drbg (k := k) seed reseed (.DRBG_Reseed i X) = Sp80090c.DRBG_Reseed reseed i X h := by
  funext D; exact dif_yes h ..

end

theorem behind {M : Mechanism} (R : Device σ) (p : Plan α) :
    run (R.behind (M := M) (k := k)) p = Sp80090c.atSource (run R p) := by
  funext D
  induction p generalizing D with
  | call c next ih =>
    simp only [run, Plan.run, Device.behind, Device.inside, Sp80090c.atSource] at *
    rcases R c D.source with ⟨_ | _, _⟩ <;> simp [ih]
  | _ => rfl

theorem beyond {M : Mechanism} (R : Device σ) (S) : request (R.behind (M := M) (k := k)) S = (request R S).beyond := by
  funext n s; exact behind ..

/-! ## 3.2 -/

open Classical in
noncomputable abbrev conditioning (C : Sp80090b.Conditioning) [NeZero C.n_out] : Conditioning :=
  {output_len := C.n_out, apply X := if h : C.takes len(X) then some (C.function X h) else none}

open Sp80090b Sp80090c in
theorem conditionings (H E K hH K') (h : IsAES E) :
    haveI : NeZero (HMAC H bitsMsb K hH).n_out := inferInstanceAs (NeZero H.outlen)
    haveI : NeZero (Vetted.Hash H).n_out := inferInstanceAs (NeZero H.outlen)
    haveI : NeZero (Vetted.Hash_df H).n_out := inferInstanceAs (NeZero H.outlen)
    haveI : NeZero (Vetted.CMAC E K' h).n_out := inferInstanceAs (NeZero E.blocklen)
    haveI : NeZero (Vetted.CBC_MAC E K' h).n_out := inferInstanceAs (NeZero E.blocklen)
    haveI : NeZero (Block_cipher_df E h).n_out := inferInstanceAs (NeZero E.blocklen)
    .Hash H = conditioning (Vetted.Hash H) ∧ .HMAC H K = conditioning (HMAC H bitsMsb K hH) ∧
    .Hash_df H = conditioning (Vetted.Hash_df H) ∧ .CMAC E K' h.blocklen = conditioning (Vetted.CMAC E K' h) ∧
    .CBC_MAC E (fun X hX => CBC_MAC E K' X ⟨h.blocklen, hX⟩) h.blocklen = conditioning (Vetted.CBC_MAC E K' h) ∧
    .Block_cipher_df E h.blocklen = conditioning (Block_cipher_df E h) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Conditioning.Hash, Conditioning.HMAC, Conditioning.Hash_df, Conditioning.CMAC, Conditioning.CBC_MAC,
      Conditioning.Block_cipher_df] <;> congr <;> funext X
  · classical exact dite_congr rfl (fun _ => rfl) fun _ => rfl
  · classical exact dite_congr rfl (fun _ => rfl) fun _ => rfl
  · classical exact dite_congr (propext ⟨(·.1), (⟨·, by omega⟩)⟩) (fun _ => rfl) fun _ => rfl
  · split
    · rfl
    · exact absurd trivial ‹_›
  · classical exact dite_congr rfl (fun _ => rfl) fun _ => rfl
  · classical
    exact dite_congr (propext (show _ ↔ 8 ∣ len(X) ∧ len(X) < 2 ^ 35 by rw [h.blocklen]; omega))
      (fun _ => (Option.some_get _).symm) fun _ => rfl

/-- `R` answers requests for entropy as `Get` does. -/
def Answers {takes} (R : Device σ) (Get : Sp80090c.EntropySources takes σ) : Prop :=
  ∀ n m i, run R (ask (Get_entropy_bitstring n (method m) i) : Plan Bits) = (·.val) <$> Get n m i

section
variable {C : Sp80090b.Conditioning} [NeZero C.n_out] {Get : Sp80090c.EntropySources C.takes σ} {R : Device σ}
  (h : Answers R Get) (n : Nat) (m : Sp80090c.Method) (i : Option Nat)
include h

theorem conditioned : run R (conditioned (conditioning C) (method m) i n) =
    (fun e => C.function e.val e.property.2) <$> Get n m i := by
  refine (run_bind_map (h n m i) _).trans ?_
  simp only [map_eq_pure_bind]
  refine bind_congr fun ⟨X, hX⟩ => ?_
  simp [hX.2, Plan.ofOption]; rfl

theorem blocks (v) : run R (Vector.toList <$> blocks v fun _ => Sp80090cSecond.conditioned (conditioning C) (method m) i n) =
    (·.toList) <$> Sp80090c.Get_conditioned_input.for C Get n m i v := by
  induction v with
  | zero => simp [Sp80090cSecond.blocks, Sp80090c.Get_conditioned_input.for, run_pure, -pure_eq]
  | succ v ih => simp only [blocks_succ, Sp80090c.for_succ, run_bind, conditioned h, run_map _ _ (Vector.toList <$> _), ih]; simp

theorem Get_conditioned_input (hn : 0 < n) : run R (Vector.toList <$> Get_conditioned_input (conditioning C) n (method m) i) =
    (·.toList) <$> Sp80090c.Get_conditioned_input C Get n m i hn := blocks h ..

theorem Get_conditioned_full_entropy_input : run R (Get_conditioned_full_entropy_input (conditioning C) n (method m) i) =
    Sp80090c.Get_conditioned_full_entropy_input C Get n m i := by
  refine of_toList ?_
  have := congrArg ((·.take n) <$> ·) (blocks h (C.n_out + 64) m i (ceilDiv n C.n_out))
  simpa [Sp80090c.full_entropy_input_eq, Sp80090cSecond.Get_conditioned_full_entropy_input, fill, run_map] using this

theorem Request_entropy (full : Bool) :
    run R (fullEntropyBits (if full then none else some (conditioning C)) n (method m)) =
      Sp80090c.Request_entropy C Get full m n := by
  cases full
  · exact Get_conditioned_full_entropy_input h ..
  · simp only [fullEntropyBits, Sp80090c.Request_entropy, ite_true, run_bind, h n m none, bind_map_left]
    congr; funext ⟨X, h, _⟩; simp [h]; rfl

/-- 5.2.1 and 5.2.3. -/
theorem fromEntropySources (d : Design) (full : Bool) (access) (s) :
    request R (if d.seedlen.isSome then .fullEntropy (if full then none else some (conditioning C)) (method m) else
      match access with
      | .conditioned_full_entropy_input => .fullEntropy (some (conditioning C)) (method m)
      | .entropy_bitstring => .direct (method m)
      | .conditioned_input => .conditioned (conditioning C) (method m)) n s =
    Sp80090c.fromEntropySources C Get (design d) full access m n s := by
  unfold Sp80090c.fromEntropySources request
  split
  · simp only [RandomnessSource.seeding, run_map, Request_entropy h]
  · cases access
    · exact (run_map ..).trans (congrArg _ (Get_conditioned_full_entropy_input h ..))
    · exact h ..
    · cases n
      · refine (blocks h _ m none _).trans ?_
        have (w v) (e : v = 0) : (·.toList) <$> Sp80090c.Get_conditioned_input.for C Get w m none v = pure [] := e ▸ rfl
        exact this _ _ (Nat.le_zero.1 (ceilDiv_le (Nat.zero_le _)))
      · exact (Get_conditioned_input h _ _ _ (Nat.succ_pos _)).trans (by simp)

end

/-! ## 4 -/

section
variable (d : Design) (seed Get : Source d.M.unit σ) (i : Nat) {a : Bits} (h : d.M.unit ∣ len(a))

theorem fromDRBG : request (d.drbg (k := k) seed Get) (.reseededDRBG i a a) = Sp80090c.fromDRBG Get true i a h ∧
    request (d.drbg (k := k) seed Get) (.DRBG i a) = Sp80090c.fromDRBG Get false i a h := by
  constructor <;> funext n s <;>
    simp only [request, RandomnessSource.seeding, run_bind, run_map, Sp80090c.fromDRBG] <;>
    simp only [run, run_calls, DRBG_Generate d seed Get h, DRBG_Reseed d seed Get h] <;> simp

theorem fromRBG3 (R : Device σ) (a) : request R (.RBG3 i a) = Sp80090c.fromRBG3 fun n => R (RBG3_Generate i n a) := by
  funext n s
  simp only [request, RandomnessSource.seeding, run_map, Sp80090c.fromRBG3]
  simp only [run, run_calls]; simp

/-- The state of the second text also holds that of the randomness source. -/
def state (G : Sp80090c.RBG1 (design d) k) (x : σ) : DRBG d.M k σ := ⟨G.internal_state, x⟩

variable {S : RandomnessSource} {R : Device σ} {hS : S.ForRBG1}

theorem RBG1.Instantiate (s) (x : σ) :
    RBG1 d S R hS (.DRBG_Instantiate s a) (⟨.replicate k none, x⟩, none) =
      match Sp80090c.RBG1.Instantiate (design d) k (request R S) s a h x with
      | (.ok G, x) => (.ok G.RBG1_DRBG1_state_handle.val, state d G x, some G.RBG1_DRBG1_state_handle.val)
      | (.error status, x) => (.error status, ⟨.replicate k none, x⟩, none) := by
  simp only [RBG1, DRBG_Instantiate d _ _ h, map_apply, source, amount, Sp80090c.RBG1.Instantiate]
  generalize e : Sp80090c.DRBG_Instantiate _ s a h _ = r
  rcases r with ⟨_ | _, D⟩
  · obtain ⟨_, _⟩ := D; obtain rfl : _ = _ := Sp80090a.Instantiate_error e; rfl
  · rfl

theorem RBG1.generator (G : Sp80090c.RBG1 (design d) k) (x : σ) (n s) :
    RBG1.generator d (some G.RBG1_DRBG1_state_handle.val) (.DRBG_Generate i n s a) (state d G x) =
      (Sp80090c.RBG1.Generate i n s a h G).map id (state d · x) := by
  simp only [Sp80090cSecond.RBG1.generator, h, dite_true, Sp80090c.RBG1.Generate,
    Sp80090a.Generate_function_without_reseed, show Sp80090a.Generate_function.check (state d G x) i n s false a h =
      Sp80090a.Generate_function.check G.toDRBG i n s false a h from rfl]
  rcases Sp80090a.Generate_function.check G.toDRBG i n s false a h with _ | ⟨j, t, a⟩; · rfl
  dsimp only
  rcases d.M.Generate_algorithm t.working_state n a with _ | _; swap; · rfl
  simp only [Option.some.injEq, eq_comm (b := i), Sp80090a.Uninstantiate_function, j.isLt]
  split <;> rfl

theorem RBG1.Generate (G : Sp80090c.RBG1 (design d) k) (x : σ) (n s) :
    RBG1 d S R hS (.DRBG_Generate i n s a) (state d G x, some G.RBG1_DRBG1_state_handle.val) =
      (Sp80090c.RBG1.Generate i n s a h G).map id fun G => (state d G x, some G.RBG1_DRBG1_state_handle.val) := by
  simp only [RBG1, generator d i h]
  exact Prod.ext rfl (Prod.ext rfl (by simp [Sp80090c.RBG1.Generate_handle]))

/-- The hypothesis holds after an instantiation. -/
theorem Instantiate_sub_DRBG (G : Sp80090c.RBG1 (design d) k) (x : σ) (s)
    (supported : ∀ t ∈ G.internal_state[G.RBG1_DRBG1_state_handle],
      128 ≤ t.security_strength ∧ t.security_strength ≤ d.M.highest_supported_security_strength) :
    RBG1.Instantiate_sub d G.RBG1_DRBG1_state_handle s a (state d G x) =
      (Sp80090c.Instantiate_sub_DRBG s a h G).map (·.map Fin.val) (state d · x) := by
  rw [RBG1.Instantiate_sub_eq _ _ _ _ h (by simpa [Sp80090a.obtain_val, state] using supported) rfl,
    Sp80090c.Instantiate_sub_DRBG, ← (amount d).1]
  simp only [Sp80090a.obtain_val, Sp80090c.bind_apply,
    RBG1.generator d (a := []) _ (Nat.dvd_zero _), show (get : Sp80090c.Call _ _) G = (.ok G, G) from rfl,
    show (state d G x).internal_state = G.internal_state from rfl]
  generalize G.internal_state[G.RBG1_DRBG1_state_handle] = o
  rcases o with _ | t; · rfl
  simp only [Option.map]
  by_cases h2 : s > t.security_strength <;> simp only [h2, ite_true, ite_false]; · rfl
  by_cases h3 : len(a) > d.M.max_personalization_string_length <;> simp only [h3, dite_true, dite_false]; · rfl
  rw [Sp80090c.bind_apply]
  generalize Sp80090c.RBG1.Generate _ _ _ _ _ G = r
  rcases r with ⟨_ | X, G'⟩; · rfl
  simp only [Prod.map, id, Sp80090c.bind_apply, Sp80090c.accept]
  by_cases fits : d.M.unit ∣ len(X) ∧ d.M.min_length (if s > 192 then 256 else if s ≤ 128 then 128 else 192) ≤ len(X) ∧
    len(X) ≤ d.M.max_length
  swap; · rw [dif_no fits, dif_no fits]; rfl
  rw [dif_yes fits, dif_yes fits]
  dsimp only [pure, ExceptT.pure, ExceptT.mk, StateT.pure, get, getThe, MonadStateOf.get, liftM, monadLift,
    MonadLift.monadLift, ExceptT.lift, Functor.map, StateT.map, StateT.get, bind, state]
  generalize G'.internal_state.findFinIdx? _ = r
  cases r <;> rfl

end

/-! ## 5 and 7.2 -/

theorem RBG2 (d : Design) (m seed reseed h) (R R' : Device σ) :
    RBG2 (k := k) d m seed reseed R .reseed h =
      d.limited.drbg ((design d).seeding (request R seed)) ((design d).reseeding (request R reseed)) ∧
    RBGC (k := k) d seed R reseed R' =
      d.drbg ((design d).seeding (request R seed)) ((design d).reseeding (request R' reseed)) := by
  simp only [Sp80090cSecond.RBG2, RBGC, source, amount, and_self]

/-! ## 6 -/

theorem Table3 : (∀ H : HashName, Sp80090c.Table3.hash H.hash = some (Primitive.hash H).highest) ∧
    ∀ h h' h'', [Sp80090c.Table3.cipher Sp80090a.AES_128 h, Sp80090c.Table3.cipher Sp80090a.AES_192 h',
      Sp80090c.Table3.cipher Sp80090a.AES_256 h''] = [0, 1, 2].map fun E => (Primitive.AES E).highest :=
  ⟨fun H => by cases H <;> rfl, fun _ _ _ => rfl⟩

section
variable (d : Design) (seed Get : Source d.M.unit σ) (R : Device σ) (i n : Nat) {a : Bits} (h : d.M.unit ∣ len(a))

theorem RBG3.Instantiate (requested) :
    run (d.drbg (k := k) seed Get) (RBG3.Instantiate d.M.highest_supported_security_strength requested a) =
      Fin.val <$> Sp80090c.Instantiate_RBG3_DRBG_request d.M requested (Sp80090c.RBG3_XOR_Instantiate seed a h) := by
  unfold Sp80090cSecond.RBG3.Instantiate Sp80090c.Instantiate_RBG3_DRBG_request Sp80090c.RBG3_XOR_Instantiate
  split
  · rfl
  · simp only [run, run_calls, DRBG_Instantiate d seed Get h]

/-- A process that asks for entropy only. -/
inductive Collects : Plan α → Prop
  | done (x : α) : Collects (.done x)
  | refuse : Collects .refuse
  | call {w m j next} : (∀ X, Collects (next X)) → Collects (.call (Get_entropy_bitstring w m j) next)

theorem Collects.bind {p : Plan α} {f : α → Plan β} (hp : Collects p) (hf : ∀ a, Collects (f a)) : Collects (p >>= f) := by
  induction hp with
  | done => exact hf _
  | refuse => exact .refuse
  | call _ ih => exact .call ih

theorem Collects.run {M : Mechanism} {p : Plan α} (hp : Collects p) (D : Device (DRBG M k σ)) :
    run (components D R) p = run R.behind p := by
  funext x
  induction hp generalizing x with
  | call _ ih => simp only [Agree.run, Plan.run, components] at *; split <;> simp [ih]
  | _ => rfl

theorem Collects.fullEntropyBits (C m) : Collects (fullEntropyBits C n m) := by
  rcases C with _ | C
  · exact .call fun X => by dsimp [Plan.bind]; split <;> constructor
  refine .bind (.bind ?_ fun _ => .done _) fun _ => .done _
  induction ceilDiv n C.output_len with
  | zero => rw [Vector.ofFnM_zero]; exact .done _
  | succ v ih =>
    rw [Vector.ofFnM_succ']
    refine .bind (.call fun X => ?_) fun _ => .bind ih fun _ => .done _
    dsimp [Plan.bind]; cases C.apply X <;> constructor

theorem RBG3_XOR_Generate (C) :
    run (components (d.drbg (k := k) seed Get) R) (RBG3_XOR.generate C d.M.highest_supported_security_strength i n a) =
      Sp80090c.RBG3_XOR_Generate Get (fun n => run R (fullEntropyBits C n .Method_1)) i n a h := by
  simp only [RBG3_XOR.generate, seq_eq_bind_map, run_bind, run_map, (Collects.fullEntropyBits n C _).run R, behind,
    Sp80090c.RBG3_XOR_Generate]
  simp only [run, run_calls, components, DRBG_Generate d seed Get h]; simp

end

section
variable (d : Design) (seed : Source d.M.unit σ) {R : Device σ} (S : RandomnessSource) (b : ReseedMethod)
  {Get : Sp80090c.EntropySources (fun _ => True) σ} (answers : Answers R Get) (hb : b = .B → d.seedlen = none)

def how : Sp80090c.Reseeding σ := ⟨request R S, if b = .B then some Get else none⟩

/-- The components within the boundary of RBG3(RS). -/
abbrev inner : Device (DRBG d.M k σ) := components (d.drbg seed (d.source b.purpose S.seeding R)) R

theorem Reseeding.source : d.source b.purpose S.seeding R = (how (R := R) S b (Get := Get)).Get (design d) := by
  rw [Agree.source]; obtain ⟨_, _ | _⟩ := d <;> cases b <;> rfl

variable (i : Nat) {a : Bits} (h : d.M.unit ∣ len(a))
include answers hb

theorem Reseeding.reseed : run (inner (k := k) d seed S b (R := R)) (b.reseed i a) =
    (how (R := R) S b (Get := Get)).reseed (M := design d) i a h := by
  cases b
  · simp only [ReseedMethod.reseed, run, run_calls, components, DRBG_Reseed d _ _ h,
      Reseeding.source d (R := R) S .A (Get := Get)]
    obtain ⟨_, _ | _⟩ := d <;> rfl
  · have : run (inner (k := k) d seed S .B (R := R)) (ask (Get_entropy_bitstring 64 .Method_1 none) : Plan Bits) =
        (·.val) <$> Sp80090c.atSource (Get 64 .Method_1 none) := by
      funext D
      have := congrFun (answers 64 .Method_1 none) D.source
      simp only [run, run_calls, method, map_apply] at this
      simp only [run, run_calls, components, Device.behind, Device.inside, this, map_apply]; rfl
    refine (run_bind_map this _).trans ?_
    simp only [Sp80090c.Reseeding.reseed, hb rfl, how, ite_true]
    congr; funext ⟨X, _⟩ D
    simp only [run, run_calls, components, Design.drbg, Reseeding.source d (R := R) S .B (Get := Get)]
    split <;> rfl

theorem RBG3_RS_Generate (n) :
    run (inner (k := k) d seed S b (R := R)) (RBG3_RS.generate b d.M.highest_supported_security_strength i n a) =
      Sp80090c.RBG3_RS_Generate (M := design d) (how (R := R) S b (Get := Get)) i n a h := by
  refine of_toList ?_
  have passes (v) {a} (h) : run (inner (k := k) d seed S b (R := R)) (Vector.toList <$> Sp80090cSecond.blocks v fun j =>
      b.reseed i (if j.val = 0 then a else []) *> ask (.DRBG_Generate i d.M.highest_supported_security_strength
        d.M.highest_supported_security_strength (if j.val = 0 then a else []))) =
      Sp80090c.passes (M := design d) (how (R := R) S b (Get := Get)) i a h v := by
    induction v generalizing a with
    | zero => simp [Sp80090cSecond.blocks, Sp80090c.passes, run_pure, -pure_eq]
    | succ v ih =>
      have generate : run (inner (k := k) d seed S b (R := R)) (ask (.DRBG_Generate i _ _ a) : Plan (Vector Bool _)) = _ :=
        (run_ask ..).trans (DRBG_Generate d seed (d.source b.purpose S.seeding R) h i d.M.highest_supported_security_strength
          d.M.highest_supported_security_strength)
      have ih := ih (a := []) (Nat.dvd_zero _)
      conv at ih => enter [1, 2, 2, 2, j]; rw [ite_self]
      rw [blocks_succ, Sp80090c.passes, ← ih, ← Reseeding.source, ← generate, ← Reseeding.reseed d seed S b answers hb i h]
      simp [run_bind, run_map, seqRight_eq_bind, -bind_eq]
  simpa [Sp80090c.RBG3_RS_Generate_eq, RBG3_RS.generate, fill, run_map] using congrArg ((·.take n) <$> ·) (passes _ h)

end

section
variable {d : Design} {R : Device σ} {S S' : RandomnessSource} {b : ReseedMethod} {hS}
  {Get : Sp80090c.EntropySources (fun _ => True) σ} (answers : Answers R Get)
  (G : Sp80090c.RS (design d.limited) k σ) (i n : Nat) {a : Bits} (h : d.M.unit ∣ len(a))
include answers

theorem RS.RBG3_Generate_request : RBG3_RS d b S' S R hS (RBG3_Generate i n a) (G.toDRBG, G.last_call) =
    (Sp80090c.RS.RBG3_Generate_request (how (R := R) S b (Get := Get)) i n a h G).map id
      fun G => (G.toDRBG, G.last_call) := by
  have := RBG3_RS_Generate (k := k) d.limited (d.source .instantiate S'.seeding R) S b answers hS.2.2.1 i h n
  exact congrArg (fun f => (f G.toDRBG).map id (·, i :: G.last_call)) this

theorem RS.DRBG_Generate_request (s) : RBG3_RS d b S' S R hS (.DRBG_Generate i n s a) (G.toDRBG, G.last_call) =
    (Sp80090c.RS.DRBG_Generate_request (how (R := R) S b (Get := Get)) i n s a h G).map id
      fun G => (G.toDRBG, G.last_call) := by
  have reseed := Reseeding.reseed (k := k) d.limited (d.source .instantiate S'.seeding R) S b answers hS.2.2.1 i h
  have generate := DRBG_Generate (k := k) d.limited (d.source .instantiate S'.seeding R) (d.source b.purpose S.seeding R) h i n s
  replace generate : Sp80090cSecond.RBG2 (k := k) d .Method_1 S' S R b.purpose ⟨hS.1, .inl hS.2.1⟩ (.DRBG_Generate i n s a) =
      Sp80090c.DRBG_Generate ((how (R := R) S b (Get := Get)).Get (design d.limited)) i n s a h :=
    Reseeding.source d.limited S b ▸ generate
  replace reseed : Plan.run (components (Sp80090cSecond.RBG2 (k := k) d .Method_1 S' S R b.purpose ⟨hS.1, .inl hS.2.1⟩) R)
    (b.reseed i a) = _ := reseed
  simp only [RBG3_RS, RBG3_RS.direct, seqRight_eq_bind, Sp80090cSecond.run_bind, run_calls, components,
    Sp80090c.RS.DRBG_Generate_request, Sp80090c.bind_apply, show (get : Sp80090c.Call _ _) G = (.ok G, G) from rfl]
  by_cases last : i ∈ G.last_call <;>
    simp only [last, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false, reseed, generate, pure_eq, Plan.run,
      Sp80090c.bind_apply, Sp80090c.RS.atDRBG]
  · generalize Sp80090c.Reseeding.reseed _ i a h G.toDRBG = r
    rcases r with ⟨_ | _, D⟩; · rfl
    dsimp only
    rcases Sp80090c.DRBG_Generate ((how (R := R) S b (Get := Get)).Get (design d.limited)) i n s a h D with ⟨_ | _, _⟩ <;> rfl
  · rcases Sp80090c.DRBG_Generate ((how (R := R) S b (Get := Get)).Get (design d.limited)) i n s a h G.toDRBG with ⟨_ | _, _⟩ <;> rfl

end

/-! ## The constructions over entropy sources -/

section
variable {S : Sp80090c.Sources σ} {R : Device σ} (answers : Answers R S.Get_entropy_bitstring) (d : Design)

/-- The sources of the first text as a randomness source. -/
noncomputable def sources (S : Sp80090c.Sources σ) (d : Design) (m : Sp80090c.Method) : RandomnessSource :=
  if d.seedlen.isSome then .fullEntropy (if S.full_entropy m then none else some (conditioning S.C)) (method m) else
  match S.access with
  | .conditioned_full_entropy_input => .fullEntropy (some (conditioning S.C)) (method m)
  | .entropy_bitstring => .direct (method m)
  | .conditioned_input => .conditioned (conditioning S.C) (method m)

/-- The conditions of the second text hold of them. -/
theorem sources_allowed (m) : (sources S d m).Entropy d (method m) ∧
    (S.access ≠ .conditioned_input → ¬sources S d m matches .conditioned ..) ∧
    (sources (S.asFullEntropy m) d m).Initial := by
  obtain ⟨_, _ | _⟩ := d <;> cases e : S.access <;> cases f : S.full_entropy m <;>
    simp [sources, RandomnessSource.Entropy, RandomnessSource.Initial, Sp80090c.Sources.asFullEntropy, e, f]

private theorem along {β : Sp80090c.Design → Type} (f : (M : Sp80090c.Design) → M.unit = d.M.unit → β M) :
    f (design d.limited) rfl ≍ f (design d).limited rfl := by
  have {M M'} (e : M = M') (h h') : f M h ≍ f M' h' := by subst e; rfl
  exact this (limited d) ..

include answers

theorem sources_request (m) : request R (sources S d m) = S.request (design d) m := by
  funext n s; exact fromEntropySources answers n m d ..

variable (m : Sp80090c.Method) (i n s : Nat) {a : Bits} (h : d.M.unit ∣ len(a))

theorem RBG2.requests {hS} :
    let device := Sp80090cSecond.RBG2 (k := k) d (method m) (sources S d m) (sources S d m) R .reseed hS
    device (.DRBG_Instantiate s a) ≍ (Fin.val <$> Sp80090c.RBG2.Instantiate_request (k := k) S (design d) m s a h :) ∧
    device (.DRBG_Generate i n s a) ≍ Sp80090c.RBG2.Generate_request (k := k) S (design d) m i n s a h ∧
    device (.DRBG_Reseed i a) ≍ Sp80090c.RBG2.Reseed_request (k := k) S (design d) m i a h := by
  simp only [(RBG2 d _ _ _ hS R R).1, sources_request answers]
  exact ⟨(heq_of_eq (DRBG_Instantiate d.limited _ _ h s)).trans (along d fun M e =>
      (Fin.val <$> Sp80090c.DRBG_Instantiate (k := k) (M.seeding (S.request (design d) m)) s a (e ▸ h) :)),
    (heq_of_eq (DRBG_Generate d.limited _ _ h i n s)).trans (along d fun M e =>
      Sp80090c.DRBG_Generate (k := k) (M.reseeding (S.request (design d) m)) i n s a (e ▸ h)),
    (heq_of_eq (DRBG_Reseed d.limited _ _ h i)).trans (along d fun M e =>
      Sp80090c.DRBG_Reseed (k := k) (M.reseeding (S.request (design d) m)) i a (e ▸ h))⟩

theorem XOR.requests {hS} (requested top) :
    let device := RBG3_XOR (k := k) d (if S.full_entropy .Method_1 then none else some (conditioning S.C))
      (sources S d .Method_1) (sources S d .Method_1) R hS
    device (RBG3_Instantiate requested a) ≍
      (Fin.val <$> Sp80090c.XOR.Instantiate_request (k := k) S (design d) requested a h top :) ∧
    device (RBG3_Generate i n a) ≍ Sp80090c.XOR.RBG3_Generate_request (k := k) S (design d) i n a h := by
  have source n := Request_entropy answers n .Method_1 (S.full_entropy .Method_1)
  simp only [RBG3_XOR, (RBG2 d _ _ _ _ R R).1, sources_request answers]
  exact ⟨(heq_of_eq (RBG3.Instantiate d.limited _ _ h requested)).trans (along d fun M e =>
      (Fin.val <$> Sp80090c.Instantiate_RBG3_DRBG_request M.toMechanism requested
        (Sp80090c.RBG3_XOR_Instantiate (k := k) (M.seeding (S.request (design d) .Method_1)) a (e ▸ h)) :)),
    (heq_of_eq ((RBG3_XOR_Generate d.limited _ _ R i n h _).trans (by erw [funext source]; rfl))).trans (along d fun M e =>
      Sp80090c.RBG3_XOR_Generate (k := k) (M.reseeding (S.request (design d) .Method_1)) _ i n a (e ▸ h))⟩

/-- With this, the theorems on `RS` above apply. -/
theorem RS.reseeding (b Get allowed) : how (R := R) (sources S d .Method_1) b (Get := Get) =
    S.reseeding (design d) (if b = .B then some Get else none) allowed := by
  rw [how, sources_request answers]; rfl

theorem RS.Instantiate_request {b reseed hS} (requested top) :
    (fun G : Sp80090c.RS (design d.limited) k σ =>
      RBG3_RS d b (sources S d .Method_1) reseed R hS (RBG3_Instantiate requested a) (G.toDRBG, G.last_call)) ≍
    fun G => (Sp80090c.RS.Instantiate_request (k := k) S (design d) requested a h top G).map (·.map Fin.val)
      fun G => (G.toDRBG, G.last_call) := by
  refine .trans (heq_of_eq (funext fun G => ?_)) (along d fun M e (G : Sp80090c.RS M k σ) =>
    ((Sp80090c.RS.atDRBG (Sp80090c.Instantiate_RBG3_DRBG_request M.toMechanism requested
      (Sp80090c.RBG3_RS_Instantiate (M.seeding (S.request (design d) .Method_1)) a (e ▸ h))) >>= fun j => do
        modify fun G => {G with last_call := G.last_call.filter (· ≠ j.val)}
        return j : Sp80090c.Call _ _) G).map (·.map Fin.val) fun G => (G.toDRBG, G.last_call))
  have := congrFun (RBG3.Instantiate (k := k) d.limited (d.source .instantiate (sources S d .Method_1).seeding R)
    (d.source b.purpose reseed.seeding R) h requested) G.toDRBG
  refine (congrArg (noting · G.last_call fun j => G.last_call.filter (· ≠ j)) this).trans ?_
  rw [source, sources_request answers, (amount d).1, map_apply, Sp80090c.bind_apply, Sp80090c.RS.atDRBG,
    Sp80090c.RBG3_Instantiate_eq]
  generalize e : Sp80090c.Instantiate_RBG3_DRBG_request _ requested _ G.toDRBG = r
  erw [e]
  rcases r with ⟨_ | _, _⟩ <;> rfl

end

/-! ## 7 -/

/-- The place of construction `i`. -/
def node {n} (t : Tree n) (i : Nat) : Sp80090c.Node := (i :: t.ancestors i).dropLast

theorem root_last {n} (t : Tree n) {i} (hi : i < n) : (i :: t.ancestors i).getLast (by simp) = 0 := by
  induction t generalizing i with
  | root => simpa [Tree.ancestors] using hi
  | @child n t d p ih =>
    simp only [Tree.ancestors]
    split
    · simpa using ih p.isLt
    · simpa using ih (by omega)

theorem mayReseed {n} (t : Tree n) {i j} (hj : j < n) :
    t.MayReseed i j ↔ Sp80090c.mayReseed (some (node t j)) (node t i) := by
  have chain {i} (hi : i < n) : node t i ++ [0] = i :: t.ancestors i := by
    rw [node, ← root_last t hi, List.dropLast_append_getLast]
  have step {i p rest} (e : t.ancestors i = p :: rest) : node t i = i :: node t p := by
    simp [node, e, t.ancestors_cons e]
  have lt {i p rest} (e : t.ancestors i = p :: rest) : p < n := by
    have := t.lt_of_mem_ancestors (e ▸ List.mem_cons_self); omega
  have inj {i j} (hi : i < n) (hj : j < n) (e : node t i = node t j) : i = j :=
    (List.cons.inj ((chain hi).symm.trans (e ▸ chain hj))).1
  rcases e : t.ancestors i with _ | ⟨p, rest⟩
  · simp [Tree.MayReseed, node, e, Sp80090c.mayReseed, Sp80090c.Node.parent]
  have suffix : node t j <:+ node t p ↔ j ∈ p :: rest := by
    rw [← List.suffix_append_self_iff (l₃ := [0]), chain hj, chain (lt e), ← t.ancestors_cons e, ← e]
    exact ⟨fun h => h.subset List.mem_cons_self, t.ancestors_suffix⟩
  simp only [Tree.MayReseed, step e, e, Sp80090c.mayReseed, Sp80090c.Node.parent, Bool.or_eq_true,
    List.isSuffixOf_iff_suffix, suffix]
  obtain rfl := t.ancestors_cons e
  rcases ep : t.ancestors p with _ | ⟨g, _⟩ <;> rcases ej : t.ancestors j with _ | ⟨g', _⟩
  iterate 3 simp [node, ep, ej, Sp80090c.Node.siblings]
  have := @inj g' g (lt ej) (lt ep)
  simp only [step ep, step ej, Sp80090c.Node.siblings]
  grind

end Standards.Sp80090cSecond.Agree
