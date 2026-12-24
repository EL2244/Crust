import Standards.Sp80090aSecond.Agree
import Theorems.Sp80090a.Examples
import Theorems.Sp80090a.Tables

/-! The two texts of Appendix B agree. The first has ERROR_FLAG for every message, and keeps the counter for the
nonce apart from the source. -/
namespace Standards.Sp80090aSecond.Agree
open Sp80090a (Flag)
variable {σ α S : Type} {M : Sp80090a.Mechanism} {k : Nat}

def message : Flag → String
  | .ERROR_FLAG => "ERROR_FLAG"
  | .CATASTROPHIC_ERROR_FLAG => "CATASTROPHIC_ERROR_FLAG"

def flag (s : String) : Flag := if s = "CATASTROPHIC_ERROR_FLAG" then .CATASTROPHIC_ERROR_FLAG else .ERROR_FLAG

def messages {u u'} (G : Sp80090a.Source u σ) (hu : u = u' := by rfl) : Get_entropy_input String σ u' := fun s e lo hi p =>
  (G e lo hi p s).map (fun | .ok X => .ok ⟨X, X.2.2.1, X.2.2.2, hu ▸ X.2.1⟩ | .error f => .error (message f)) id

/-- The states along `f`, and the source along `g`. -/
def carry {τ : Type} (f : Sp80090a.InternalState M → S) (g : σ → τ) (D : Sp80090a.DRBG M k σ) : DRBG S τ k :=
  ⟨D.internal_state.map (·.map f), g D.source⟩

private theorem both_ite {α β γ} {f : α → γ} {g : β → γ} {c} [Decidable c] {a b a' b'} (yes : c → f a = g a')
    (no : ¬c → f b = g b') : f (if c then a else b) = g (if c then a' else b') := by split <;> simp [*]

private theorem both_dite {α β γ} {f : α → γ} {g : β → γ} {c} [Decidable c] {a b a' b'} (yes : ∀ h, f (a h) = g (a' h))
    (no : ∀ h, f (b h) = g (b' h)) : f (dite c a b) = g (dite c a' b') := by split <;> simp [*]

private theorem flag_message (f) : flag (message f) = f := by cases f <;> rfl

private theorem obtain {τ} (f : _ → S) (g : σ → τ) (D : Sp80090a.DRBG M k σ) (i) :
    (carry f g D).obtain i = (D.obtain i).map (Prod.map id f) := by
  unfold Sp80090a.DRBG.obtain Sp80090aSecond.DRBG.obtain
  split <;> simp [carry, Function.comp_def]

private theorem set {τ} (f : _ → S) (g : σ → τ) (D : Sp80090a.DRBG M k σ) (i s) :
    carry f g (D.set i (some s)) = (carry f g D).set i (some (f s)) := by
  simp [carry, Sp80090a.DRBG.set, Sp80090aSecond.DRBG.set]

theorem Find_state_space {τ} (f : _ → S) (g : σ → τ) (D : Sp80090a.DRBG M k σ) (s) :
    Sp80090aSecond.Find_state_space ({ carry f g D with source := s } : DRBG S τ k) =
      (Sp80090a.Find_state_space D).mapError fun _ => "No unused internal state" := by
  have : (D.internal_state.map (·.map f)).findFinIdx? (·.isNone) = D.internal_state.findFinIdx? (·.isNone) := by
    rcases D.internal_state with ⟨a, rfl⟩
    refine Option.map_injective (f := Fin.val) (fun _ _ => Fin.ext) ?_
    simp [Vector.findFinIdx?, ← Array.findIdx?_eq_map_findFinIdx?_val, Function.comp_def]
  simp only [Sp80090aSecond.Find_state_space, Sp80090a.Find_state_space, carry, this]
  cases D.internal_state.findFinIdx? (·.isNone) <;> rfl

private theorem succ (c : BitVec 32) : Sp80090a.bitsMod (int (bitsMsb c) + 1) 32 = bitsMsb (c + 1) := by
  have : int (bitsMsb c) = c.toNat := by simp [int, natOfBitsMsb, bitsMsb, natOfBitsLsb_bitsLsb]
  exact congrArg bitsMsb (BitVec.eq_of_toNat_eq (by simp [this, BitVec.toNat_add]; omega))

/-- The first text has Table 1 as a theorem. -/
theorem possibleStrengths {G : Sp80090a.Source M.unit σ} {D D' : Sp80090a.DRBG M k σ} {n s p x h i}
    (e : Sp80090a.Instantiate_function G D n s p x h = (.ok i, D')) :
    ∃ t ∈ possibleStrengths M.highest_supported_security_strength,
      D'.internal_state[i].map (·.security_strength) = some t := by
  obtain ⟨t, ht, mem⟩ := Sp80090a.table1 e
  refine ⟨t, ?_, ht⟩
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at mem
  simp [Sp80090aSecond.possibleStrengths, Sp80090aSecond.strengths]; omega

/-! ## B.1 -/

def b1 (s : Sp80090a.InternalState Sp80090a.B1.M) : B1.State :=
  let W : Sp80090a.Hash_DRBG.State Sp80090a.SHA1 := s.working_state
  ⟨W.V, W.C, W.reseed_counter, s.security_strength, s.prediction_resistance_flag⟩

section
variable (G : Sp80090a.Source 1 σ) (D : Sp80090a.DRBG Sp80090a.B1.M 10 σ) (c : BitVec 32)

private theorem df1 (x h) : Sp80090a.Hash_df Sp80090a.SHA1 x 440 h = B1.Hash_df x h.1 := Hash_df ..

theorem B1.Hash_DRBG_Instantiate_function (s p x) :
    let r := Sp80090a.B1.Hash_DRBG_Instantiate_function G D (bitsMsb c) s p x
    ∃ c', r.2 = bitsMsb c' ∧ r.1.map id (carry b1 (·, c')) =
      (Sp80090aSecond.B1.Hash_DRBG_Instantiate_function (messages G) (carry b1 (·, c) D) s p x).map
        (·.mapError flag) id := by
  unfold Sp80090a.B1.Hash_DRBG_Instantiate_function Sp80090aSecond.B1.Hash_DRBG_Instantiate_function
  split; · exact ⟨c, rfl, rfl⟩
  split; · exact ⟨c, rfl, rfl⟩
  dsimp only [messages]
  rcases e : G (if s ≤ 112 then 112 else 128) (if s ≤ 112 then 112 else 128) 1000 p D.source with ⟨f | ⟨y, hy⟩, s'⟩
  · exact ⟨c, rfl, by simp only [carry, e, Prod.map, Except.mapError, flag_message, id]⟩
  · refine ⟨c + 1, ?_⟩
    simp only [show (carry b1 (·, c) D).source = (D.source, c) from rfl, e, Prod.map, id, Find_state_space,
      succ, Sp80090a.Find_state_space]
    cases D.internal_state.findFinIdx? (·.isNone)
    · exact ⟨rfl, rfl⟩
    · refine ⟨rfl, ?_⟩
      simp only [set, b1, df1]; rfl

theorem B1.Hash_DRBG_Reseed_function (i p a) :
    (Sp80090a.B1.Hash_DRBG_Reseed_function G D i p a).map id (carry b1 (·, c)) =
      (Sp80090aSecond.B1.Hash_DRBG_Reseed_function (messages G) (carry b1 (·, c) D) i p a).map (·.mapError flag) id := by
  unfold Sp80090a.B1.Hash_DRBG_Reseed_function Sp80090aSecond.B1.Hash_DRBG_Reseed_function
  rw [obtain]
  rcases D.obtain i with _ | ⟨j, s⟩; · rfl
  dsimp only [Option.map, Prod.map, id, messages]
  split; · rfl
  rcases e : G s.security_strength s.security_strength 1000 p D.source with ⟨f | ⟨y, hy⟩, s'⟩
  · simp only [carry, b1, e, Except.mapError, flag_message]
  · simp only [show (carry b1 (·, c) D).source = (D.source, c) from rfl, b1, e, set, df1]; rfl

theorem B1.Hash_DRBG_Generate_function.rest (i s n a h) :
    (Sp80090a.B1.Hash_DRBG_Generate_function.from7 D i s n a h).map id (carry b1 (·, c)) =
      (Sp80090aSecond.B1.Hash_DRBG_Generate_function.rest (carry b1 (·, c) D) i (b1 s) n a h).map
        (·.mapError flag) id := by
  have one (X : Bits) : Sp80090a.bitsMod (int X + 1) 440 = Sp80090aSecond.sumMod [X] 1 440 := by simp [← sumMod]
  have loop (V i) : Sp80090a.B1.Hash_DRBG_Generate_function.for V i =
      forAppend i V fun data => (Sp80090aSecond.sumMod [data] 1 440, Sp80090aSecond.B1.Hash data) := by
    induction i with
    | zero => rfl
    | succ i ih => simp only [Sp80090a.B1.Hash_DRBG_Generate_function.for, forAppend, ih, one]; rfl
  have two (X Y : Bits) : Sp80090a.bitsMod (int X + int Y) 440 = Sp80090aSecond.sumMod [X, Y] 0 440 := by
    simp [← sumMod]
  have three (X Y Z : Bits) (r) : Sp80090a.bitsMod (int X + int Y + int Z + r) 440 =
      Sp80090aSecond.sumMod [X, Y, Z] r 440 := by simp [← sumMod, Nat.add_assoc]
  simp only [Sp80090a.B1.Hash_DRBG_Generate_function.from7, Prod.map, id, set, b1, three, loop]
  simp only [two]
  rfl

theorem B1.Hash_DRBG_Generate_function (i n t p a) :
    (Sp80090a.B1.Hash_DRBG_Generate_function G D i n t p a).map id (carry b1 (·, c)) =
      (Sp80090aSecond.B1.Hash_DRBG_Generate_function (messages G) (carry b1 (·, c) D) i n t p a).map
        (·.mapError flag) id := by
  unfold Sp80090a.B1.Hash_DRBG_Generate_function Sp80090aSecond.B1.Hash_DRBG_Generate_function
  rw [obtain]
  rcases o : D.obtain i with _ | ⟨j, s⟩; · rfl
  obtain rfl := (Sp80090a.obtain_eq_some.1 o).1
  dsimp only [Option.map, Prod.map_apply, id]
  refine both_ite (fun _ => rfl) fun _ => ?_
  refine both_ite (fun _ => rfl) fun _ => ?_
  refine both_dite (fun _ => rfl) fun _ => ?_
  refine both_ite (fun _ => ?_) fun _ => Hash_DRBG_Generate_function.rest ..
  have R := B1.Hash_DRBG_Reseed_function G D c j p a
  split <;> rename_i D' e <;> split <;> rename_i d e' <;> rw [e, e'] at R <;>
    obtain ⟨h1, rfl⟩ : _ ∧ carry b1 (·, c) D' = d := Prod.mk.inj R <;> cases h1
  · rfl
  · obtain ⟨s', h⟩ := Option.isSome_iff_exists.1 (Sp80090a.B1.reseeded _ _ e)
    simp only [obtain, Sp80090a.obtain_val, h, Option.map_some, Option.get_some, Prod.map_apply]
    exact Hash_DRBG_Generate_function.rest ..

end

/-! ## B.2 -/

def b2 (s : Sp80090a.InternalState Sp80090a.B2.M) : B2.State :=
  let W : Sp80090a.HMAC_DRBG.State Sp80090a.SHA256 := s.working_state
  ⟨W.V, W.Key, W.reseed_counter, s.security_strength⟩

section
variable (G : Sp80090a.Source 1 σ) (D : Sp80090a.DRBG Sp80090a.B2.M 3 σ)

private theorem update2 (x K V h) : Sp80090a.HMAC_DRBG_Update Sp80090a.SHA256 x K V h =
    Sp80090aSecond.HMAC_DRBG_Update SHA_256 x K V h := HMAC_DRBG_Update ..

theorem B2.HMAC_DRBG_Instantiate_function (s x) :
    (Sp80090a.B2.HMAC_DRBG_Instantiate_function G D s x).map id (carry b2 id) =
    (Sp80090aSecond.B2.HMAC_DRBG_Instantiate_function (messages G) (carry b2 id D) s x).map (·.mapError flag) id := by
  unfold Sp80090a.B2.HMAC_DRBG_Instantiate_function Sp80090aSecond.B2.HMAC_DRBG_Instantiate_function
  split; · rfl
  split; · rfl
  dsimp only [messages]
  rcases e : G (3 * (if s ≤ 112 then 112 else if s ≤ 128 then 128 else if s ≤ 192 then 192 else 256) / 2)
    (3 * (if s ≤ 112 then 112 else if s ≤ 128 then 128 else if s ≤ 192 then 192 else 256) / 2) 1000 false D.source with ⟨f | ⟨y, hy⟩, s'⟩
  · simp only [carry, e, Prod.map, Except.mapError, flag_message, id]
  · simp only [show (carry b2 id D).source = D.source from rfl, e, Prod.map, id, Find_state_space,
      Sp80090a.Find_state_space]
    cases D.internal_state.findFinIdx? (·.isNone)
    · rfl
    · simp only [set, b2, Sp80090a.B2.HMAC_DRBG_Instantiate_algorithm]; erw [update2]; rfl

theorem B2.HMAC_DRBG_Generate_function (i n t) :
    (Sp80090a.B2.HMAC_DRBG_Generate_function D i n t).map id (carry b2 id) =
    (Sp80090aSecond.B2.HMAC_DRBG_Generate_function (carry b2 id D) i n t).map (fun
      | .ok bits => .ok (some bits)
      | .error "DRBG can no longer be used. A new instantiation is required" => .ok none
      | .error s => .error (flag s)) id := by
  unfold Sp80090a.B2.HMAC_DRBG_Generate_function Sp80090aSecond.B2.HMAC_DRBG_Generate_function
  rw [obtain]
  rcases D.obtain i with _ | ⟨j, ⟨V, Key, r⟩, s⟩; · rfl
  dsimp only [Option.map, Prod.map_apply, id]
  refine both_ite (fun _ => rfl) fun _ => ?_
  refine both_ite (fun _ => rfl) fun _ => ?_
  unfold B2.HMAC_DRBG_Generate_algorithm Sp80090a.B2.HMAC_DRBG_Generate_algorithm
  dsimp only
  by_cases h : r ≥ 10000
  · erw [if_yes h, if_yes h]; rfl
  · erw [if_no h, if_no h]
    simp only [Prod.map, id, set, b2, update2, whileShort_eq]; rfl

end

/-! ## B.3 and B.4 -/

/-- A mechanism of the first text has the limits and algorithms of an example of the second. -/
structure SameSteps (M : Sp80090a.Mechanism) (steps : Steps) where
  (V Key : M.WorkingState → Vector Bool 128)
  counter : M.WorkingState → Nat
  max_input : M.max_personalization_string_length = steps.max_input ∧ M.max_additional_input_length = steps.max_input
  unit : M.unit = steps.unit
  min_length : M.min_length = steps.min_length
  max_length : M.max_length = steps.max_length
  instantiate : ∀ t e n x e' n' x', e.val = e'.val → n.val = n'.val → x.val = x'.val →
    let W := M.Instantiate_algorithm t e n x
    (Key W, V W) = B3.CTR_DRBG_Update (steps.seed_material t e' n' x') (zeros 128) (zeros 128) ∧ counter W = 1
  reseed : ∀ t W e x e' x', e.val = e'.val → x.val = x'.val →
    let W' := M.Reseed_algorithm (security_strength := t) W e x
    (Key W', V W') = B3.CTR_DRBG_Update (steps.seed_material t e' ⟨[], by simp⟩ x') (Key W) (V W) ∧ counter W' = 1
  generate : ∀ W n x x', x.val = x'.val →
    (M.Generate_algorithm W n x).map (fun (bits, W) => (bits, V W, Key W, counter W)) =
      B3.CTR_DRBG_Generate_algorithm steps (V W) (Key W) (counter W) n x'

theorem B3.CTR_DRBG_Update (x Key V) :
    Sp80090a.B3.CTR_DRBG_Update x Key V = Sp80090aSecond.B3.CTR_DRBG_Update x Key V :=
  (Agree.CTR_DRBG_Update Sp80090a.AES_128 ⟨128, by decide⟩ ..).trans rfl

private theorem df3 (x h) : Sp80090a.df Sp80090a.AES_128 x h = Sp80090aSecond.df AES_128 x ⟨h.1, by omega⟩ := df ..

private theorem pad4 (x) : Sp80090a.B4.padded x = Sp80090aSecond.padToSeedlen AES_128 x.val x.2.2.2 :=
  congrFun (congrFun (padToSeedlen Sp80090a.AES_128) x.val) x.2.2.2

theorem B3.CTR_DRBG_Generate_algorithm (steps : Steps) (step W n x x') (hx : x.val = x'.val)
    (h : step x = steps.toSeedlen x') :
    (Sp80090a.B3.CTR_DRBG_Generate_algorithm (unit := steps.unit) (max := steps.max_input) step W n x).map
        (fun (bits, W) => (bits, W.V, W.Key, W.reseed_counter)) =
      Sp80090aSecond.B3.CTR_DRBG_Generate_algorithm steps W.V W.Key W.reseed_counter n x' := by
  have one (X : Bits) : Sp80090a.bitsMod (int X + 1) 128 = Sp80090aSecond.sumMod [X] 1 128 := by simp [← sumMod]
  simp only [Sp80090a.B3.CTR_DRBG_Generate_algorithm, Sp80090aSecond.B3.CTR_DRBG_Generate_algorithm, hx, h, one,
    show Sp80090a.B3.CTR_DRBG_Update = _ from funext₃ B3.CTR_DRBG_Update, whileShort_eq]
  exact both_ite (g := id) (fun _ => rfl) fun _ => rfl

theorem B3.steps : Nonempty (SameSteps Sp80090a.B3.M B3.steps) := ⟨{
  V := Sp80090a.CTR_DRBG.State.V, Key := Sp80090a.CTR_DRBG.State.Key
  counter := Sp80090a.CTR_DRBG.State.reseed_counter
  max_input := ⟨rfl, rfl⟩, unit := rfl, min_length := rfl, max_length := rfl
  instantiate := by
    rintro _ ⟨⟩ ⟨⟩ ⟨⟩ ⟨⟩ ⟨⟩ ⟨⟩ rfl rfl rfl
    exact ⟨(B3.CTR_DRBG_Update ..).trans (by rw [df3]; rfl), rfl⟩
  reseed := by
    rintro _ _ ⟨⟩ ⟨⟩ ⟨⟩ ⟨⟩ rfl rfl
    exact ⟨(B3.CTR_DRBG_Update ..).trans (by rw [df3]; simp only [Sp80090aSecond.B3.steps, List.append_nil]), rfl⟩
  generate := by
    rintro W n x ⟨⟩ rfl
    exact B3.CTR_DRBG_Generate_algorithm Sp80090aSecond.B3.steps Sp80090a.B3.derived W n x _ rfl
      (df3 _ (by have := x.2; simp only [Sp80090a.B3.M] at this; omega)) }⟩

theorem B4.steps : Nonempty (SameSteps Sp80090a.B4.M B4.steps) := ⟨{
  V := Sp80090a.CTR_DRBG.State.V, Key := Sp80090a.CTR_DRBG.State.Key
  counter := Sp80090a.CTR_DRBG.State.reseed_counter
  max_input := ⟨rfl, rfl⟩, unit := rfl, min_length := rfl, max_length := rfl
  instantiate := by
    rintro _ ⟨⟩ ⟨⟩ ⟨⟩ ⟨⟩ ⟨⟩ ⟨⟩ rfl rfl rfl
    exact ⟨(B3.CTR_DRBG_Update ..).trans (by erw [pad4]; rfl), rfl⟩
  reseed := by
    rintro _ _ ⟨⟩ ⟨⟩ ⟨⟩ ⟨⟩ rfl rfl
    exact ⟨(B3.CTR_DRBG_Update ..).trans (by erw [pad4]; rfl), rfl⟩
  generate := by
    rintro W n x ⟨⟩ rfl
    exact B3.CTR_DRBG_Generate_algorithm Sp80090aSecond.B4.steps Sp80090a.B4.padded W n x _ rfl (pad4 x) }⟩

/-- Step 6 of the instantiate function. In B.3 the value that is kept is the nonce. -/
theorem nonces (c : BitVec 32) :
    (Sp80090a.B3.incremented ⟨bitsMsb c, by simp⟩).val = (Sp80090aSecond.B3.steps.nonce c).1.val ∧
    (Sp80090a.B3.incremented ⟨bitsMsb c, by simp⟩).val = bitsMsb (Sp80090aSecond.B3.steps.nonce c).2 ∧
    ∀ n, (Sp80090a.B4.null n).val = (Sp80090aSecond.B4.steps.nonce c).1.val :=
  ⟨by simp only [Sp80090a.B3.incremented, Sp80090aSecond.B3.steps, succ],
    by simp only [Sp80090a.B3.incremented, Sp80090aSecond.B3.steps, succ], fun _ => rfl⟩

section
variable {steps : Steps} (S : SameSteps M steps) (G : Sp80090a.Source M.unit σ) (D : Sp80090a.DRBG M 5 σ) (c : BitVec 32)

def b3 (s : Sp80090a.InternalState M) : B3.State :=
  ⟨S.V s.working_state, S.Key s.working_state, S.counter s.working_state, s.security_strength⟩

private theorem messages_cases (t p s) :
    (∃ f s', G t (M.min_length t) M.max_length p s = (.error f, s') ∧
      messages G S.unit s t (steps.min_length t) steps.max_length p = (.error (message f), s')) ∨
    ∃ e e' s', G t (M.min_length t) M.max_length p s = (.ok e, s') ∧
      messages G S.unit s t (steps.min_length t) steps.max_length p = (.ok e', s') ∧ e.val = e'.val := by
  rw [← S.min_length, ← S.max_length]
  rcases h : G t (M.min_length t) M.max_length p s with ⟨f | e, s'⟩
  · exact .inl ⟨f, s', rfl, by simp [messages, h]⟩
  · exact .inr ⟨e, ⟨e, e.2.2.1, e.2.2.2, S.unit ▸ e.2.1⟩, s', rfl, by simp [messages, h], rfl⟩

theorem B3.CTR_DRBG_Instantiate_function (step n s x h) (hn : (step n).val = (steps.nonce c).1.val) :
    let r := Sp80090a.B3.CTR_DRBG_Instantiate_function G D step n s x h
    ∃ c', (r.2 = n ∧ c' = c ∨ r.2 = step n ∧ c' = (steps.nonce c).2) ∧ r.1.map id (carry (b3 S) (·, c')) =
      (Sp80090aSecond.B3.CTR_DRBG_Instantiate_function steps (messages G S.unit) (carry (b3 S) (·, c) D) s x
        (S.unit ▸ h)).map (·.mapError flag) id := by
  have m := S.max_input.1
  unfold Sp80090a.B3.CTR_DRBG_Instantiate_function Sp80090aSecond.B3.CTR_DRBG_Instantiate_function
  split; · exact ⟨c, .inl ⟨rfl, rfl⟩, rfl⟩
  split
  · exact ⟨c, .inl ⟨rfl, rfl⟩, by rw [dif_yes (by omega)]; rfl⟩
  rw [dif_no (by omega)]
  obtain ⟨f, s', e1, e2⟩ | ⟨e, e', s', e1, e2, he⟩ := messages_cases S G (if s ≤ 112 then 112 else 128) true D.source
  · exact ⟨c, by simp only [carry, e1, e2, Prod.map, Except.mapError, flag_message, id, and_self, true_or]⟩
  · refine ⟨(steps.nonce c).2, ?_⟩
    simp only [show (carry (b3 S) (·, c) D).source = (D.source, c) from rfl, e1, e2, Prod.map, id,
      Find_state_space, Sp80090a.Find_state_space]
    cases D.internal_state.findFinIdx? (·.isNone)
    · exact ⟨.inr ⟨rfl, trivial⟩, rfl⟩
    · have := S.instantiate _ e (step n) ⟨x, h, by omega, by omega⟩ e' _ ⟨x, by omega, by omega, S.unit ▸ h⟩ he hn rfl
      refine ⟨.inr ⟨rfl, trivial⟩, ?_⟩
      simp only [set, b3, Except.mapError, ← this.1, this.2]; rfl

open Sp80090a.B3 (always)

theorem B3.CTR_DRBG_Reseed_function (i p a h) :
    (Sp80090a.B3.CTR_DRBG_Reseed_function (always G) D i p a h).map id (carry (b3 S) (·, c)) =
      (Sp80090aSecond.B3.CTR_DRBG_Reseed_function steps (messages G S.unit) (carry (b3 S) (·, c) D) i a
        (S.unit ▸ h)).map (·.mapError flag) id := by
  have m := S.max_input.2
  unfold Sp80090a.B3.CTR_DRBG_Reseed_function Sp80090aSecond.B3.CTR_DRBG_Reseed_function
  rw [obtain]
  rcases D.obtain i with _ | ⟨j, s⟩; · rfl
  dsimp only [Option.map, Prod.map_apply, id, always]
  split
  · rw [dif_yes (by omega)]; rfl
  rw [dif_no (by omega)]
  obtain ⟨f, s', e1, e2⟩ | ⟨e, e', s', e1, e2, he⟩ := messages_cases S G s.security_strength true D.source
  · simp only [carry, b3, e1, e2, Prod.map, Except.mapError, flag_message, id]
  · have := S.reseed _ s.working_state e ⟨a, h, by omega, by omega⟩ e' ⟨a, by omega, by omega, S.unit ▸ h⟩ he rfl
    simp only [show (carry (b3 S) (·, c) D).source = (D.source, c) from rfl, b3, e1, e2, Prod.map, id, set, ← this.1,
      this.2]
    rfl

def input3 (a : Sp80090a.Input M.unit 0 M.max_additional_input_length) : Input steps.unit 0 steps.max_input :=
  ⟨a, a.2.2.1, S.max_input.2 ▸ a.2.2.2, S.unit ▸ a.2.1⟩

theorem B3.CTR_DRBG_Generate_function.step7 (i s p f a) :
    (Sp80090a.B3.CTR_DRBG_Generate_function.reseed (always G) D i s p a f).map
        (·.map (Prod.map (b3 S) (input3 S))) (carry (b3 S) (·, c)) =
      (Sp80090aSecond.B3.CTR_DRBG_Generate_function.step7 steps (messages G S.unit) (carry (b3 S) (·, c) D) i (b3 S s)
        p f (input3 S a)).map (·.mapError flag) id := by
  unfold Sp80090a.B3.CTR_DRBG_Generate_function.reseed Sp80090aSecond.B3.CTR_DRBG_Generate_function.step7
  refine both_ite (fun _ => ?_) fun _ => rfl
  have R := B3.CTR_DRBG_Reseed_function S G D c i p a a.2.1
  split <;> rename_i D' e <;> split <;> rename_i d e' <;> erw [e, e'] at R <;>
    obtain ⟨h1, rfl⟩ : _ ∧ carry (b3 S) (·, c) D' = d := Prod.mk.inj R <;> cases h1
  · rfl
  · obtain ⟨s', _, _, _, _, h, -⟩ := Sp80090a.B3.reseeded _ _ e
    simp only [obtain, Sp80090a.obtain_val, h, Option.map_some, Option.get_some, Prod.map_apply]
    rfl

theorem B3.CTR_DRBG_Generate_function.loop (i s n p f a) :
    (Sp80090a.B3.CTR_DRBG_Generate_function.from7 (always G) D i s n p a f).map id (carry (b3 S) (·, c)) =
      (Sp80090aSecond.B3.CTR_DRBG_Generate_function.loop steps (messages G S.unit) (carry (b3 S) (·, c) D) i (b3 S s)
        n p f (input3 S a)).map (·.mapError flag) id := by
  fun_induction Sp80090a.B3.CTR_DRBG_Generate_function.from7 (always G) D i s n p a f with
  | case1 D s a f _ D' h7 =>
    have h7 := h7 ▸ CTR_DRBG_Generate_function.step7 S G D c i s p f a
    rw [Sp80090aSecond.B3.CTR_DRBG_Generate_function.loop]
    split <;> rename_i e <;> rw [e] at h7 <;> cases h7
    rfl
  | case2 D s a f s' a' D' h7 h8 _ ih =>
    have h7 := h7 ▸ CTR_DRBG_Generate_function.step7 S G D c i s p f a
    have h8 := h8 ▸ S.generate s'.working_state n a' (input3 S a') rfl
    rw [Sp80090aSecond.B3.CTR_DRBG_Generate_function.loop]
    split <;> rename_i e <;> rw [e] at h7 <;> cases h7
    split <;> rename_i e <;> cases h8.trans e
    exact ih
  | case3 D s a f s' a' D' h7 bits W h8 =>
    have h7 := h7 ▸ CTR_DRBG_Generate_function.step7 S G D c i s p f a
    have h8 := h8 ▸ S.generate s'.working_state n a' (input3 S a') rfl
    rw [Sp80090aSecond.B3.CTR_DRBG_Generate_function.loop]
    split <;> rename_i e <;> rw [e] at h7 <;> cases h7
    split <;> rename_i e <;> cases h8.trans e
    simp only [Prod.map, id, set]; rfl

theorem B3.CTR_DRBG_Generate_function (i n t p a h) :
    (Sp80090a.B3.CTR_DRBG_Generate_function (always G) D i n t p a h).map id (carry (b3 S) (·, c)) =
      (Sp80090aSecond.B3.CTR_DRBG_Generate_function steps (messages G S.unit) (carry (b3 S) (·, c) D) i n t p a
        (S.unit ▸ h)).map (·.mapError flag) id := by
  have m := S.max_input.2
  unfold Sp80090a.B3.CTR_DRBG_Generate_function Sp80090aSecond.B3.CTR_DRBG_Generate_function
  rw [obtain]
  rcases D.obtain i with _ | ⟨j, s⟩; · rfl
  dsimp only [Option.map, Prod.map_apply, id]
  refine both_ite (fun _ => rfl) fun _ => ?_
  refine both_ite (fun _ => rfl) fun _ => ?_
  split
  · rw [dif_yes (by omega)]; rfl
  rw [dif_no (by omega)]
  exact CTR_DRBG_Generate_function.loop S G D c j s n p false _

end
end Standards.Sp80090aSecond.Agree
