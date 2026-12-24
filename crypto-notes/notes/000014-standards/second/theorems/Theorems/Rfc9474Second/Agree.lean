import Theorems.Rfc9474
import Theorems.Rfc9474Second.Mathematics

/-! The two texts of RFC 9474 define the same functions, once the names of errors are forgotten. -/
namespace Standards.Rfc9474Second.Agree
open Rfc8017 Rfc9474 Mathematics GF

theorem bit_len (n : Positive) : size 2 n = Rfc9474.bit_len n :=
  eq_of_forall_ge_iff fun _ => size_le_iff.trans (bit_len_spec n)

theorem modulus_len (pk : PublicKey) : size 256 pk.n = Rfc9474.modulus_len pk :=
  have ⟨pos, lo, hi⟩ := k_spec pk.n.2
  le_antisymm (size_le_iff.2 hi) (by have := mt (size_le_iff (h := by decide)).1 lo.not_gt; change k _ ≤ _; omega)

theorem bytes_to_int (n : Positive) (X : Bytes) : (residue n X).val = Rfc9474.bytes_to_int X % n := rfl

theorem int_to_bytes {n : ℕ} (x : GF n) : Rfc9474.int_to_bytes x.val _ = some (octets x) :=
  I2OSP_eq_some.2 (OS2IP_octets x)

theorem random_integer_uniform : Range = Rfc9474.random_integer_uniform := rfl

private theorem inverse_iff {n : ℕ} [NeZero n] {x : ℕ} {y : GF n} : (x : ZMod n) * toZMod y = 1 ↔ x * y.val ≡ 1 [MOD n] := by
  rw [← ZMod.natCast_eq_natCast_iff]; push_cast; rfl

theorem inverse_mod (x : ℕ) (n : Positive) : (unit? (ofNat n x)).map (·.inv.val) = Rfc9474.inverse_mod x n := by
  ext y
  simp only [Option.map_eq_some_iff, unit?_eq_some, inverse_mod_eq_some]
  constructor
  · rintro ⟨u, e, rfl⟩
    exact ⟨u.inv.val_lt, inverse_iff.1 (by rw [← inv_eq u, e, toZMod_ofNat])⟩
  · rintro ⟨lt, e⟩
    obtain ⟨y, rfl⟩ : ∃ z : GF n, z.val = y := ⟨⟨y, lt⟩, rfl⟩
    exact ⟨⟨ofNat _ x, y, toZMod_injective (by rw [toZMod_mul, toZMod_ofNat, inverse_iff.2 e, toZMod_one])⟩, rfl, rfl⟩

theorem is_coprime (x : ℕ) (n : Positive) : (unit? (ofNat n x)).isSome = Rfc9474.is_coprime x n := by
  rw [← inverse_mod_isSome, ← inverse_mod, Option.isSome_map]

theorem slice (x i j h) : Rfc9474Second.slice x i j = (Rfc9474.slice x i j h).toList := by
  simp [slice_eq, Rfc9474.slice, List.drop_take]

/-- The parameters, preparations and variants of this text as those of the first. -/
def parameters (O : Options) : Parameters := ⟨O.Hash, O.MGF, O.saltLen, O.fits⟩

def preparation : Rfc9474Second.Preparation → Rfc9474.Preparation
  | .identity => .identity
  | .randomize => .randomized

def variant (v : Rfc9474Second.Variant) : Rfc9474.Variant := ⟨parameters v.options, preparation v.preparation⟩

theorem variants : variant ⟨.PSS, .randomize⟩ = RSABSSA_SHA384_PSS_Randomized ∧
    variant ⟨.PSSZERO, .randomize⟩ = RSABSSA_SHA384_PSSZERO_Randomized ∧
    variant ⟨.PSS, .identity⟩ = RSABSSA_SHA384_PSS_Deterministic ∧
    variant ⟨.PSSZERO, .identity⟩ = RSABSSA_SHA384_PSSZERO_Deterministic := ⟨rfl, rfl, rfl, rfl⟩

theorem Prepare (p : Rfc9474Second.Preparation) (msg random) :
    (p.draw random).map (fun x => (p.prepare msg x).toList) = (preparation p).Prepare msg random := by
  cases p <;> cases random <;>
    simp [preparation, Preparation.draw, Preparation.prepare, Preparation.Prepare, PrepareIdentity, PrepareRandomize]

theorem applicationMessage (p : Rfc9474Second.Preparation) (input h) :
    p.message input = some ((preparation p).applicationMessage input h) := by
  cases p
  · simp [preparation, Preparation.message, Preparation.applicationMessage, slice_eq, List.take_of_length_le]
  · have := h rfl
    simp [preparation, Preparation.message, Preparation.applicationMessage, slice_eq, Rfc9474.slice, this,
      List.take_of_length_le, show input.length - 1 + 1 = input.length by omega]

private theorem toOption_eq_some {α : Type} {x : Except Error α} {a} : x.toOption = some a ↔ x = .ok a := by
  cases x <;> simp [Except.toOption]

variable (O : Options) (pk : PublicKey)

theorem Blind (msg salt r) : (O.blind pk msg salt (some r)).toOption.map (fun (b, inv) => (b.toList, inv.val)) =
    (Rfc9474.Blind (parameters O) pk msg salt r).map fun (b, inv) => (b.toList, inv) := by
  have iff {b : Bytes} {inv : GF pk.n} : Blinds O pk msg salt r.val (toZMod inv) b ↔
      ∃ m ∈ encoded (parameters O) pk msg salt, m.Coprime pk.n ∧ (inv.val < pk.n ∧ r * inv.val ≡ 1 [MOD pk.n]) ∧
        OS2IP b = m * r ^ pk.e.val % pk.n := by
    simp only [Blinds, encoded, ZMod.isUnit_iff_coprime, inverse_iff, inv.val_lt, true_and, ← Nat.cast_pow,
      ← Nat.cast_mul, ZMod.val_natCast]
    rw [bit_len]; rfl
  ext ⟨b, inv⟩
  simp only [Option.map_eq_some_iff, toOption_eq_some, Prod.exists, blind_eq_ok, Prod.mk.injEq,
    Option.mem_def, Option.some.injEq, exists_eq_left', iff]
  constructor
  · rintro ⟨b, inv, h, rfl, rfl⟩
    exact ⟨b.cast (modulus_len pk), _, Blind_eq_some.2 h, rfl, rfl⟩
  · rintro ⟨b, inv, h, rfl, rfl⟩
    obtain ⟨m, h⟩ := Blind_eq_some.1 h
    exact ⟨b.cast (modulus_len pk).symm, ⟨inv, h.2.2.1.1⟩, ⟨m, h⟩, rfl, rfl⟩

theorem BlindSign (sk blinded) : (Server.blindSign ⟨sk, pk⟩ blinded).toOption.map (·.toList) =
    (Rfc9474.BlindSign pk sk blinded).map (·.toList) := by
  have iff {m s} : Root pk m s ↔ RSAVP1 pk s = some m := by
    simp only [Root, RSAVP1_eq, RSAEP_eq, ← Nat.cast_pow, ZMod.val_natCast, Option.ite_none_right_eq_some,
      Option.some.injEq, eq_comm (a := m)]
  ext s
  simp only [Option.map_eq_some_iff, toOption_eq_some, BlindSign_eq_some, ← iff]
  exact ⟨fun ⟨s, h, e⟩ => ⟨s.cast (modulus_len pk), blindSign_eq_ok.1 h, e⟩,
    fun ⟨s, h, e⟩ => ⟨s.cast (modulus_len pk).symm, blindSign_eq_ok.2 h, e⟩⟩

theorem Verify : O.verify = Rfc9474.Verify (parameters O) := rfl

theorem Finalize (msg blindSig) (inv : ℕ) : (O.finalize pk msg blindSig (ofNat _ inv)).toOption.map (·.toList) =
    (Rfc9474.Finalize (parameters O) pk msg blindSig inv).map (·.toList) := by
  ext s
  simp only [Option.map_eq_some_iff, toOption_eq_some, finalize_eq_ok, Finalize_eq_some, toZMod_ofNat, ← Nat.cast_mul,
    ZMod.val_natCast, ← modulus_len]
  exact ⟨fun ⟨s, h, e⟩ => ⟨s.cast (modulus_len pk), h, e⟩, fun ⟨s, h, e⟩ => ⟨s.cast (modulus_len pk).symm, h, e⟩⟩

theorem protocol (v : Rfc9474Second.Variant) (sk msg random salt r) :
    (v.protocol ⟨sk, pk⟩ msg ⟨random, salt, some r⟩).toOption =
      (Rfc9474.protocol (variant v) pk sk msg random salt r).map fun (input, sig) => (input, sig.toList) := by
  have transfer {α β γ : Type} {x : Except Error α} {y : Option β} {f : α → γ} {g : β → γ}
      (e : x.toOption.map f = y.map g) : (∀ a, x = .ok a → ∃ b, y = some b ∧ g b = f a) ∧
      ∀ b, y = some b → ∃ a, x = .ok a ∧ f a = g b := by
    cases x <;> cases y <;> simp_all [Except.toOption]
  ext ⟨input, sig⟩
  simp only [toOption_eq_some, Variant.protocol, Variant.request, Variant.conclude, bind_eq_ok, orError_eq_ok,
    Rfc9474.protocol, variant, ← Prepare, Option.bind_eq_bind, Option.map_eq_some_iff, Option.bind_eq_some_iff, pure,
    Except.pure, Except.ok.injEq, Prod.exists, Option.some.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨_, _, ⟨x, hx, b, inv, hb, rfl, rfl⟩, s, hs, σ, hσ, rfl, rfl⟩
    obtain ⟨⟨b', inv'⟩, hb', e⟩ := (transfer (Blind ..)).1 _ hb
    obtain ⟨eb, rfl⟩ : b'.toList = b.toList ∧ _ := Prod.mk.inj e
    obtain ⟨s', hs', e'⟩ := (transfer (BlindSign ..)).1 _ hs
    obtain ⟨σ', hσ', e''⟩ := (transfer (Finalize v.options pk _ _ inv.val)).1 _ (by rwa [ofNat_val])
    exact ⟨_, σ', ⟨_, ⟨x, hx, rfl⟩, b', _, hb', s', eb ▸ hs', σ', e' ▸ hσ', rfl, rfl⟩, rfl, e''⟩
  · rintro ⟨_, _, ⟨_, ⟨x, hx, rfl⟩, b', inv', hb', s', hs', σ', hσ', rfl, rfl⟩, rfl, rfl⟩
    obtain ⟨⟨b, inv⟩, hb, e⟩ := (transfer (Blind ..)).2 _ hb'
    obtain ⟨eb, rfl⟩ : b.toList = b'.toList ∧ _ := Prod.mk.inj e
    obtain ⟨s, hs, e'⟩ := (transfer (BlindSign ..)).2 _ hs'
    obtain ⟨σ, hσ, e''⟩ := (transfer (Finalize ..)).2 _ hσ'
    exact ⟨_, _, ⟨x, hx, b, inv, hb, rfl, rfl⟩, s, eb ▸ hs, σ, by rw [e']; rwa [ofNat_val] at hσ, rfl, e''⟩

end Standards.Rfc9474Second.Agree
