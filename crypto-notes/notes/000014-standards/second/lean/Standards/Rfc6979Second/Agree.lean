import Standards.Basic.Lemmas
import Standards.Field.Lemmas
import Standards.Rfc6979
import Standards.Rfc6979Second

/-! The two texts of RFC 6979 define the same functions. Each theorem has the name of a definition of the second
text, with the first text on the left. The first takes `x` and `k` in `Range q`, and `elem` gives their classes. -/
namespace Standards.Rfc6979Second.Agree
open Rfc6979 (Range)
variable {q : Nat} [NeZero q] {H : Hash}

def elem (k : Range q) : GF q := .ofNat q k.val

theorem val_elem (k : Range q) : (elem k).val = k.val := Nat.mod_eq_of_lt (by have := k.2; omega)

theorem mod_eq (n : Nat) : ((n : Int) mod q : GF q) = GF.ofNat q n := by
  apply GF.ext; exact (val_mod n q).trans (by rw [GF.val_ofNat]; omega)

theorem qlen : Rfc6979.qlen q = Rfc6979Second.qlen q := if_no (NeZero.ne q) ..
theorem rlen : Rfc6979.rlen q = Rfc6979Second.rlen q := by rw [Rfc6979.rlen, Rfc6979.rolen, qlen]

theorem bits2int (b) : Rfc6979.bits2int q b = Rfc6979Second.bits2int q b := by
  simp only [Rfc6979.bits2int, Rfc6979Second.bits2int, ← qlen]
  split <;> simp [Vector.toList_cast, qlen]

theorem bits2int' (b) : Rfc6979.bits2int q b = Rfc6979Second.bits2int' q b := by
  have lt (X : Bits) : natOfBitsLsb X < 2 ^ X.length := by
    induction X with
    | nil => decide
    | cons b X ih => have := b.toNat_le; simp only [natOfBitsLsb, List.foldr_cons, List.length_cons] at *; omega
  have zero (n) : natOfBitsLsb (List.replicate n false) = 0 := by induction n <;> simp_all [natOfBitsLsb, List.replicate_succ]
  simp only [bits2int, Rfc6979Second.bits2int, Rfc6979Second.bits2int', natOfBitsMsb]
  split
  · conv => rhs; rw [← List.take_append_drop (Rfc6979Second.qlen q) b, List.reverse_append, natOfBitsLsb_append]
    have := lt (b.drop (Rfc6979Second.qlen q)).reverse
    simp only [List.length_reverse, List.length_drop, List.take_append_drop] at *
    rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt this]; simp
  · simp [natOfBitsLsb_append, zero]

theorem int2octets (x : GF q) :
    (Rfc6979.int2octets q x.val x.val_lt).toList = (Rfc6979Second.int2octets q x).toList := by
  have (m n) (e : m = n) (h h') : (bytesBE (n := m) (.ofNatLT x.val h)).toList = (bytesBE (n := n) (.ofNatLT x.val h')).toList := by
    subst e; rfl
  exact this _ _ (by rw [Rfc6979.rolen, qlen]) ..

theorem bits2octets (b) : (Rfc6979.bits2octets q b).toList = (Rfc6979Second.bits2octets q b).toList := by
  rw [Rfc6979Second.bits2octets, ← bits2int]; exact int2octets _

/-- The key parameters of the second text for those of the first. Every curve is covered, binary ones included. -/
def dsa {p : Nat} [NeZero p] (D : Rfc6979.DSA p q) : DSA := ⟨p, D.g⟩
def ecdsa {F : Type} (E : Rfc6979.ECDSA F q) : ECDSA (Option (F × F)) :=
  ⟨fun k P => iterate E.add none P k, Option.map (E.toNat ·.1), some E.G⟩

/-- The first text gives `r = 0` where the second has no `r`. -/
def Matches (R : Range q → GF q) (r : GF q → Option (GF q)) : Prop := ∀ k, R k = (r (elem k)).getD 0

theorem DSA.publicKey {p : Nat} [NeZero p] (D : Rfc6979.DSA p q) (x) : D.publicKey x = (dsa D).publicKey q (elem x) := by
  rw [Rfc6979Second.DSA.publicKey, val_elem]; rfl
theorem ECDSA.publicKey {F : Type} (E : Rfc6979.ECDSA F q) (x) : E.publicKey x = (ecdsa E).publicKey q (elem x) := by
  rw [Rfc6979Second.ECDSA.publicKey, val_elem]; rfl

theorem DSA.r {p : Nat} [NeZero p] (D : Rfc6979.DSA p q) : Matches D.r ((dsa D).r q) := fun k => by
  rw [Rfc6979Second.DSA.r, val_elem, mod_eq]; rfl
theorem ECDSA.r {F : Type} (E : Rfc6979.ECDSA F q) : Matches E.r ((ecdsa E).r q) := fun k => by
  simp only [Rfc6979Second.ECDSA.r, val_elem, Rfc6979.ECDSA.r, ecdsa, Rfc6979.ECDSA.mul]
  split <;> simp [*, mod_eq]

variable {R : Range q → GF q} {r : GF q → Option (GF q)}

theorem signWith (m : Matches R r) (x h1 k) :
    (if Rfc6979.suitable R x h1 k then some (Rfc6979.pair R x h1 k) else none) =
      Rfc6979Second.signWith q r (elem x) h1 (elem k) := by
  have : elem k ≠ 0 := fun e => by
    have := k.2; have := val_elem k; rw [e] at this; have : GF.val (0 : GF q) = 0 := Nat.zero_mod q; omega
  simp only [Rfc6979.suitable, Rfc6979.pair, Rfc6979Second.signWith, m k, mod_eq, bits2int, this]
  cases r (elem k) with
  | none => simp
  | some v => by_cases v = 0 <;> simp [*, elem]; split <;> simp [*]

theorem suitable (m : Matches R r) (x h1 k) :
    Rfc6979.suitable R x h1 k = Rfc6979Second.suitable q r (elem x) h1 (elem k) := by
  rw [Rfc6979Second.suitable, ← signWith m]; split <;> simp [*]

theorem fill (K V T) : Rfc6979.fill H (Rfc6979.qlen q) K V T = Rfc6979Second.fill q H K V T := by
  fun_induction Rfc6979Second.fill q H K V T with
  | case1 V T _ c _ ih => rw [Rfc6979.fill, if_yes (qlen (q := q) ▸ c)]; exact ih
  | case2 V T _ c => rw [Rfc6979.fill, if_no (qlen (q := q) ▸ c)]

theorem candidates {s s'} (hs : ∀ k, s k = s' (elem k)) (K V h h') :
    (Rfc6979.search H s K V h).map elem = (Rfc6979Second.candidates q H s' K V h').map (·.val) := by
  have range (k : Nat) : (∃ range : 1 ≤ k ∧ k ≤ q - 1, s ⟨k, range⟩) ↔ 1 ≤ k ∧ k < q ∧ s' (.ofNat q k) :=
    ⟨fun ⟨a, b⟩ => ⟨a.1, by omega, (hs _).symm.trans b⟩, fun ⟨a, b, c⟩ => ⟨⟨a, by omega⟩, (hs _).trans c⟩⟩
  ext k; simp only [Option.map_eq_some_iff]; constructor
  · rintro ⟨a, ha, rfl⟩
    refine Rfc6979.search.partial_correctness H s h
      (fun K V a => ∃ b, Rfc6979Second.candidates q H s' K V h' = some b ∧ b.val = elem a) ?_ K V a ha
    intro next ih K V a ha
    rw [Rfc6979Second.candidates]
    simp only [fill, bits2int] at ha ⊢
    split at ha
    next c => rw [dif_yes ((range _).1 c)]; exact ⟨_, rfl, by rw [← Option.some.inj ha]; rfl⟩
    next c => rw [dif_no (mt (range _).2 c)]; exact ih _ _ _ ha
  · rintro ⟨a, ha, rfl⟩
    refine Rfc6979Second.candidates.partial_correctness q H s' h'
      (fun K V a => ∃ b, Rfc6979.search H s K V h = some b ∧ elem b = a.val) ?_ K V a ha
    intro next ih K V a ha
    rw [Rfc6979.search]
    simp only [fill, bits2int] at ha ⊢
    split at ha
    next c => rw [dif_yes ((range _).2 c)]; exact ⟨_, rfl, by rw [← Option.some.inj ha]; rfl⟩
    next c => rw [dif_no (mt (range _).1 c)]; exact ih _ _ _ ha

theorem generate {s s'} (hs : ∀ k, s k = s' (elem k)) (X h h') :
    (Rfc6979.generate H s X h).map elem = (Rfc6979Second.generate q H s' X h').map (·.val) :=
  candidates hs ..

theorem generateK (m : Matches R r) (x M h h') :
    (Rfc6979.k H R x M h).map elem = (Rfc6979Second.generateK q H r (elem x) M [] h').map (·.val) := by
  have := int2octets (elem x); simp only [val_elem] at this
  simp only [Rfc6979.k, Rfc6979.kOfHash, Rfc6979Second.generateK, this, bits2octets, List.append_nil]
  exact generate (suitable m x _) ..

theorem generateK_additional (m : Matches R r) (x M k') (hM : M.length < H.max) (h h') :
    (Rfc6979.kAdditional H (Rfc6979.suitable R x (bitsOfBytesMsb (H M hM))) x (bitsOfBytesMsb (H M hM)) k' h).map elem =
      (Rfc6979Second.generateK q H r (elem x) M k' h').map (·.val) := by
  have := int2octets (elem x); simp only [val_elem] at this
  simp only [Rfc6979.kAdditional, Rfc6979Second.generateK, Vector.toList_append, this, bits2octets]
  exact generate (suitable m x _) ..

theorem sign (m : Matches R r) (x M h h') :
    Rfc6979.signDeterministic H R x M h = Rfc6979Second.sign q H r (elem x) M h' := by
  have e := generateK m x M h h'
  rw [Rfc6979.signDeterministic, Rfc6979Second.sign]
  revert e
  cases Rfc6979.k H R x M h <;> cases Rfc6979Second.generateK q H r (elem x) M [] h' <;> simp
  rename_i a b; obtain ⟨b, hb⟩ := b; rintro rfl
  have s := signWith m x (bitsOfBytesMsb (H M h.1)) a
  rw [if_yes ((suitable m ..).trans hb)] at s
  simp [← s]

/-- The two limits on lengths are the same. -/
theorem Fits (n) : H.B + H.L + 1 + 2 * Rfc6979.rolen q + n < H.max ↔ Fits H (1 + Rfc6979Second.rlen q / 4 + n) := by
  simp only [← rlen, Rfc6979.rlen, Rfc6979Second.Fits]; omega

/-! In 3.3 the first text stops at a reseed interval, and the second has none. -/
namespace Alternate
open Sp80090a
variable {H : ApprovedHash}

/-- One request for `n` bits. -/
def step (W : HMAC_DRBG.State H) (n : Nat) : Bits × HMAC_DRBG.State H :=
  have := H.sizes
  ((HMAC_DRBG_Generate_algorithm H W.reseed_counter W n []).get (by simp [HMAC_DRBG_Generate_algorithm])).map (·.toList) id

theorem request_eq (I s) (W : HMAC_DRBG.State H) : Rfc6979.request (q := q) H I s W =
    if I < W.reseed_counter then none else
      let k := Rfc6979Second.bits2int q (step W (Rfc6979Second.qlen q)).1
      if hk : ∃ range : k ≠ 0 ∧ k < q, s ⟨k, by omega⟩ then some ⟨k, by have := hk.1; omega⟩
      else Rfc6979.request H I s (step W (Rfc6979Second.qlen q)).2 := by
  have e := qlen (q := q)
  have (n) (c : ¬I < W.reseed_counter) (h) : (HMAC_DRBG_Generate_algorithm H I W n [] h).map
      (Prod.map (·.toList) id) = some (step W n) := by simp [step, HMAC_DRBG_Generate_algorithm, c]
  rw [Rfc6979.request]
  by_cases c : I < W.reseed_counter <;> split <;> rename_i e'
  · rw [if_yes c]
  · simp [HMAC_DRBG_Generate_algorithm, c] at e'
  · simp [HMAC_DRBG_Generate_algorithm, c] at e'
  · have := (congrArg _ e').symm.trans (this _ c _)
    conv at this => rhs; rw [e]
    simp only [if_no c, bits2int, ← Option.some.inj this, Prod.map, id]

theorem requests {s s'} (hs : ∀ k, s k = s' (elem k)) (W k) :
    (∃ I, (Rfc6979.request H I s W).map elem = some k) ↔
      (Rfc6979Second.Alternate.requests q H s' W).map (·.val) = some k := by
  have range (k : Nat) : (∃ range : k ≠ 0 ∧ k < q, s ⟨k, by omega⟩) ↔ k ≠ 0 ∧ k < q ∧ s' (.ofNat q k) :=
    ⟨fun ⟨a, b⟩ => ⟨a.1, a.2, (hs _).symm.trans b⟩, fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, (hs _).trans c⟩⟩
  simp only [Option.map_eq_some_iff]; constructor
  · rintro ⟨I, a, ha, rfl⟩
    induction hn : I + 1 - W.reseed_counter generalizing W with
    | zero => rw [request_eq, if_yes (by omega)] at ha; cases ha
    | succ n ih =>
      rw [request_eq, if_no (by omega)] at ha
      rw [Rfc6979Second.Alternate.requests]
      dsimp only at ha; split at ha
      next c => exact ⟨_, dif_yes ((range _).1 c) .., by rw [← Option.some.inj ha]; rfl⟩
      next c =>
        obtain ⟨b, hb⟩ := ih _ ha (by simp [step, HMAC_DRBG_Generate_algorithm]; omega)
        exact ⟨b, (dif_no (mt (range _).2 c) ..).trans hb.1, hb.2⟩
  · rintro ⟨a, ha, rfl⟩
    refine (Rfc6979Second.Alternate.requests.partial_correctness q H s'
      (fun W a => ∃ I, ∀ J, I ≤ J → ∃ b, Rfc6979.request H J s W = some b ∧ elem b = a.val) ?_ W a ha).imp
        fun I h => h I (Nat.le_refl I)
    intro next ih W a ha
    dsimp only at ha; split at ha
    next c =>
      refine ⟨W.reseed_counter, fun J hJ => ?_⟩
      rw [request_eq, if_no (by omega)]
      exact ⟨_, dif_yes ((range _).2 c) .., by rw [← Option.some.inj ha]; rfl⟩
    next c =>
      obtain ⟨I, hI⟩ := ih _ _ ha
      refine ⟨max I W.reseed_counter, fun J hJ => ?_⟩
      obtain ⟨b, hb⟩ := hI J (by omega)
      rw [request_eq, if_no (by omega)]
      exact ⟨b, (dif_no (mt (range _).1 c) ..).trans hb.1, hb.2⟩

theorem generateK (m : Matches R r) (x h1 h h' k) :
    (∃ I, (Rfc6979.kOfDRBG H I (Rfc6979.suitable R x h1) x h1 h).map elem = some k) ↔
      (Rfc6979Second.Alternate.generateK q H r (elem x) h1 h').map (·.val) = some k := by
  have := int2octets (elem x); simp only [val_elem] at this
  simp only [Rfc6979.kOfDRBG, Rfc6979Second.Alternate.generateK, this, bits2octets]
  exact requests (suitable m x h1) ..

end Alternate

end Standards.Rfc6979Second.Agree
