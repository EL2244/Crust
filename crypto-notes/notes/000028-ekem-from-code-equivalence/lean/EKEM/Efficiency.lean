import EKEM.Efficiency.Algorithms
import EKEM.Costs.Test.Embedding
import EKEM.Machine.Programs
import EKEM.Correctness

/-! # The three algorithms are efficient

They are put together from the same routines as the reduction. -/

noncomputable section
namespace EKEM
open Complexity Test
set_option synthInstance.maxSize 2048

variable {a b : ℕ}

/-- It is enough to compute, on all strings of `a` bits, some function that agrees with `f` on the descriptions. -/
theorem Fast.of_computes {α : Type} {valid : α → Prop} {describe : α → List Bool} {f : Hash → α → Option (List Bool)}
    {v : Hash × (Fin a → Bool) → Option (Fin b → Bool)}
    (h : Computes ⟨.classical, Prod.fst, Set.range fun k : Empty => k.elim⟩ (wires Prod.snd) v (2 ^ 58))
    (small : a + b ≤ 2 ^ 40) (right : ∀ H x, valid x → v (H, fun i => padded (describe x) i) = optionBits b (f H x))
    (short : ∀ H x y, f H x = some y → y.length = b) : Fast valid describe f := by
  obtain ⟨A, classical, cost, runs⟩ := (h.straight (((Straight.free fun o : Option (Fin b → Bool) => o.isSome).pair
    (straight_getD fun _ => false)).then_free fun p => (Fin.cons p.1 p.2 : Fin (b + 1) → Bool)) rfl).program (by omega)
  refine ⟨A, classical, cost.imp fun t ht => ⟨ht.1.trans (by add_up), ht.2⟩, fun H x hx => runs _ _ _ ?_⟩
  simp only [right H x hx]
  rcases eq : f H x with _ | y
  · simp [flagged, optionBits]
  · simp [flagged, optionBits, ← first_eq_ofFn, first_padded (short H x y eq)]

/-! ## Secret keys -/

theorem SecretKey.encode_eq (sk : SecretKey) : sk.encode =
    sk.pk.encode ++ encodeSymbols ((List.finRange (dim Block)).flatMap fun i => .ofFn (coords (sk.a (unit i)))) := by
  have basis : (List.finRange (dim Block)).map unit =
      List.ofFn (fun i => ((Pi.single i 1, 0) : Block)) ++ .ofFn fun i => (0, Pi.single i 1) := by
    rw [← List.ofFn_fin_append, ← List.ofFn_eq_map]
    refine congrArg List.ofFn (funext fun (i : Fin (w + w)) =>
      coords.symm_apply_eq.2 (funext fun (j : Fin (w + w)) => ?_))
    change (Pi.single i 1 : Fin (w + w) → F) j = Fin.append (m := w) (n := w) _ _ j
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [Fin.append_left, Fin.append_right] <;> simp [Pi.single_apply, Fin.ext_iff, coords] <;> omega
  simp only [SecretKey.encode, ← basis, List.flatMap_map]
  simp only [← List.ofFn_fin_append]
  rfl

theorem straight_encodeSecret :
    StraightString (fun sk : {sk : SecretKey // sk.Valid} => sk.1.encode) (8 * 33590694) (2 ^ 44) := by
  have key := Straight.free fun sk : {sk : SecretKey // sk.Valid} => sk.1
  exact (((straight_encodeKey.comp ((key.then_free (·.pk)).subtype (·.2.pk))).append
    ((key.then_free (·.a)).rows.toCoords.encodeSymbols (a := dim Block * dim Block)
      (.flatMap (.finRange _) fun i => .map (.finRange _) fun M j => M i j) (fun _ => rfl) (by simp))).congr
    fun sk => by simp only [SecretKey.encode_eq, List.ofFn_eq_map]).cast (by add_up) (by add_up)

def readIsometry (s : ℕ → Bool) : Block →ₗ[F] Block :=
  ofRows fun i => coords.symm fun j => symbolAt s (dim Block * i + j)

theorem readIsometry_encode (a : Block →ₗ[F] Block) :
    readIsometry (padded (encodeSymbols ((List.finRange (dim Block)).flatMap fun i =>
      .ofFn (coords (a (unit i)))))) = a := by
  have entry (i j : Fin (dim Block)) :=
    getElem?_flatMap (f := fun i => List.ofFn (coords (a (unit i)))) (fun _ => List.length_ofFn) (.finRange _) i j.2
  simp only [List.getElem?_eq_getElem, List.length_finRange, Fin.is_lt, List.getElem_finRange, Option.bind_some,
    List.length_ofFn, List.getElem_ofFn] at entry
  refine LinearMap.ext fun y => Eq.trans ?_ (congrArg a (sum_unit y))
  simp [readIsometry, ofRows_apply, fun i j => symbolAt_encode (List.getElem?_eq_some_iff.1 (entry i j)).1, entry]

/-! ## Key generation -/

/-- The mask whose description is `s`, as a map on padded words. -/
def readMask (s : ℕ → Bool) : Word × F →ₗ[F] Word × F :=
  ((ofRows (V := Fin n → F) fun i => row fun b => s (15 * i + b)).prodMap .id).prodMap .id
where row (v : Fin 15 → Bool) (j : Fin n) : F :=
  if number (.ofFn fun b : Fin 14 => v b.castSucc) = j then if v (.last 14) then -1 else 1 else 0

theorem map_readMask (g : Mask n) {s : ℕ → Bool} (agree : ∀ i < 15 * n, s i = padded (describeMask g) i) (C : Padded) :
    C.map (readMask s) = move g id id C := by
  have width : Nat.clog 2 n = 14 := by rw [n_eq]; decide +kernel
  have bit (i : Fin n) (b : Fin 15) : s (15 * i + b) = padded (binary 14 (g.perm i) ++ [g.negates i]) b := by
    rw [agree _ (by omega), padded, describeMask, width, List.getD_eq_getElem?_getD, getElem?_flatMap (by simp) _ _ b.2]
    simp [padded]
  have row (i j : Fin n) : readMask.row (fun b => s (15 * i + b)) j =
      if i = g.perm.symm j then if g.negates i then -1 else 1 else 0 := by
    simp only [readMask.row, bit]
    simp only [padded_append, length_binary, Fin.val_castSucc, Fin.is_lt, ite_true]
    rw [← first_eq_ofFn, first_padded length_binary, number_binary (by have := n_eq; omega)]
    simp [Fin.val_inj, Equiv.eq_symm_apply]
  refine (image_eq_map _ _).symm.trans (congrArg (image · C)
    (funext fun c => Prod.ext (Prod.ext (funext fun j => ?_) rfl) rfl))
  change (∑ i : Fin n, c.1.1 i • readMask.row fun b => s (15 * i + b)) j = g.apply c.1.1 j
  simp only [Finset.sum_apply, Pi.smul_apply, row, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp [Mask.apply]

/-- The bits of the seed and the mask, whether the seed gives a first code, and that code. -/
abbrev KeyGenInput : Type := (Fin (512 + 15 * n) → Bool) × Bool × Skew

theorem fast_keyGen : Fast (fun p => p.1.length = 512) (fun p => p.1 ++ describeMask p.2)
    fun H (p : List Bool × Mask n) => (keyGenWith H p.1 p.2).map SecretKey.encode := by
  classical
  have bits := (Straight.free fun p : KeyGenInput => p.1).ofFn
  let code (p : KeyGenInput) := (rowSpan (rows p.2.2).1).map (readMask fun i => padded (.ofFn p.1) (512 + i))
  have positions := (Straight.vector fun i : Fin n =>
    (bits.read fun b : Fin 15 => 512 + (15 * i + b)).small readMask.row).ofRows (V := Fin n → F)
  have masked : Straight code _ := ((straight_rows.comp (.free fun p : KeyGenInput => p.2.2)).then_free
      (·.1)).span.mapSubspace <|
    .linearMap ((positions.applyMany (.const fun i => (unit (V := Word × F) i).1.1)).then_free
      fun v i => ((v i, (unit (V := Word × F) i).1.2), (unit (V := Word × F) i).2))
  let Good (p : KeyGenInput) := p.2.1 = true ∧ IsSelfDual (code p)
  have val := Straight.free fun p : Subtype Good => p.1
  have made := Straight.makeKey ((bits.first 512).comp val) ((masked.comp val).basisRows R)
    fun p => (span_basisRows_of_isSelfDual p.2.2).symm ▸ p.2.2
  have all : Straight (fun p : KeyGenInput => if Good p then
      optionBits (8 * 33590694) ((makeKey (first 512 (padded (.ofFn p.1))) (code p) 1).map SecretKey.encode)
        else none) _ :=
    (((Straight.free fun p : KeyGenInput => p.2.1).small (· = true)).and
      ((Straight.free fun X : Padded => X).isSelfDual.comp masked)).guard
      (p := Good) (fun _ => (ite_eq_right ·)) <|
    (made.optionMap (f := fun _ (sk : SecretKey) (i : Fin (8 * 33590694)) => padded sk.encode i)
      (straight_encodeSecret.comp (straight_result.subtype fun p => (makeKey_spec p.2).1)).bits).congr fun p => by
      simp only [ite_eq_left p.2, span_basisRows_of_isSelfDual p.2.2, optionBits, Option.map_map, Function.comp_def, id]
  have input := Computes.stored (Γ := ⟨.classical, Prod.fst, Set.range fun k : Empty => k.elim⟩)
    (v := (Prod.snd : Hash × (Fin (512 + 15 * n) → Bool) → _)) le_rfl
  refine .of_computes (((input.pair (computes_firstCode rfl Asks.self (input.ofFn.first 512))).straight all
    rfl).mono (by add_up))
    (by add_up) ?_ fun H p y h => ?_
  · rintro H ⟨seed, g⟩ (length : seed.length = 512)
    have seed_eq : first 512 (padded (first (512 + 15 * n) (padded (seed ++ describeMask g)))) = seed :=
      (first_eq_first.2 fun i lt => by simp [padded_first, padded_append, length, lt]; omega).trans
        (first_padded length)
    have moved := map_readMask g (s := fun i =>
        padded (first (512 + 15 * n) (padded (seed ++ describeMask g))) (512 + i))
      fun i lt => by simp [padded_first, padded_append, length, lt]
    simp only [Good, code, ← first_eq_ofFn, id, seed_eq, moved, ← makeKey_eq_one, keyGenWith, expand_eq]
    cases (firstCode H seed).1
    exacts [ite_eq_right (by simp), ite_eq_left ⟨rfl, (rows _).2.move g 1 1⟩]
  · obtain ⟨sk, made, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨C, -, made⟩ := Option.bind_eq_some_iff.1 made
    exact straight_encodeSecret.length ⟨sk, (makeKey_spec made).1⟩

/-! ## Encapsulation and decapsulation -/

theorem nonempty_validKey : Nonempty ValidKey := by
  obtain ⟨H, -, h⟩ := Law.exists_not_of_pr_lt_one _ ((pr_not_agrees (length_binary (i := 0)) 1 0).trans_lt
    ((div_lt_one (by positivity)).2 (one_lt_pow₀ one_lt_two (by omega))))
  obtain ⟨sk, made, -⟩ := not_not.1 h
  obtain ⟨C, -, made⟩ := Option.bind_eq_some_iff.1 made
  exact ⟨sk.pk, (makeKey_spec made).1.pk⟩

/-- The key that a string encodes, or else any valid key. -/
def keyIn (x : List Bool) : ValidKey := ⟨(decodeKey x).getD nonempty_validKey.some.1, by
  cases h : decodeKey x
  exacts [nonempty_validKey.some.2, (decodeKey_eq_some.1 h).1]⟩

/-- Decode a key and hash it, and go on. -/
theorem withKey {X β : Type} [Bits β] {Γ : Access X} {S} {f : X → List Bool} {v : X → β} {t : ℕ}
    (mode : Γ.mode = .classical)
    (hf : Writes Γ S f a 0) (ha : a ≤ 2 ^ 30)
    (hv : ∀ S', S ⊆ S' → Computes Γ S' (fun x => (keyIn (f x), (decodeKey (f x)).isSome)) 0 →
      Writes Γ S' (fun x => longId (Γ.hash x) (keyIn (f x)).1) 512 0 → Computes Γ S' v t) :
    Computes Γ S v (t + (2 ^ 56 + 2 ^ 44)) := by
  obtain ⟨u, hu, eq⟩ := hf
  have decoded := (hu.straight (straight_decodeKey a ha)).congr fun x => congrArg decodeKey (eq x)
  have key : Computes Γ S (fun x => (keyIn (f x), (decodeKey (f x)).isSome)) _ := decoded.share fun _ _ decoded =>
    ((decoded.straight (straight_getD nonempty_validKey.some.1)).bind (t := 0) (v := fun x => keyIn (f x))
      (.stored fun _ ⟨j, eq⟩ => .inr ⟨j, eq⟩)).pair (decoded.free Option.isSome)
  exact (key.share fun S₁ sub₁ key => (((key.free (·.1)).string straight_encodeKey).share fun S₂ sub₂ encoded =>
    (Asks.self.longId encoded (by omega)).share fun S₃ sub₃ =>
      hv S₃ (sub₁.trans (sub₂.trans sub₃)) (key.weaken (sub₂.trans sub₃)))).mono (by add_up [len_publicKey])

theorem fast_encaps : Fast (fun p => p.1.length = 8 * 26764026) (fun p => p.1 ++ encodeMessage p.2)
    fun H (p : List Bool × Message) => (encapsWith H p.1 p.2).map fun r => r.1 ++ r.2 := by
  obtain ⟨a, ha⟩ : ∃ a, 8 * 26764026 = a := ⟨_, rfl⟩
  have input := (Computes.stored (Γ := ⟨.classical, Prod.fst, Set.range fun k : Empty => k.elim⟩)
    (v := (Prod.snd : Hash × (Fin (a + 528) → Bool) → _)) le_rfl)
  have message := input.straight (((Straight.free fun v : Fin (a + 528) → Bool => v).ofFn.drop a).symbols κ) rfl
  refine .of_computes (b := 8 * 10248940 + 512) (v := fun p : Hash × (Fin (a + 528) → Bool) => optionBits _
    ((encapsWith p.1 ((List.ofFn p.2).take a) fun j => symbolAt (padded ((List.ofFn p.2).drop a)) j).map
      fun r => r.1 ++ r.2))
    ((message.share fun S₁ sub₁ hK => withKey rfl ((input.ofFn.take a).weaken sub₁) (by omega) fun S₂ sub₂ key id =>
      withEncryption rfl (key.free (·.1)) (hK.weaken sub₂) id fun S₃ sub₃ ok ct hok hct shared eq =>
      (((hct.append shared).unless_aborted (((key.free (·.2)).weaken sub₃).and hok) _).congr fun p =>
        congrArg _ ?_).mono
        (by omega)).mono (by add_up)) (by omega) ?_ fun H p y h => ?_
  · have := eq p
    dsimp only [keyIn, encapsWith] at this ⊢
    generalize decodeKey _ = decoded at this ⊢
    rcases decoded with _ | pk
    · rfl
    · simp only [Option.getD_some] at this
      simp only [Option.bind_eq_bind, Option.bind_some, Option.getD_some, this]
      cases ok p <;> simp only [Option.isSome_some, Bool.true_and, Bool.false_eq_true, ite_true, ite_false,
        Option.bind_none,
        Option.bind_some, Option.map_none, Option.pure_def, Option.map_some]
  · rintro H ⟨pk, K⟩ (length : pk.length = _)
    rw [ha] at length
    simp only [← first_eq_ofFn, first_padded (x := pk ++ encodeMessage K) (a := a + 528)
      (by simp [length, length_encodeMessage]),
      List.take_left' length, List.drop_left' length]
    simp [encodeMessage, symbolAt_encode]
  · obtain ⟨r, made, rfl⟩ := Option.map_eq_some_iff.1 h
    have := sizes.2 _ _ _ r.1 r.2 made
    rw [List.length_append]; omega

theorem fast_decaps : Fast (fun p => p.1.Valid ∧ p.2.length = 8 * 10248940) (fun p => p.1.encode ++ p.2)
    fun H (p : SecretKey × List Bool) => decaps H p.1 p.2 := by
  obtain ⟨a, b, c, ha, hb, hc⟩ : ∃ a b c, 8 * 26764026 = a ∧ 8 * 33590694 = b ∧ 8 * 10248940 = c :=
    ⟨_, _, _, rfl, rfl, rfl⟩
  have input := (Computes.stored (Γ := ⟨.classical, Prod.fst, Set.range fun k : Empty => k.elim⟩)
    (v := (Prod.snd : Hash × (Fin (b + c) → Bool) → _)) le_rfl)
  have isometry : Straight (fun v : Fin (b + c) → Bool => readIsometry (padded (((List.ofFn v).take b).drop a))) _ :=
    .ofRows <| .ofCoords <| (((((Straight.free fun v : Fin (b + c) → Bool => v).ofFn.take b).drop a).symbols
      (dim Block * dim Block)).then_free fun σ i j => σ (finProdFinEquiv (i, j))).congr (by simp [add_comm])
  refine .of_computes (v := fun p : Hash × (Fin (b + c) → Bool) => optionBits 512 (decaps p.1
    ⟨(keyIn (((List.ofFn p.2).take b).take a)).1, readIsometry (padded (((List.ofFn p.2).take b).drop a))⟩
    ((List.ofFn p.2).drop b)))
    (((input.straight isometry rfl).share fun S₁ sub₁ map =>
      withKey rfl (((input.ofFn.take b).take a).weaken sub₁) (by omega) fun S₂ sub₂ key id =>
      computes_decaps rfl (key.free (·.1)) (map.weaken sub₂) id
        (((input.ofFn.drop b).weaken (sub₁.trans sub₂)).cast (by omega) le_rfl)).mono (by add_up))
    (by omega) (fun H ⟨sk, ct⟩ ⟨valid, length⟩ => ?_) fun H p y h => ?_
  · have secret := (straight_encodeSecret.length ⟨sk, valid⟩).trans hb
    have key := (PublicKey.length_encode valid.pk).trans ha
    simp only [← first_eq_ofFn, first_padded (x := sk.encode ++ ct) (a := b + c)
      (by rw [List.length_append, secret, length, hc]),
      List.take_left' secret, List.drop_left' secret]
    simp only [sk.encode_eq, List.take_left' key, List.drop_left' key, keyIn, decodeKey_encode valid.pk,
      Option.getD_some,
      readIsometry_encode]
  · obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨K, -, h⟩ := Option.bind_eq_some_iff.1 h
    rw [← Option.some.inj (Option.ite_none_right_eq_some.1 h).2, sharedKey, length_first]

theorem efficiency : Efficiency := ⟨fast_keyGen, fast_encaps, fast_decaps⟩

end EKEM
