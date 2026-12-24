import AnyHardCode.Advice.Corollaries
import AnyHardCode.Basic.Circuits
import AnyHardCode.Examples
import AnyHardCode.Examples.HardCode
import Shared.Complexity.PolyTime.Calculus.MoreLists

/-! # The definitions for the results with advice mean what they should -/

noncomputable section
namespace AnyHardCode.Examples
open Complexity Cryptography Equiv Filter Shared

/-- The alternating and symmetric groups, which exceed Maróti's bound for large `m`, fall under the first case. -/
theorem productType_of_alternatingGroup_le {m : ℕ} {P : Subgroup (Perm (Fin m))} (le : alternatingGroup (Fin m) ≤ P) :
    ProductType P := by
  let e : Fin m ≃ (Fin 1 → Set.powersetCard (Fin m) 1) := Set.powersetCard.ofSingleton.trans (funUnique _ _).symm
  have acts (g : Perm (Fin m)) (x : Fin m) (i j : Fin 1) : e (g x) j = g • e x i :=
    (Set.powersetCard.mulActionHom_singleton (Perm (Fin m)) (Fin m)).map_smul g x
  exact ⟨m, 1, 1, e, fun g _ => ⟨1, fun _ => g, fun x i => acts g x i _⟩,
    fun τ even => ⟨τ 0, le (even 0), fun x i => Subsingleton.elim 0 i ▸ acts _ x 0 0⟩⟩

/-! ## A protocol string does not hide the transcript -/

/-- An eavesdropper of polynomial size computes from the messages whatever a machine computes in polynomial time. -/
theorem exists_eve {f : List Word → Bool} (fast : PTime enc f) : ∃ size, PolyBounded size ∧
    ∀ b, ∀ S ≥ size b, ∃ E : Eve, E.HasSize S ∧ ∀ t, codeLength t ≤ b → E t = .pure (if f t then 1 else 0) := by
  obtain ⟨size, m, small, -, circuits⟩ := PTime.exists_codeCircuit (e := enc)
    (f := fun (b : ℕ) (t : {t : List Word // codeLength t ≤ b}) => f t.1) (fast.pull _ PTime.var)
    ⟨_, PTime.self.pbound, fun b t => (codeLength_eq t.1).ge.trans t.2⟩
  refine ⟨size, polyBounded_of_pbound small, fun b S large => ?_⟩
  obtain ⟨C, circuit, computes⟩ := circuits b 1
  have first : HasRandomCirc (fun w => .pure (C w 0)) S := ⟨0, S.zero_le, fun p => C p.1 0,
    ((IsProj.apply 0).comp_circ (circuit.comp_proj IsProj.id.fst)).mono large, fun w => (law_const (C w 0)).symm⟩
  refine ⟨_, ⟨m b, _, first, fun _ => rfl⟩, fun t short => congrArg Law.pure ((congrFun (computes ⟨t, short⟩) 0).trans ?_)⟩
  cases f t <;> rfl

/-- So announcing the key is not an auxiliary-input key agreement. One small eavesdropper skips any string and reads the key. -/
theorem announce_not_secure : ∃ c : ℕ, ∀ᶠ ℓ : ℕ in atTop, ∃ E : Eve, E.HasSize (ℓ ^ c) ∧
    ∀ z : Word, z.length = ℓ → ¬SecureAgainst (fun _ => announce) (ℓ ^ c) z E := by
  obtain ⟨size, polynomial, eves⟩ := exists_eve (f := fun t => t.tail = [[true]]) (by ptime)
  obtain ⟨c, small⟩ := polyBounded_iff_eventually.1 (show PolyBounded fun ℓ => size (4 * ℓ + 9) + 3 by fun_prop)
  refine ⟨c, small.mono fun ℓ small => ?_⟩
  obtain ⟨E, circuit, reads⟩ := eves (4 * ℓ + 9) (ℓ ^ c) (by omega)
  refine ⟨E, circuit, fun z length ⟨_, secure⟩ => ?_⟩
  have short (b : Bool) : codeLength [z, [b]] ≤ 4 * ℓ + 9 := by
    have key : (enc [[b]]).size ≤ 7 := by cases b <;> decide
    grw [codeLength_eq, size_enc_cons, key, size_enc_list_le (l := z) (k := 3) fun b _ => by cases b <;> decide]
    omega
  have wins : Eve.advantage (fun t => E (z :: t)) announce = 1 - 1 / 2 := by
    simp only [Eve.advantage, announce_transcript]
    simp [announce, reads _ (short _), Law.pr]
  grw [wins, ← le_of_add_le_right small] at secure
  norm_num at secure

/-! ## An eavesdropper who is chosen after a string knows it -/

/-- A fixed string in front of the messages can be wired into her circuit at no cost. -/
theorem exists_wired {E : Eve} {S : ℕ} (size : E.HasSize S) (z : Word) :
    ∃ E' : Eve, E'.HasSize S ∧ ∀ t, E' t = E (z :: t) := by
  obtain ⟨m, C, ⟨r, few, D, circuit, coins⟩, reads⟩ := size
  let u : Word := true :: encode z
  let wire (v : Str m) : Str m := fun i => if i.val < u.length then firstBits m u i else v ⟨i - u.length, by omega⟩
  have free : IsProj wire := .pi fun i => .ite _ (.const _) (.apply _)
  have shift (w : Word) : wire (firstBits m w) = firstBits m (u ++ w) := by
    funext i
    by_cases h : i.val < u.length
    · simp [wire, firstBits, h, List.getElem?_append_left h]
    · simp [wire, firstBits, h, List.getElem?_append_right (not_lt.1 h)]
  refine ⟨fun t => C (wire (firstBits m (encode t))), ⟨m, fun v => C (wire v), ⟨r, few, fun p => D (wire p.1, p.2),
    circuit.comp_proj ((free.comp IsProj.id.fst).prodMk IsProj.id.snd), fun _ => coins _⟩, fun _ => rfl⟩, fun t => ?_⟩
  exact (congrArg C (shift _)).trans (reads (z :: t)).symm

/-- So in Corollary 11.3 it makes no difference whether she is shown the advice. -/
theorem secureAgainst_iff {P : Word → BitAgreement} {S : ℕ} {z : Word} : (∀ E : Eve, E.HasSize S → SecureAgainst P S z E) ↔
    (P z).error ≤ 1 / S ∧ ∀ E : Eve, E.HasSize S → E.advantage (P z) ≤ 1 / S := by
  refine ⟨Advice.secure_of_secureAgainst, fun ⟨error, secure⟩ E size => ⟨error, ?_⟩⟩
  obtain ⟨E', size, wired⟩ := exists_wired size z
  simpa only [funext wired] using secure E' size

/-! ## A long message is secure for a dull reason -/

/-- A 1 is written as one true bit and a 0 as two false bits, so that both take four places on the tape. -/
def spell (c : List F2) : Word := c.flatMap fun b => if b = 1 then [true] else [false, false]

theorem count_spell (c : List F2) : ((spell c).count true : F2) = c.sum := by
  induction c with
  | nil => rfl
  | cons b c ih =>
    rw [spell, List.flatMap_cons, List.count_append, Nat.cast_add, ← spell, ih, List.sum_cons]
    obtain rfl | rfl := F2.eq_zero_or_one b <;> rfl

theorem encode_spell (b : F2) (c : List F2) :
    encode (spell (b :: c)) = [true, decide (b = 1), decide (b = 0), false] ++ encode (spell c) := by
  obtain rfl | rfl := F2.eq_zero_or_one b <;> rfl

/-- Each place depends on one coin. -/
theorem getElem?_spell {l k : List F2} (length : l.length = k.length) (u : Word) (j : ℕ) (same : l[j / 4]? = k[j / 4]?) :
    (encode (spell l) ++ u)[j]? = (encode (spell k) ++ u)[j]? := by
  induction l generalizing k j with
  | nil => rw [List.length_eq_zero_iff.1 length.symm]
  | cons b l ih =>
    obtain _ | ⟨a, k⟩ := k
    · simp at length
    rw [encode_spell, encode_spell, List.append_assoc, List.append_assoc]
    by_cases first : j < 4
    · obtain rfl : b = a := by simpa [Nat.div_eq_of_lt first] using same
      rw [List.getElem?_append_left first, List.getElem?_append_left first]
    · obtain ⟨j, rfl⟩ : ∃ i, j = i + 4 := ⟨j - 4, by omega⟩
      exact ih (by simpa using length) j (by simpa using same)

/-- Alice tosses as many coins as the string is long and announces them all. The key is their sum. -/
def parity (z : Word) : BitAgreement where
  secretA := law fun c : Str z.length => spell (List.ofFn c)
  secretB := .pure []
  messages := 1
  sayA a _ := a
  sayB _ _ := []
  keyA a _ := a.count true
  keyB _ t := (t.headD []).count true

theorem parity_transcript (z a b : Word) : (parity z).transcript a b = [a] := rfl

theorem parity_isUniform : IsUniform parity where
  secretA := ⟨List.length, fun z c => spell (List.ofFn c), PTime.self.length.polyTime,
    efficient_iff.2 (by unfold spell; ptime), fun _ => rfl⟩
  secretB := samplable_iff.2 (PSample.pure (.const []))
  messages := (PTime.const 1).polyTime
  sayA := efficient_iff.2 PTime.var.fst
  sayB := efficient_iff.2 (PTime.const [])
  keyA := efficient_iff.2 (.natCast (by ptime) (by ptime) (.count (.const true) PTime.var.fst))
  keyB := efficient_iff.2 (.natCast (by ptime) (by ptime) (.count (.const true) (PTime.var.snd.headD (.const []))))
  short := ⟨3, fun z a ha b _ => by
    obtain ⟨c, rfl⟩ := mem_support_law.1 ha
    have places (c : List F2) : (encode (spell c)).length = 4 * c.length + 1 := by
      induction c with
      | nil => rfl
      | cons b c ih => simp [encode_spell, ih]; omega
    have : z.length ≤ codeLength z := codeLength_eq z ▸ (length_lt_size_enc z).le
    have bits : codeLength [spell (List.ofFn c)] = 4 * z.length + 3 :=
      (show _ = (true :: (encode (spell (List.ofFn c)) ++ [false])).length from rfl).trans (by simp [places])
    rw [parity_transcript, bits]
    exact_mod_cast by nlinarith [codeLength_pos z, sq_nonneg (codeLength z)]⟩

/-- A circuit that is too small to read every coin learns nothing of the key. So security against size `S` says
something only when `S` exceeds the work of the parties. -/
theorem parity_secure {z : Word} {S : ℕ} (long : 2 * S + 1 < z.length) :
    (parity z).error = 0 ∧ ∀ E : Eve, E.HasSize S → E.advantage (parity z) = 0 := by
  classical
  refine ⟨by simp only [Protocol.error, parity_transcript]; simp [parity, Law.pr], ?_⟩
  rintro E ⟨m, C, ⟨r, -, D, circuit, coins⟩, reads⟩
  obtain ⟨places, few, depends⟩ := reads_few_bits circuit
  obtain ⟨i, small, unread⟩ := Finset.exists_mem_notMem_of_card_lt_card (t := Finset.range z.length)
    (s := places.toLeft.image fun j => (j.1.val - 1) / 4)
    (by grw [Finset.card_image_le, Finset.card_toLeft_le, few]; simpa using long)
  lift i to Fin z.length using Finset.mem_range.1 small
  -- Flipping the coin `i` flips the key, and she does not notice.
  have blind (c : Str z.length) : E [spell (List.ofFn (c + Pi.single i 1))] = E [spell (List.ofFn c)] := by
    rw [reads, reads, coins, coins]
    refine law_congr fun ρ => depends _ _ ?_
    rintro (⟨⟨_ | j, _⟩, _⟩ | _) read
    · rfl
    · have other : j / 4 ≠ i := fun h => unread (Finset.mem_image.2 ⟨_, Finset.mem_toLeft.2 read, h⟩)
      have := getElem?_spell (l := List.ofFn (c + Pi.single i 1)) (k := List.ofFn c) (by simp) [false] j <| by
        simp only [List.getElem?_ofFn]
        split_ifs with h
        · rw [Pi.add_apply, Pi.single_eq_of_ne (Fin.ne_of_val_ne (j := i) other), add_zero]
        · rfl
      exact congrArg (fun o : Option Bool => if o.getD false then (1 : F2) else 0) this
    · rfl
  let right (c : Str z.length) := (E [spell (List.ofFn c)]).pr (· = ∑ k, c k)
  have flip (c : Str z.length) : right (c + Pi.single i 1) + right c = 1 := by
    have wrong (a b : F2) : a = b + 1 ↔ ¬a = b := by revert a b; decide
    simp [right, blind, Finset.sum_add_distrib, wrong, Law.pr_not]
  have half : (unif _).ex right + (unif _).ex right = 1 := by
    nth_rw 1 [← ex_unif_comp (law_add_right (Pi.single i 1)) right]
    simp [← Law.ex_add, flip]
  have : E.advantage (parity z) = (unif _).ex right - 1 / 2 := by
    simp only [Eve.advantage, parity_transcript]
    simp [parity, right, count_spell, List.sum_ofFn]
  linarith

end AnyHardCode.Examples
