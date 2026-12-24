import CircuitMinimization.Sums.Garbling
import CircuitMinimization.Sums.LocalSums.Message
import CircuitMinimization.Sums.LocalSums.ReadAll

/-! # The cost of a stage

The cost of the inner local sum is multiplied by the number of copies. Everything else is polynomial in a bound y on the shares and the
tables, and is merely added. -/

noncomputable section
set_option synthInstance.maxSize 2048
namespace CircuitMinimization.Sums.Stage
open Pke Finset
open Pke.Kdm (Str)
open CircuitMinimization.Sums.Garbling

variable {C : Cipher} {D : Type} [Fintype D] {positions cellLength sums y cost n b w : ℕ} {H : Shares C D positions cellLength sums y}
  (S : LocalSum C H.Θ cost n b w)

/-- All lengths and index sets, apart from the cost of S, are at most y. -/
structure Bounded : Prop where
  large : 24 ≤ y
  keys : C.lam ≤ y
  copies : Fintype.card H.I ≤ y
  tables : Fintype.card S.Q ≤ y
  addresses : Fintype.card S.Address ≤ y
  address : len S.Address ≤ y
  cell : len H.Cell ≤ y
  word : len S.Word ≤ y

variable {S} {ι : Type} [Fintype ι] {φ : (H.X → F2) → ι → F2} {g : ℕ}

theorem circ_address (h : Bounded S) : HasCirc (address (S := S)) (Fintype.card H.I * cost + y ^ 5) := by
  obtain ⟨large, _, _, _, _, _, _, _⟩ := h
  have old : HasCirc (fun (x : Hidden S → F2) i => S.address (copy x i)) (Fintype.card H.I * cost) :=
    .pi_const fun i => S.address_circuit.comp_proj (f := fun (x : Hidden S → F2) a => x (.inr (i, a))) (by fun_prop)
  have places : IsProj fun (x : Hidden S → F2) (q : H.I × S.Q) (p : S.Address) => hiddenPlace x (q, p) := by
    refine .pi fun q => .pi fun p j => ?_
    simp only [hiddenPlace, bit_bitsEquiv_symm]
    exact (show IsProj fun x : Hidden S → F2 => x (.inl (.inr ((q, p), j))) by fun_prop) ()
  have flat := wires fun (p : (Hidden S → F2) × (H.I → S.Q → S.Address)) (q : H.I × S.Q) => p.2 q.1 q.2
  have new := (wires fun (p : (H.I × S.Q → S.Address) × (H.I × S.Q → H.Cell)) q => (p.1 q, p.2 q)).comp
    (flat.prodMk (circ_lookups (wires _ (places.comp IsProj.id.fst)) flat))
  exact (old.share (new.mono (t := y ^ 5) (by count_bits; monomial_bound large))).congr fun _ => rfl

theorem circ_decode (h : Bounded S) (G : Garbling C φ (.of (Message S)) g) :
    HasCirc (decoder G) (g + y + Fintype.card H.I * (2 * cost + y ^ 4)) := by
  obtain ⟨large, _, _, _, _, _, _, _⟩ := h
  have hU := H.few_weights
  have receiving : HasCirc (receive G) (g + y) := by
    have x := wires fun (p : Input G) (a : H.X) => p.2.1 (.inl (.inl a))
    have labels := H.circuit.comp (wires fun p : Input G => (p.1.1, fun a => p.2.1 (.inl (.inl a)), fun i => p.2.1 (.inr (i, S.out))))
    have whole := G.circuit.comp (x.prodMk (labels.prodMk (wires fun p : Input G => p.1.2.2)))
    exact (whole.mono (t := g + y) (by omega)).congr fun _ => rfl
  have words : HasCirc (fun (p : ((H.X → F2) × (S.Q → S.Address → S.Word) × (S.Q → H.U → S.Word)) × (S.Q → S.Address)) q =>
      p.1.2.1 q (p.2 q) + weighted p.1.1 (p.1.2.2 q)) (y ^ 4) := by
    have weights := H.weight_circuit.comp (wires fun p : (H.X → F2) × (H.U → S.Word) × (S.Address → S.Word) × S.Address => p.1)
    have old := (wires fun p : (H.X → F2) × (H.U → S.Word) × (S.Address → S.Word) × S.Address => p.2.2.1).lookup (wires fun p => p.2.2.2)
    have one := old.add (HasCirc.sum univ fun (u : H.U) _ => circ_when ((IsProj.apply u).comp_circ weights)
      (wires fun p : (H.X → F2) × (H.U → S.Word) × (S.Address → S.Word) × S.Address => p.2.1 u))
    refine (HasCirc.pi_const fun q : S.Q => one.comp
      (wires fun p : ((H.X → F2) × (S.Q → S.Address → S.Word) × (S.Q → H.U → S.Word)) × (S.Q → S.Address) =>
        (p.1.1, p.1.2.2 q, p.1.2.1 q, p.2 q))).mono ?_
    count_bits
    monomial_bound large
  have copies : HasCirc (fun (p : Input G × Message S) i => decodeCopy G p.1 p.2.2 i) (Fintype.card H.I * (2 * cost + y ^ 4)) := by
    refine .pi_const fun i => ?_
    have x := wires fun (p : Input G × Message S) a => p.1.2.1 (.inr (i, a))
    have rest := wires fun p : Input G × Message S =>
      (fun a => p.1.2.1 (.inl (.inl a)), fun q a => p.2.2 ((i, q), a), fun q => p.1.2.2 (i, q))
    have whole := S.circuit.comp ((wires fun p : Input G × Message S => p.1.1.2.1 i).prodMk
      (x.prodMk (words.comp (rest.prodMk (S.address_circuit.comp x)))))
    exact whole.mono (by omega)
  have decoding := (IsProj.id.fst.sumElim IsProj.id.snd).comp_circ ((wires fun p : Input G × Message S => p.2.1).prodMk
    ((wires fun (Λ : H.I → S.X → C.Key) (a : H.I × S.X) => Λ a.1 a.2).comp copies))
  exact ((receiving.share decoding).mono (by omega)).congr fun _ => rfl

theorem of_garbling (h : Bounded S) (G : Garbling C (tests H) (.of (Message S)) g) :
    Nonempty (LocalSum C D (2 * (sums * cost) + g + y ^ 6) (sums * n) (b + cellLength) (y * w)) := by
  have ⟨large, _, hI, _, _, _, _, _⟩ := h
  have hX := H.few_bits
  choose c spans using message_in_span H (S := S)
  have copies : Fintype.card H.I * cost ≤ sums * cost := Nat.mul_le_mul_right _ H.few_sums
  have added : y + y ^ 5 + Fintype.card H.I * y ^ 4 + Fintype.card (Own S) ≤ y ^ 6 := by count_bits; monomial_bound large
  refine ⟨{ X := Hidden S, Q := H.I × S.Q, Pub := .of (H.Pub × (H.I → S.Pub) × G.Ct), Address := .of (S.Address × H.Cell),
            Word := .of (H.U → S.Word), Ω := .of ((Secrets S × G.Ω) × H.Ω),
            pub := fun ω => (H.pub ω.2, fun i => S.pub (ω.1.1.1.2 i), G.garble ω.1.2 (H.labels ω.2, c ω.1.1)),
            index := fun ω q p => H.index ω.2 (source ω.1.1 (q, p.1) p.2),
            word := fun ω q p β => newWord ω.1.1 (q, p.1) p.2 (H.share ω.2 (source ω.1.1 (q, p.1) p.2) β),
            labels := fun ω => labels ω.1.1, out := .inl (.inl H.out), address := address,
            dec := decoder G, planted := fun β => (planted G c spans β).weaken (by omega),
            few_tables := (Fintype.card_prod ..).trans_le (Nat.mul_le_mul H.few_sums S.few_tables),
            short_addresses := len_prod.trans_le (Nat.add_le_add S.short_addresses H.short_cells),
            short_words := len_fun.trans_le (Nat.mul_le_mul H.few_weights S.short_words), short := ?_, few_bits := ?_,
            address_circuit := (circ_address h).mono (by omega),
            circuit := (circ_decode h G).mono (by rw [mul_add, mul_left_comm]; omega) }⟩
  · show len (H.Pub × (H.I → S.Pub) × G.Ct) ≤ _
    rw [len_prod, len_prod, len_fun]
    have := Nat.mul_le_mul_left (Fintype.card H.I) S.short
    have := H.short
    have := G.short
    omega
  · have split : Fintype.card (Hidden S) = Fintype.card (Own S) + Fintype.card H.I * Fintype.card S.X := by count_bits
    have := Nat.mul_le_mul_left (Fintype.card H.I) S.few_bits
    omega

end Stage

open Pke CircuitMinimization.Sums.Garbling

/-- **One stage.** Shares and a local sum over their positions give a local sum. The words stay as short as keys. -/
theorem stage : ∃ c, ∀ {C : Cipher} {D : Type} [Fintype D] {positions cellLength sums y cost n b : ℕ}
    (H : Shares C D positions cellLength sums y), LocalSum C H.Θ cost n b (C.lam + 1) → C.t < y → positions ≤ y → sums ≤ y → n ≤ y →
    2 ^ (b + cellLength) ≤ y → Nonempty (LocalSum C D (4 * (sums * cost) + y ^ c) (sums * n) (b + cellLength) (C.lam + 1)) := by
  obtain ⟨c, garble⟩ := garbling
  refine ⟨6 * c + 12 + 3, fun {C D _ positions cellLength sums y cost n b} H S ht' hp he hn hab => ?_⟩
  have ht := ht'.le
  have hlam := C.lam_le.trans ht
  have large := C.long_keys.trans hlam
  have ha : 2 ^ cellLength ≤ y := (Nat.pow_le_pow_right two_pos (by omega)).trans hab
  have hb : 2 ^ b ≤ y := (Nat.pow_le_pow_right two_pos (by omega)).trans hab
  have bounded : Stage.Bounded S := ⟨large, hlam, H.few_sums.trans he, S.few_tables.trans hn, S.card_address.trans hb,
    S.short_addresses.trans (Nat.lt_two_pow_self.le.trans hb), H.short_cells.trans (Nat.lt_two_pow_self.le.trans ha),
    S.short_words.trans (C.lam_le.trans_lt ht')⟩
  have ⟨_, _, _, _, _, _, _, _⟩ := bounded
  have hX := H.few_bits
  obtain ⟨small, few⟩ := Stage.circ_tests H large hp ha
  obtain ⟨G⟩ := garble C (Stage.tests H) (.of (Stage.Message S)) small (by monomial_bound large) few
    (show len (Stage.Message S) ≤ _ by count_bits; monomial_bound large) (by monomial_bound large)
  obtain ⟨long⟩ := Stage.of_garbling bounded G
  obtain ⟨short⟩ := long.shorten (y := y ^ 2) (by monomial_bound large) (hab.trans (by monomial_bound large))
    ((Nat.mul_le_mul_left y (C.lam_le.trans_lt ht')).trans (sq y).ge) (by monomial_bound large)
  refine ⟨short.loosen ?_ le_rfl le_rfl le_rfl⟩
  have up {k : ℕ} (h : k ≤ 6 * c + 12) : y ^ k ≤ y ^ (6 * c + 12) := Nat.pow_le_pow_right (by omega) h
  have eight : 8 * y ^ (6 * c + 12) ≤ y ^ (6 * c + 12 + 3) := le_pow_add 3 (by omega) le_rfl
  rw [← pow_mul, ← pow_mul]
  have := up (k := 6 * c) (by omega)
  have := up (k := 6) (by omega)
  have := up (k := 2 * 6) (by omega)
  omega

end CircuitMinimization.Sums
