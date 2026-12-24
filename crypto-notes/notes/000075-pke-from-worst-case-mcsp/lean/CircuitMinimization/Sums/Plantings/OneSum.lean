import CircuitMinimization.Sums.Plantings.Basic

/-! # A local sum and a lock plant a sum

The reduction cannot write the tables of a local sum, because each word depends on a bit that it does not know. So it puts the two
possible values of each word into a lock for that bit. It then garbles, under the labels of the local sum, the function that picks from
each table the lock at the hidden address. The decoder opens one lock for each table, and so it makes few queries.

The words that are read become part of the witness, since the decoder needs them before it can open the garbling. The locks
therefore carry the labels of a word, and not the word itself. -/

noncomputable section
set_option synthInstance.maxSize 4096
namespace CircuitMinimization.Sums
open Pke Finset
open Pke.Kdm (Str)

variable {C : Cipher} {G Z : Str} {D : Type} [Fintype D] {O : G → F2} {β : Z → D → F2} {cost tables a w cost' q n : ℕ}
  (S : LocalSum C D cost tables a w) (L : Lock C O β (.of (Idx S.Word → C.Key)) cost' q)

namespace OneSum

open scoped Classical

local instance : Fintype S.Address := Fintype.ofFinite _

/-- What is garbled: new labels for the hidden bits of the local sum, and one lock from each table. -/
abbrev Message : Str := .of ((S.X → C.Key) × (S.Q → L.format.Ct))

/-- The message is a linear combination of the hidden bits and the indicators of the addresses. -/
def features (x : S.X → F2) : S.X ⊕ S.Q × S.Address → F2 := Sum.elim x fun i => if S.address x i.1 = i.2 then 1 else 0

def coefficients (Y : S.X → C.Key) (T : S.Q × S.Address → L.format.Ct) : S.X ⊕ S.Q × S.Address → Message S L :=
  Sum.elim (fun i => (fun i' => if i' = i then Y i else 0, 0)) fun i => (0, fun k => if k = i.1 then T i else 0)

theorem isShift_coefficients (Y : S.X → C.Key) : IsShift (coefficients S L Y) := by
  unfold coefficients
  fun_prop

theorem combination (Y : S.X → C.Key) (T : S.Q × S.Address → L.format.Ct) (x : S.X → F2) :
    ∑ i, when (features S x i) (coefficients S L Y T i) = (fun i => when (x i) (Y i), fun k => T (k, S.address x k)) := by
  refine Prod.ext (funext fun i => ?_) (funext fun k => ?_)
  · rw [Prod.fst_sum, Finset.sum_apply, Fintype.sum_eq_single (.inl i)]
    · unfold when; split_ifs <;> simp_all [features, coefficients]
    · rintro (j | j) other <;> unfold when <;> split_ifs <;> simp_all [coefficients, eq_comm (a := i)]
  · rw [Prod.snd_sum, Finset.sum_apply, Fintype.sum_eq_single (.inr (k, S.address x k))]
    · simp [features, coefficients]
    · rintro (i | ⟨k', p⟩) other <;> unfold when <;> split_ifs <;> aesop (add simp [features, coefficients])

/-- The bits of the witness: those of the local sum, the words that are read, and those of the locks that are opened. -/
abbrev NewBit : Type := S.X ⊕ S.Q × Idx S.Word ⊕ S.Q × L.format.X

variable (Γ : Garbling C (features S) (Message S L) n)

/-- What the decoder reads: a ciphertext, a witness, and the answers of the oracle. -/
abbrev Input : Type := (S.Pub × Γ.Ct) × ((NewBit S L → F2) × (S.Q × L.format.Q → G)) × (S.Q × L.format.Q → F2)

/-- The decoder of the local sum yields the labels that open the garbling. -/
def message (v : Input S L Γ) : Message S L :=
  let x i := v.2.1.1 (.inl i)
  Γ.eval (x, S.dec (v.1.1, x, strings S.Word fun i => v.2.1.1 (.inr (.inl i))), v.1.2)

/-- The locks inside are opened next. -/
def opened (v : Input S L Γ × Message S L) (k : S.Q) : (Idx S.Word → C.Key) × L.format.Selection :=
  L.format.dec (v.2.2 k, (fun i => v.1.2.1.1 (.inr (.inr (k, i))), fun r => v.1.2.1.2 (k, r)), fun r => v.1.2.2 (k, r))

abbrev format : Format C G (.of (V 0)) where
  Ct := .of (S.Pub × Γ.Ct)
  X := NewBit S L
  Q := S.Q × L.format.Q
  dec v :=
    let Λ := opened S L Γ (v, message S L Γ v)
    (0, Sum.elim (message S L Γ v).1 (Sum.elim (fun i => (Λ i.1).1 i.2) fun i => (Λ i.1).2.1 i.2), fun i => (Λ i.1).2.2 i.2)

theorem circuit : HasCirc (format S L Γ).dec (cost + n + Fintype.card S.Q * cost') := by
  have labels : HasCirc (fun v : Input S L Γ =>
      S.dec (v.1.1, fun i => v.2.1.1 (.inl i), strings S.Word fun i => v.2.1.1 (.inr (.inl i)))) cost :=
    S.circuit.comp_proj (.prodMk (by fun_prop) (.prodMk (by fun_prop) ((isProj_strings S.Word).comp (by fun_prop))))
  have first : HasCirc (message S L Γ) (cost + n) :=
    labels.share (g := fun s : Input S L Γ × (S.X → C.Key) => Γ.eval (fun i => s.1.2.1.1 (.inl i), s.2, s.1.1.2))
      (Γ.circuit.comp_proj (by fun_prop))
  have second : HasCirc (opened S L Γ) (Fintype.card S.Q * cost') := .pi_const fun k => L.small.circuit.comp_proj (by fun_prop)
  have last : IsProj fun s : (Input S L Γ × Message S L) × (S.Q → (Idx S.Word → C.Key) × L.format.Selection) =>
      ((0 : V 0), Sum.elim s.1.2.1 (Sum.elim (fun i : S.Q × Idx S.Word => (s.2 i.1).1 i.2)
        fun i : S.Q × L.format.X => (s.2 i.1).2.1 i.2), fun i : S.Q × L.format.Q => (s.2 i.1).2.2 i.2) := by fun_prop
  exact first.share (second.share (last.hasCirc (s := 0)))

/-- The simulator, given the planted instances (o ξ, x ξ) that the tables look like. -/
def simulator (z : Z) (Ξ : Coins) (o : Ξ → S.Pub × (S.Q → S.Address → S.Word)) (x : Ξ → S.X → F2) :
    (format S L Γ).Simulator O where
  Ξ := .of (Ξ × Γ.Ξ × (S.Q × S.Address → (L.simulator z).Ξ))
  witness ξ :=
    let p := S.address (x ξ.1)
    let w k := (L.simulator z).witness (ξ.2.2 (k, p k))
    (Sum.elim (x ξ.1) (Sum.elim (fun i => bit i.2 ((o ξ.1).2 i.1 (p i.1))) fun i => (w i.1).1 i.2), fun i => (w i.1).2 i.2)
  write ξ Λ _ :=
    let p := S.address (x ξ.1)
    ((o ξ.1).1, Γ.simulate ξ.2.1 (x ξ.1) (S.dec ((o ξ.1).1, x ξ.1, fun k => (o ξ.1).2 k (p k)))
      (fun i => Λ.1 (.inl i), fun k => (L.simulator z).write (ξ.2.2 (k, p k))
        (fun i => Λ.1 (.inr (.inr (k, i))), fun r => Λ.2 (k, r)) fun j => Λ.1 (.inr (.inl (k, j)))))
  shift _ _ := .const _
  opens ξ Y _ := by
    have words := strings_bits fun k => (o ξ.1).2 k (S.address (x ξ.1) k)
    have locks (k η m) := (L.simulator z).opens η (fun i => Y.1 (.inr (.inr (k, i))), fun r => Y.2 (k, r)) m
    simp only [Format.select] at locks
    refine Prod.ext (funext fun i => i.elim0) (Prod.ext (funext fun i => ?_) ?_)
    · rcases i with i | i | i <;>
        simp only [opened, message, Format.select, Sum.elim_inl, Sum.elim_inr, words, Prod.mk.eta, Γ.correct, locks]
    · simp only [opened, message, Format.select, Sum.elim_inl, Sum.elim_inr, words, Prod.mk.eta, Γ.correct, locks]

theorem prepared (Ξ : Z → Coins) (o : ∀ z, Ξ z → S.Pub × (S.Q → S.Address → S.Word)) (x : ∀ z, Ξ z → S.X → F2)
    (planted : ∀ z, C.Near cost (law fun ω => ((S.pub ω, fun k p => S.word ω k p (β z (S.index ω k p))), S.labels ω))
      (law fun p : Ξ z × (S.X → F2 → C.Key) => (o z p.1,
        plant₂ (S.dec ((o z p.1).1, x z p.1, fun k => (o z p.1).2 k (S.address (x z p.1) k))) (x z p.1) p.2)))
    (Y : (format S L Γ).Labels) : Prepared C (Fintype.card (S.Q × S.Address) * cost' + (cost + n))
      fun z => law ((simulator S L Γ z (Ξ z) (o z) (x z)).run Y 0) := by
  let lockLabels (k : S.Q) : L.format.Labels := (fun i => Y.1 (.inr (.inr (k, i))), fun r => Y.2 (k, r))
  let wordLabels (k : S.Q) (v : S.Word) (j : Idx S.Word) : C.Key := when (bit j v) (Y.1 (.inr (.inl (k, j))))
  let coef := coefficients S L fun i => Y.1 (.inl i)
  have garbled (ω : S.Ω) (γ : Γ.Ω) : IsShift fun T => (S.pub ω, Γ.garble γ (S.labels ω, coef T)) :=
    (IsShift.const _).prodMk ((Γ.garble_shift γ).comp ((IsShift.const _).prodMk (isShift_coefficients S L _)))
  obtain ⟨Ω, enc, affine, near⟩ := Prepared.together fun i : S.Ω × S.Q × S.Address =>
    L.prepared (S.index i.1 i.2.1 i.2.2) (fun b => wordLabels i.2.1 (S.word i.1 i.2.1 i.2.2 b)) (lockLabels i.2.1)
  refine ⟨.of (S.Ω × Γ.Ω × (S.Q × S.Address → Ω)),
    fun p z => (S.pub p.1, Γ.garble p.2.1 (S.labels p.1, coef fun i => enc (p.1, i) (p.2.2 i) z)), fun p => ?_, fun z => ?_⟩
  · have := (affine_of_shift (garbled p.1 p.2.1)).comp
      (IsAffine.pi (f := fun z i => enc (p.1, i) (p.2.2 i) z) fun i => affine (p.1, i) (p.2.2 i))
    exact this
  let locks (η : S.Q × S.Address → (L.simulator z).Ξ) (N : S.Pub × (S.Q → S.Address → S.Word)) (i : S.Q × S.Address) :=
    (L.simulator z).run (lockLabels i.1) (wordLabels i.1 (N.2 i.1 i.2)) (η i)
  let real (ω : S.Ω) : S.Pub × (S.Q → S.Address → S.Word) := (S.pub ω, fun k p => S.word ω k p (β z (S.index ω k p)))
  -- First the locks are simulated. This leaves a function of the true tables and the labels, which are planted.
  refine Cipher.Near.trans (ν := law fun p : S.Ω × Γ.Ω × (S.Q × S.Address → (L.simulator z).Ξ) =>
    (S.pub p.1, Γ.garble p.2.1 (S.labels p.1, coef (locks p.2.2 (real p.1))))) (Indist.law_prod fun ω => ?_) ?_
  · have each := Cipher.Near.pi (X := fun i r => enc (ω, i) r z)
      (Y := fun i : S.Q × S.Address => (L.simulator z).run (lockLabels i.1) (wordLabels i.1 ((real ω).2 i.1 i.2))) fun i => near (ω, i) z
    have := each.shift (fun γ T => (S.pub ω, Γ.garble γ (S.labels ω, coef T))) (garbled ω)
    exact this
  -- So the garbling reveals only the locks at the hidden addresses.
  have shift (η) : IsShift (locks η) := .pi fun i => ((L.simulator z).shift (η i) _).comp
    (f := fun N : S.Pub × (S.Q → S.Address → S.Word) => wordLabels i.1 (N.2 i.1 i.2))
    (.pi fun j => isShift_when _ (IsProj.isShift (by fun_prop)))
  have delivered := Γ.deliver (k := 0) real S.labels (o z) (x z)
    (fun ξ => S.dec ((o z ξ).1, x z ξ, fun k => (o z ξ).2 k (S.address (x z ξ) k))) (fun η N => coef (locks η N))
    (fun ξ η => (fun i => when (x z ξ i) (Y.1 (.inl i)), fun k => locks η (o z ξ) (k, S.address (x z ξ) k)))
    (fun η => (isShift_coefficients S L _).comp (shift η)) (planted z)
    fun ξ => .of_eq (law_congr fun η => combination S L _ (locks η (o z ξ)) (x z ξ))
  have := Indist.map_proj delivered (f := fun v => (v.1.1, v.2)) (by fun_prop)
  rw [law_map, law_map] at this
  exact this

theorem nonempty_planting (Γ : Garbling C (features S) (Message S L) n) :
    Nonempty (Planting C O (fun z => ∑ j, β z j) (cost + n + tables * (w + cost' + 2 ^ a * cost')) (tables * q)) := by
  choose Ξ o x sum planted using fun z => S.planted (β z)
  have words := Nat.mul_le_mul S.few_tables S.short_words
  have bits := Nat.mul_le_mul S.few_tables L.small.few_bits
  have gates := Nat.mul_le_mul_right cost' S.few_tables
  have locks : Fintype.card (S.Q × S.Address) * cost' ≤ tables * (2 ^ a * cost') := by
    rw [Fintype.card_prod, mul_assoc]
    exact Nat.mul_le_mul S.few_tables
      (Nat.mul_le_mul_right _ (card_le_two_pow_len.trans (Nat.pow_le_pow_right two_pos S.short_addresses)))
  have := S.few_bits
  rw [mul_add, mul_add]
  refine ⟨format S L Γ, ⟨?_, ?_, ?_, (circuit S L Γ).mono (by omega)⟩, fun z => simulator S L Γ z (Ξ z) (o z) (x z), .inl S.out,
    fun z ξ => sum z _, fun Y => ?_⟩
  · exact len_prod.trans_le ((Nat.add_le_add S.short Γ.short).trans (Nat.le_add_right ..))
  · simp only [Fintype.card_sum, Fintype.card_prod, card_idx]
    omega
  · exact (Fintype.card_prod ..).trans_le (Nat.mul_le_mul S.few_tables L.small.few_queries)
  · obtain ⟨Ω, enc, affine, near⟩ := prepared S L Γ Ξ o x planted Y
    exact ⟨Ω, enc, affine, fun z => (near z).mono (by omega)⟩

end OneSum

end CircuitMinimization.Sums
