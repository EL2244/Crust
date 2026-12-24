import OneHardCode.Hinting.Revealing

/-!
# One scheme answers the queries of another

The decryptor of an outer scheme *asks* for a few values of a hard function `P`, and an inner scheme reveals `P`. The queries are
affine in the outer hidden key, and the inner scheme is affine in its input. So an inner ciphertext, made on the queries, is an
allowed message of the outer scheme. The inner hidden key then holds the answers, and nothing is left to ask.

The inner ciphertext travels in the box of a garbling, and the outer scheme carries only the short labels. So the sizes of the two
schemes add and do not multiply.

This corresponds to the paper's Lemma 13.15, in the opposite order. The paper starts from the whole sum and keeps a growing list of
open queries. Here we start from the summand, and every stage is a scheme without queries.
-/

noncomputable section
namespace OneHardCode.Hinting
open Complexity Fintype

variable {𝒦 In Pt S V L : Type} [Fintype 𝒦] [AddCommGroup In] [AddCommGroup Pt] [AddCommGroup S] [AddCommGroup V] [Module F2 V]
  [Finite V] [AddCommGroup L] [Module F2 L] {c g w z z' size : ℕ} {ε δ γ : ℝ}

namespace Nested
variable {T T' U U' X X' Labels B M : Type} [AddCommGroup T] [AddCommGroup T'] [AddCommGroup U] [AddCommGroup U']
  [AddCommGroup Labels] [AddCommGroup B] [Module F2 B] [AddCommGroup M]
  (G : Garbling U (V × T') Labels B size γ) (embed : Labels →+ M) (back : M →+ Labels)

/-- Answer the queries from the inner hidden key, decrypt the labels, open the box, and decrypt the ciphertext in it. -/
def decrypt (D : Decrypt T U X S M L) (D' : Decrypt T' U' X' F2 V L) (answers : U' → S) :
    Decrypt (T × B) (U × U') (X ⊕ X') F2 V L := fun p =>
  let outer := D (p.1.1, p.2.1.1, fun a => p.2.2.1 (.inl a), answers p.2.1.2)
  let box := G.read (p.1.2, back outer.1, p.2.1.1)
  let inner := D' (box.2, p.2.1.2, fun a => p.2.2.1 (.inr a), 0)
  (box.1 + inner.1, Sum.elim outer.2 inner.2)

/-- The inner simulator runs on the queries of the outer one. The message is shared between the box and the inner ciphertext. -/
def simulate (sim : Law (Run T U X M L)) (sim' : U → Law (Run T' U' X' V L)) : Law (Run (T × B) (U × U') (X ⊕ X') V L) :=
  sim.bind fun r => (G.blank r.u).bind fun g => (sim' r.u).bind fun r' => (unif V).map fun share =>
    ⟨(r.u, r'.u), Sum.elim r.x r'.x, fun m =>
      (r.put (embed g.1, fun a => m.2 (.inl a)), g.2 + G.insert (m.1 + share, r'.put (share, fun a => m.2 (.inr a))))⟩

variable {D : Decrypt T U X S M L} {D' : Decrypt T' U' X' F2 V L} {answers : U' → S}

omit [Module F2 V] [Finite V] [Module F2 L] in
theorem ands_decrypt (gates : Ands D z) (gates' : Ands D' z') (reads : Ands answers g) :
    Ands (decrypt G back D D' answers) (z' + size + (z + g)) := by
  let Input := (T × B) × (U × U') × (X ⊕ X' → F2) × F2
  have outer := (reads.pre fun p : Input => p.2.1.2).share
    (gates.pre fun p => (p.1.1.1, p.1.2.1.1, fun a => p.1.2.2.1 (.inl a), p.2))
  have box := G.ands.pre fun p : Input × M × (X → L) => (p.1.1.2, back p.2.1, p.1.2.1.1)
  have inner := (gates'.pre fun p : (Input × M × (X → L)) × V × T' => (p.2.2, p.1.1.2.1.2, fun a => p.1.1.2.2.1 (.inr a), 0)).share
    (.affine fun p => (p.1.2.1 + p.2.1, Sum.elim p.1.1.2.2 p.2.2))
  exact (outer.share (box.share inner)).mono (by omega)

omit [AddCommGroup S] [Module F2 L] [AddCommGroup U'] in
/-- The two hidden keys decrypt together. Whatever was `known` of the outer key still holds. -/
theorem simulate_valid (inverse : ∀ l, back (embed l) = l) {sim : Law (Run T U X M L)} {sim' : U → Law (Run T' U' X' V L)}
    (side : U → S) (known : U → Prop) (valid : ∀ r ∈ sim.support, r.Valid D (side r.u) ∧ known r.u)
    (valid' : ∀ u, ∀ r ∈ (sim' u).support, r.Valid D' 0 ∧ answers r.u = side u) :
    ∀ r ∈ (simulate G embed sim sim').support, r.Valid (decrypt G back D D' answers) 0 ∧ known r.u.1 := by
  refine always_bind fun r mem => always_bind fun g hg => always_bind fun r' mem' => always_map fun share _ => ?_
  obtain ⟨⟨put, message, entries⟩, knows⟩ := valid r mem
  obtain ⟨⟨put', message', entries'⟩, knows'⟩ := valid' _ r' mem'
  refine ⟨⟨by dsimp only; affine, fun m => ?_, fun m a => ?_⟩, knows⟩ <;>
    simp only [decrypt, Sum.elim_inl, Sum.elim_inr, knows', message, inverse, G.opens _ g hg, message', add_add_cancel_right]
  cases a
  exacts [entries _ _, entries' _ _]

omit [Module F2 V] [Finite V] in
/-- The box may hold a function of the input as well. Garble it at the input zero, and add the difference to the box. -/
theorem box_of_input [Module F2 T'] {f : U → V} {e : In × U → T'} (hf : Affine f) (he : Affine e) (y : In) (u : U) :
    ((G.garble fun u => (f u, e (0, u))).map fun g => (g.1 u, g.2 + G.insert (0, e (y, 0) + e (0, 0)))) ∼[γ]
      (G.blank u).map fun g => (g.1, g.2 + G.insert (f u, e (y, u))) := by
  have near := (G.hides (fun u => (f u, e (0, u))) (by affine) u).map fun g => (g.1, g.2 + G.insert (0, e (y, 0) + e (0, 0)))
  rw [affine_split he y u, add_left_comm]
  simpa only [Law.map_map, add_assoc (_ : B), ← map_add G.insert, Prod.mk_add_mk, add_zero] using near

/-- Three hybrid steps: simulate the outer scheme, then the garbling, and then the inner scheme. -/
theorem encrypts [Module F2 T'] {sim : In → Law (Run T U X M L)} {sim' : Pt → Law (Run T' U' X' V L)} {point : In × U → Pt}
    (outer : Encrypts ε sim) (inner : Encrypts δ sim') (linear : Affine point) (put : ∀ y, ∀ r ∈ (sim y).support, Affine r.put) :
    Encrypts (ε + (γ + δ)) fun y => simulate G embed (sim y) fun u => sim' (point (y, u)) := fun f Y hf => by
  choose E affineE near using fun share : V => inner (fun u => share + (f (0, u) + f (0, 0))) (fun a => Y (.inr a)) (by affine)
  have real := Oblivious.bind (unif V) fun share _ => .bind (E share) fun e he =>
    .bind (G.garble fun u => (f (u, 0) + share, e (point (0, u)))) fun g hg =>
      (outer (fun u => embed (g.1 u)) (fun a => Y (.inl a)) ((G.affine_labels _ g hg).additive _ (map_add embed))).map
        (fun y t => (t, g.2 + G.insert (0, e (point (y, 0)) + e (point (0, 0)))))
        (by have : Affine fun y => e (point (y, 0)) := AffineIn.map (by affine) (affineE share e he); affine)
  refine real.near fun y => ?_
  let write (r : Run T U X M L) (g : Labels × B) := (r.put (embed g.1, fun a => r.x a • Y (.inl a)), g.2)
  have garbling := Near.bind (sim y) fun r mem => .bind (unif V) fun share _ => .bind (E share) fun e he =>
    (box_of_input G (f := fun u => f (u, 0) + share) (by affine) (AffineIn.map linear (affineE share e he)) y r.u).map (write r)
      (by have := put y r mem; unfold write; affine)
  have ciphertext := Near.bind (sim y) fun r _ => .bind (G.blank r.u) fun g _ => .bind (unif V) fun share _ =>
    (near share (point (y, r.u))).map (fun t => write r (g.1, g.2 + G.insert (f (r.u, 0) + share, t)))
      (by simp only [write]; affine)
  refine (garbling.congr (by rearrange) rfl).trans (ciphertext.congr (by rearrange) ?_)
  unfold simulate
  draws
  exact Law.bind_congr _ fun r => Law.bind_congr _ fun g => Draws.second fun r' => two_shares hf r.u r'.u fun m m' =>
    write r (g.1, g.2 + G.insert (m, r'.put (m', fun a => r'.x a • Y (.inr a))))

end Nested

/-- A scheme has `β y` as a bit of its hidden key, and its decryptor asks for at most `w` values of `P`. -/
inductive Asks (V L : Type) [AddCommGroup V] [AddCommGroup L] [Module F2 L] (P : Pt → S) (β : In → F2) (w z : ℕ) (ε : ℝ) : Prop
  | intro (T U X Q : Type) [AddCommGroup T] [Module F2 T] [Finite T] [AddCommGroup U] [Module F2 U] [Finite U] [Fintype X]
    [Fintype Q] (D : Decrypt T U X (Q → S) V L) (point : In × U → Q → Pt) (bit : U → F2) (sim : In → Law (Run T U X V L))
    (sized : Sized D w z) (few : card Q ≤ w) (linear : Affine point) (reads : Affine bit)
    (valid : ∀ y, ∀ r ∈ (sim y).support, r.Valid D (fun q => P (point (y, r.u) q)) ∧ bit r.u = β y)
    (encrypts : Encrypts (z * ε) sim)

variable {P : Pt → S} {β : In → F2}

omit [Module F2 V] [Finite V] in
theorem Asks.mono (h : Asks V L P β w z ε) (hε : 0 ≤ ε) (larger : z ≤ z') (weaker : ε ≤ δ) : Asks V L P β w z' δ := by
  obtain ⟨T, U, X, Q, D, point, bit, sim, sized, few, linear, reads, valid, encrypts⟩ := h
  exact ⟨T, U, X, Q, D, point, bit, sim, sized.mono le_rfl larger, few, linear, reads, valid,
    fun f Y hf => (encrypts f Y hf).mono (by gcongr)⟩

/-- **Answering the queries.** If a bit can be hidden at the price of a few values of a revealed function, it is revealed. -/
theorem Asks.answer (tools : Tools 𝒦 c ε) (outer : Asks (Fin c → 𝒦 → F2) L P β c z ε)
    (inner : ∀ (Q : Type) [Fintype Q], card Q ≤ c → Reveals V L (fun (y : Q → Pt) q => P (y q)) z w z ε) (hV : dim V ≤ z)
    (pos : 0 < z) : Reveals V L β 0 (c + w) (c * (c ^ 3 * z)) ε := by
  obtain ⟨T, U, X, Q, D, point, bit, sim, ⟨hU, hX, hT, gates⟩, few, linear, reads, valid, encrypts⟩ := outer
  obtain ⟨T', U', X', D', answers, sim', ⟨hU', hX', hT', gates'⟩, reads', valid', encrypts'⟩ := inner Q few
  have hc := tools.large
  obtain ⟨B, ⟨G⟩⟩ := tools.garbling U (V × T') hU (z := 2 * z) (by simp; omega) (by omega) (by omega)
  obtain ⟨embed, back, inverse⟩ := exists_retraction (A := Fin (dim U) → 𝒦 → F2) (V := Fin c → 𝒦 → F2)
    (by simpa using Nat.mul_le_mul_right _ hU)
  have hz := room hc z
  have hz' := (room hc (c ^ 3 * z)).1
  have cost : 4 * c * (c * (2 * z)) = 8 * (c * (c * z)) := by ring
  have sized : Sized (Nested.decrypt G back D D' answers) (c + w) (c * (c ^ 3 * z)) :=
    ⟨by simp; omega, by simp; omega, by have := G.short; simp; omega,
      (Nested.ands_decrypt G back gates gates' reads').mono (by omega)⟩
  have error : z * ε + (c * 2 * ((2 * z : ℕ) * ε) + z * ε) ≤ (c * (c ^ 3 * z) : ℕ) * ε := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (show 2 * z + 4 * (c * z) ≤ _ by omega)) tools.nonneg)
    push_cast
    linarith
  exact ⟨T × B, U × U', X ⊕ X', _, fun u => bit u.1, fun y => Nested.simulate G embed (sim y) fun u => sim' (point (y, u)), sized,
    .of_affine (by affine),
    fun y => Nested.simulate_valid G embed back inverse (fun u q => P (point (y, u) q)) (bit · = β y) (valid y) fun _ => valid' _,
    fun f Y hf => (Nested.encrypts G embed encrypts encrypts' linear (fun y r mem => (valid y r mem).1.linear) f Y hf).mono error⟩

end OneHardCode.Hinting
