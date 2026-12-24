import ShannonKEM.Quantum.Simulation.HashQuery.OwnQueries
import ShannonKEM.Quantum.Simulation.HashQuery.Replies
/-!
# The circuit for the answer

It decides which case the query is in, takes a first value from the random function, and puts the terms
of `value_eq_sum` into the sign one after another. The first value has to be erased again, and the second
does not. That makes three queries, as in the paper.
-/
noncomputable section
namespace ShannonKEM.KEM.Simulation.HashQuery
open Classical Sum Function Params
variable {Ω ι : Type} {P : Params} {u S n d : ℕ} {R : Ω → RandomFunction} {K : Set (Item Ω)}
  (split : Fin u ⊕ Fin P.m ≃ Fin 1088)

namespace Decides
variable {p : Bits ι → Prop} (h : Decides R K n d p) {z : Fin 1088 → ι} (field : Injective z)
include h

theorem showsMessage {z : Fin P.m → ι} (field : Injective z) (short : P.m ≤ 264) :
    Replies R K (2 * n + 792) (d + 25) (n + 32 * d + 1300)
      fun _ x o => truth (p x) * asMessage split (fun j => x (z j)) o := by
  refine (h.shows (V := fun x => asMessage split fun j => x (z j)) z field (fun j => split (inr j))
    (fun _ _ h => by simpa using h) (by count_positions) (by simp [asMessage]) fun x o other => ?_).congr
    (by count_positions) fun _ _ _ => rfl
  obtain ⟨i | j, rfl⟩ := split.surjective o
  exacts [by simp [asMessage], (other ⟨j, rfl⟩).elim]

include field

theorem showsBlock : Replies R K (2 * n + 3264) (d + 25) (n + 32 * d + 3000)
    fun _ x o => truth (p x) * x (z o) :=
  (h.shows (V := fun x o => x (z o)) z field id injective_id (by count_positions) (fun _ _ => rfl)
    fun _ o other => (other ⟨o, rfl⟩).elim).congr (by count_positions) fun _ _ _ => rfl

theorem showsFront : Replies R K (2 * n + 960) (d + 25) (n + 32 * d + 1500)
    fun _ x o => truth (p x) * front (fun o => x (z o)) o :=
  have distinct : Injective fun i : Fin 320 => (⟨i, by omega⟩ : Fin 1088) :=
    fun _ _ h => by simpa [Fin.ext_iff] using h
  (h.shows (V := fun x => front fun o => x (z o)) _ (field.comp distinct) _ distinct (by count_positions)
    (fun _ k => ite_eq_left k.2) fun _ o other => ite_eq_right fun low => other ⟨⟨o, low⟩, rfl⟩).congr
    (by count_positions) fun _ _ _ => rfl

theorem showsShare (start : ℕ) (room : start + 208 ≤ 1088) :
    Replies R K (2 * n + 624) (d + 25) (n + 32 * d + 1200)
      fun _ x o => truth (p x) * asShare (piece start fun o => x (z o)) o := by
  refine (h.shows (V := fun x => asShare (piece start fun o => x (z o)))
    (fun i : Fin 208 => z ⟨start + i, by omega⟩) (fun _ _ h => by simpa [Fin.ext_iff] using field h)
    (fun i => ⟨208 + i, by omega⟩) (fun _ _ h => by simpa [Fin.ext_iff] using h) (by count_positions)
    (fun x k => ?_) fun _ o other => ite_eq_right fun inside =>
      other ⟨⟨o - 208, by omega⟩, Fin.ext (Nat.add_sub_cancel' inside.1)⟩).congr
    (by count_positions) fun _ _ _ => rfl
  simp only [asShare, Nat.add_sub_cancel_left]
  rw [ite_eq_left (by omega), bitAt_of_lt _ (by omega), piece, ite_eq_left k.2, bitAt_of_lt]

end Decides

variable (P) in
/-- The query and the entry, the bits `step`, `key` and `tag` for the three special cases, and the first
value. -/
abbrev Work : Type := ((P.HashInput ⊕ Entry) ⊕ Unit ⊕ Unit ⊕ Unit) ⊕ Fin 1088

theorem replies_knownTerms (sizes : Sizes P) : Replies R K 11500 260 30000 fun _ (z : Bits (Work P)) =>
    knownTerms split (fun i => z (inl (inl (inl i)))) (fun i => z (inl (inl (inr i))))
      (z (inl (inr (inl ())))) (z (inl (inr (inr (inl ()))))) (z (inl (inr (inr (inr ())))))
      fun o => z (inr o) := by
  have bit (i : Work P) := Decides.bit (R := R) (K := K) i
  have frozen := bit (inl (inl (inr (inr 3))))
  have step := bit (inl (inr (inl ())))
  have key := bit (inl (inr (inr (inl ()))))
  have tag := bit (inl (inr (inr (inr ()))))
  have query : Injective fun i => (inl (inl (inl i)) : Work P) := fun _ _ h => by simpa using h
  have entry : Injective fun o => (inl (inl (inr (inl o))) : Work P) := fun _ _ h => by simpa using h
  have own : Injective (inr : _ → Work P) := inr_injective
  have start := step.and ((decides_block 0 (by omega)).reading _ query)
  exact ((((((((frozen.showsBlock entry).add ((frozen.not.and step.not).showsBlock own)).add
    (key.showsFront own)).add (key.showsFront entry)).add
    (step.showsShare own 208 (by omega))).add (start.showsShare entry 320 (by omega))).add
    (tag.showsMessage split (own.comp (split.injective.comp inr_injective)) sizes.2.1)).add
    (tag.showsMessage split (query.comp (inr_injective.comp inr_injective)) sizes.2.1)).congr
    (by count_positions) fun _ _ _ => by simp only [knownTerms, sumIn, comp_apply]

/-- **The solver can answer a hash query from its entry**, with three queries and about 52000 other
gates. The names `a`, `b` and `c` are those of the hash function, the final hash function and the pads. -/
theorem replies_answer (seed : Seed) (xs : Fin S → P.Point) (focus : Focus S) (sizes : Sizes P)
    (constants : HasConstants K) {label : Ω → Label} (known : bitsOf label ⊆ K) (a b c : Bits (Fin 4))
    (e : P.HashInput ↪ Fin 1200) (e' : Fin 256 ⊕ Fin u ↪ Fin 1200) :
    Replies R K 506000 2250 420000 fun ω (z : Bits (P.HashInput ⊕ Entry)) =>
      let F := runFunction (R ω) (label ω)
      answer split seed xs focus (source F a e) (source F b e) (fun x j => source F c e' x (split (inr j)))
        (z ∘ inl) (z ∘ inr) := by
  have total : u + P.m = 1088 := by simpa using Fintype.card_congr split
  have cases := Makes.pair (decides_asksStep (R := R) (K := K) seed sizes) <|
    Makes.pair (decides_asksPreKey seed sizes)
      ((Decides.bit (inr (inr 3))).not.and ((decides_isSecond seed).reading inl inl_injective))
  obtain ⟨first, makesFirst, isFirst⟩ := makes_firstValue (R := R) known sizes constants a b e seed
  obtain ⟨input, makesInput, isSecond⟩ := makes_secondInput (R := R) known sizes constants a c e split e'
  have needed : Injective (Sum.map inl inl : _ → (P.HashInput ⊕ Entry) ⊕ Unit ⊕ Unit ⊕ Unit) :=
    inl_injective.sumMap inl_injective
  have step := Decides.bit (R := R) (K := K) (inl (inr (inl ())) : Work P)
  have mask : Makes R K 1092 56 fun _ (z : Bits (Work P)) =>
      secondMask split (z (inl (inr (inl ())))) (z (inl (inr (inr (inr ()))))) :=
    (((step.copies (Fin u) (by count_positions)).pair ((step.or (.bit (inl (inr (inr (inr ())))))).copies
      (Fin P.m) (by count_positions))).keep split.symm split.symm.injective).le (by count_positions)
  have terms := (replies_knownTerms split sizes).add
    (.maskedQuery ((makesInput.within _ (needed.sumMap injective_id)).pair mask))
  refine ((cases.before ((makesFirst.within _ needed).before terms)).append
    (Makes.conditions (decides_raises xs focus)).replies).congr (by count_positions) ?_
  rintro ω z (o | i) <;> simp only [answer, Sum.elim_inl, Sum.elim_inr, isSecond]
  refine value_eq_sum split seed (z ∘ inl) (z ∘ inr) _ _ _ truth_eq_one truth_eq_one truth_eq_one
    (isFirst ω _ fun h => ?_) o
  exact ⟨(truth_eq_one.1 h).1, (truth_eq_one.1 h).2.2.1⟩

end ShannonKEM.KEM.Simulation.HashQuery
