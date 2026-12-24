import EKEM.Costs.Encodings

/-! # Reading back what was encoded

In these lemmas the input is known to be an encoding. By `Straight.exists_extension` the computation can then be run on
any string, and its result can be tested afterwards. -/

noncomputable section
namespace EKEM
open Complexity Finset
set_option synthInstance.maxSize 2048

variable {α β ι : Type} [Bits α] [Bits β] {a b s t u m k l : ℕ}

theorem Straight.exists_extension [Faithful β] [Nonempty β] [Fintype ι] {p : α → Prop} {f : Subtype p → ι → β}
    (hf : Straight f t) (short : len β ≤ 1024 := by simp) : ∃ g : α → ι → β,
      Straight g (t + (2 ^ len β * len β + Fintype.card ι * (len β + len β))) ∧ ∀ x : Subtype p, g x.1 = f x := by
  obtain ⟨r, hr, T, hT, out⟩ := hf
  obtain ⟨S, hS, mem⟩ := hT.lift Subtype.val (A := inputs α) <| by
    rintro _ (⟨j, rfl⟩ | ⟨c, rfl⟩)
    exacts [⟨_, bit_mem_inputs (α := α) j, fun _ => rfl⟩, ⟨_, const_mem_inputs (α := α) c, fun _ => rfl⟩]
  choose g mem eq using fun j => mem _ (out j)
  have raw : Straight (fun x (i : ι) (j : Idx β) => g ⟨i, j⟩ x) t := ⟨r, hr, S, hS, fun j => mem ⟨j.1, j.2.1⟩⟩
  refine ⟨_, (raw.map (Function.invFun (bits (α := β))) (by simpa [card_idx] using short)).mono (by simp [card_idx]),
    fun x => funext fun i => ?_⟩
  simp only [eq]
  exact Function.leftInverse_invFun Faithful.inj (f x i)

namespace StraightString
variable {f g : α → List Bool}

theorem split (h : StraightString (fun x => f x ++ g x) a t) (length : ∀ x, (f x).length = b) :
    StraightString f (min b a) t ∧ StraightString g (a - b) t :=
  ⟨(h.take b).congr fun x => List.take_left' (length x), (h.drop b).congr fun x => List.drop_left' (length x)⟩

theorem readSet {S : α → Finset (Fin m)} (h : StraightString (fun x => encodeSet b (S x)) a t)
    (lt : ∀ x, ∀ i ∈ S x, i.val < b) : Straight S (t + (2 * m + 2)) := by
  refine (Straight.finset (((h.read (Fin.val (n := m))).map (· = true)).congr fun x => funext fun i =>
    ?_)).mono (by add_up)
  have := lt x i
  simp [encodeSet, padTo, Nat.ceilDiv_eq_add_pred_div, padded_first, Fin.val_inj]
  grind

/-- The symbols `v x p` were written for the places `p` in a fixed list. -/
theorem readSymbols [Fintype ι] [DecidableEq ι] {places : List ι} {v : α → ι → F}
    (h : StraightString (fun x => encodeSymbols (places.map (v x))) a 0) :
    Straight (fun x p => if p ∈ places then v x p else 0) (places.length * 2 ^ 19) := by
  refine (((h.symbols places.length).then_free
    (fun σ p => if h : p ∈ places then σ ⟨_, List.idxOf_lt_length_of_mem h⟩ else 0)
    (.pi fun p => by split_ifs <;> fun_prop)).congr fun x => funext fun p => ?_).mono (by omega)
  split_ifs with mem
  · have lt := List.idxOf_lt_length_of_mem mem
    exact (symbolAt_encode (by simpa using lt)).trans (by simp [lt])
  · rfl

end StraightString

/-- Put a vector together from its entries on a set and those on the complement. -/
theorem Straight.merge [Nonempty β] {S : α → Finset (Fin m)} (v : α → Fin m → β) (hS : Straight S s)
    (card : ∀ x, #(S x) = k) (card' : ∀ x, #(S x)ᶜ = l)
      (inside : Straight (fun x j => v x ((S x).orderEmbOfFin (card x) j)) t)
    (outside : Straight (fun x j => v x ((S x)ᶜ.orderEmbOfFin (card' x) j)) u) (hm : m < 2 ^ 14 := by add_up)
    (sum : k + l = m := by add_up) : Straight v (2 * s + t + u + (2 ^ 17 * len β + 2 ^ 35)) := by
  let e (x) := Fin.append ((S x).orderEmbOfFin (card x)) ((S x)ᶜ.orderEmbOfFin (card' x))
  have comp {γ : Type} (f : Fin m → γ) (x) : Fin.append (fun j => f ((S x).orderEmbOfFin (card x) j))
      (fun j => f ((S x)ᶜ.orderEmbOfFin (card' x) j)) = fun j => f (e x j) :=
    funext (Fin.addCases (by simp [e]) (by simp [e]))
  have onto (x) : (e x).Surjective := Set.range_eq_univ.1 (by simp [e, range_append])
  have inj (x) : (e x).Injective := ((Fintype.bijective_iff_surjective_and_card _).2 ⟨onto x, by simp [sum]⟩).1
  have table := const (α := α) fun i j : Fin m => i = j
  have places := (((hS.along table card).pair (hS.compl.along table card')).then_free fun r => Fin.append r.1 r.2).congr
    (comp fun i j : Fin m => i = j)
  refine ((places.then_free fun p i j => p j i).selectMany
    (((inside.pair outside).then_free fun r => Fin.append r.1 r.2).congr fun x => comp (v x) x) (by omega)
    (Classical.arbitrary β) (fun x _ _ _ h h' => inj x (h.trans h'.symm)) (fun x _ _ h => congrArg (v x) h.symm)
    fun x i h => absurd (onto x i) (not_exists.2 h)).mono ?_
  rw [sum]
  add_up using [hm.le]

end EKEM
