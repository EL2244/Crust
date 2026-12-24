import Vrf.Symmetric.Proof.BytesLanes
/-! # Proofs as strings: round trips -/
noncomputable section
namespace Vrf.Symmetric.Coded
open Classical Common Vole AsconVrf
open Vrf.Math (bit Gf)
variable (s : Size) (In : Type)

@[simp] theorem length_sent (y f g) : (sent s In y f g).length = s.garbled + 468 := by simp [sent, Size.garbled, add_assoc]
theorem length_encode (π) : (encode s In π).length = s.len := by
  simp only [encode, List.length_append, length_sent, length_elements, length_put, length_word, Size.len, Size.chal, Size.seeds]
theorem sent_inj {y y' f f' g g'} (e : sent s In y f g = sent s In y' f' g') : y = y' ∧ f = f' ∧ g = g' := by
  unfold sent at e
  obtain ⟨e, c⟩ := List.append_inj' e (by simp only [length_put])
  obtain ⟨a, b⟩ := List.append_inj' e (by simp only [length_put])
  exact ⟨block_injective a, Prod.ext (Function.uncurry_injective (put_injective (fixAt_injective s) (fixAt_lt s) b))
    (funext fun _ => funext fun p => (p.2 trivial).elim),
    Function.uncurry_injective (put_injective (garbledAt_injective s In) (garbledAt_lt s In) c)⟩
theorem put_chal_injective : Function.Injective (put ((s.b + 7) / 8) (chalAt s)) :=
  put_injective (chalAt_injective s) fun q => by have := chalAt_lt s q; omega
theorem rev_inj {α : Type} {n} {a b : Fin n → α} (e : a ∘ Fin.rev = b ∘ Fin.rev) : a = b :=
  funext fun i => by simpa using congrFun e i.rev
theorem encode_injective : Function.Injective (encode s In) := by
  rintro ⟨y, _, f, g, o, h, _, α, _, m, a, c, i⟩ ⟨y', _, f', g', o', h', _, α', _, m', a', c', i'⟩ e
  unfold encode at e
  obtain ⟨e, e7⟩ := List.append_inj' e (by simp only [length_word])
  obtain ⟨e, e6⟩ := List.append_inj' e (by simp only [length_put])
  obtain ⟨e, e5⟩ := List.append_inj' e (by simp only [length_put])
  obtain ⟨e, e4⟩ := List.append_inj' e (by simp only [length_put])
  obtain ⟨e, e3⟩ := List.append_inj' e (by simp only [length_elements])
  obtain ⟨e, e2⟩ := List.append_inj' e (by simp only [length_elements])
  obtain ⟨rfl, rfl, rfl⟩ : y = y' ∧ f = f' ∧ g = g' := sent_inj s In e
  obtain rfl : α = α' := elements_injective e2
  obtain rfl : a = a' := rev_inj (elements_injective e3)
  obtain rfl : o = o' := Function.uncurry_injective (put_injective (seedAt_injective s) (seedAt_lt s) e4)
  obtain rfl : h = h' := Function.uncurry_injective (put_injective (comAt_injective s) (comAt_lt s) e5)
  obtain rfl : c = c' := put_chal_injective s e6
  obtain rfl : i = i' := Fin.ext (word_inj i.2 i'.2 e7)
  obtain rfl : m = m' := funext fun _ => rfl
  rfl
theorem sent_parse {x : Bytes} (h : x.length = s.len) :
    sent s In (parse s In x).1 (parse s In x).2.fix (parse s In x).2.garbled = x.take (s.garbled + 468) := by
  simp only [Size.len, Size.chal, Size.seeds, Size.garbled] at h
  have a := block_blockAt (x := x) (by omega)
  have b := put_get_onto (n := 89 * s.τ) (fixAt_injective s) (x := x) (a := 40) (by omega) fun _ => fixAt_onto s
  have c := put_get_onto (n := 468) (garbledAt_injective s In) (x := x) (a := s.garbled) (by unfold Size.garbled; omega)
    fun _ => garbledAt_onto s In
  refine (congrArg₂ _ (congrArg₂ _ a b) c).trans ?_
  rw [take_part]; exact take_part ..
theorem encode_decode {x π} (h : decode s In x = some π) : encode s In π = x := by
  unfold decode at h
  split_ifs at h with d
  obtain rfl := Option.some.inj h
  obtain ⟨l, z⟩ := d
  have e1 := sent_parse s In l
  have l' := l
  simp only [Size.len, Size.chal, Size.seeds] at l'
  have e2 := elements_at x (a := s.garbled + 468) (n := 4) (by omega)
  have e3 := elements_at x (a := s.garbled + 532) (n := 8) (by omega)
  have e4 := put_get_onto (n := 16 * s.b) (seedAt_injective s) (x := x) (a := s.seeds) (by unfold Size.seeds; omega)
    fun _ => seedAt_onto s
  have e5 := put_get_onto (n := s.c * s.τ) (comAt_injective s) (x := x) (a := s.seeds + 16 * s.b) (by unfold Size.seeds; omega)
    fun _ => comAt_onto s
  have e6 := put_get (n := (s.b + 7) / 8) (chalAt_injective s) (x := x) (a := s.chal) (by rw [l, Size.len]; omega)
    fun k m e => z k (not_lt.1 fun a => (chalAt_onto s a).elim e) m
  have e7 := word_number x (a := s.len - 4) (by omega)
  have r : (elementsAt x (s.garbled + 532) 8 ∘ Fin.rev) ∘ Fin.rev = elementsAt x (s.garbled + 532) 8 := funext fun _ => by simp
  refine (congrArg₂ _ (congrArg₂ _ (congrArg₂ _ (congrArg₂ _ (congrArg₂ _ (congrArg₂ _ e1 e2) ((congrArg _ r).trans e3)) e4) e5) e6)
    e7).trans ?_
  rw [take_part, take_part x (s.garbled + 532), show s.garbled + 532 + 16 * 8 = s.seeds from rfl, take_part, take_part,
    show s.seeds + 16 * s.b + s.c * s.τ = s.chal from rfl, take_part,
    show s.len - 4 = s.chal + (s.b + 7) / 8 by unfold Size.len; omega, take_part]
  exact List.take_of_length_le l.le
theorem decode_encode (π : Proof s In) : decode s In (encode s In π) = some π := by
  have : decode s In (encode s In π) = some (parse s In (encode s In π)) := if_pos ⟨length_encode .., fun k a b => by
    have l := length_encode s In π
    unfold encode at l ⊢
    rw [List.length_append, List.length_append, length_put, length_word, Size.len] at l
    rw [bitAt_append, if_pos (by rw [List.length_append, length_put]; omega), bitAt_append, if_neg (by omega)]
    exact bitAt_put_of_ne _ fun q => by have := chalAt_lt s q; omega⟩
  rw [this, encode_injective s In (encode_decode s In this)]
end Vrf.Symmetric.Coded
