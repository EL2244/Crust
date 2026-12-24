import Shared.Cryptography.Efficient

/-! # Writing data as strings

The elements of any type made of bits can be written as strings, by putting the positions in a row. An algorithm on the
elements then becomes an algorithm on all strings of that length. -/

noncomputable section
namespace Cryptography
open Complexity

variable {X Y : ℕ → Type} [∀ n, Coded (X n)] [∀ n, Coded (Y n)]

/-- An argument can be recovered from its image under `w` in polynomial time. -/
def Readable (w : ∀ n, X n → Y n) : Prop :=
  ∀ ⦃γ : Type⦄ ⦃e : γ → Tree⦄ ⦃n : γ → ℕ⦄ ⦃x : ∀ c, X (n c)⦄, PTime e n → (PTime e fun c => w (n c) (x c)) → PTime e x

namespace Readable
variable {X' Y' : ℕ → Type} [∀ n, Coded (X' n)] [∀ n, Coded (Y' n)] {w : ∀ n, X n → Y n} {w' : ∀ n, X' n → Y' n}

theorem id : Readable fun n (x : X n) => x := fun _ _ _ _ _ h => h

theorem prod (h : Readable w) (h' : Readable w') : Readable fun n (p : X n × X' n) => (w n p.1, w' n p.2) :=
  fun _ _ _ x hn hx => (h (x := fun c => (x c).1) hn hx.fst).pair (h' (x := fun c => (x c).2) hn hx.snd)

theorem list (h : Readable w) : Readable fun n (l : List (X n)) => l.map (w n) := by
  intro γ e n l hn hl
  have len : PTime e fun c => (l c).length := hl.length.congr fun _ => (List.length_map _).symm
  have index : PTime (ext e fun c => Fin (l c).length) fun p => p.2.val := PTree.self.snd
  have image : PTime (ext e fun c => Fin (l c).length) fun p => ((l p.1).map (w (n p.1)))[p.2.val]'(by simp) :=
    PTime.getElem (h := fun _ => by simp) hl.weaken index
  have entry := h (x := fun p : Σ c, Fin (l c).length => (l p.1)[p.2.val]) hn.weaken (image.congr fun _ => by simp)
  exact (PTime.ofFn (f := fun c (i : Fin (l c).length) => (l c)[i.val]) len entry).congr fun _ => by simp

/-- An algorithm extends from the images under `w` to all inputs, by running it with a clock. -/
theorem extend_bit (h : Readable w) {f : ∀ n, X n → F2} (hf : Efficient f) :
    ∃ F : ∀ n, Y n → F2, Efficient F ∧ ∀ n x, F n (w n x) = f n x := by
  classical
  let I := {p : Σ n, Y n // ∃ x, w p.1 x = p.2}
  have hn : PTime (enc : I → Tree) fun p => p.1.1 := PTree.self.fst
  have hx : PTime (enc : I → Tree) fun p => p.2.choose :=
    h hn (PTree.self.snd.congr fun p => congrArg enc p.2.choose_spec)
  obtain ⟨g, hg, eq⟩ := (hf.call hn hx).polyTime.exists_total
  have run : PTime (ext enc Y) fun p => g (encode p) := hg.ptime.pull _ (PTime.self (α := Σ n, Y n)).encode
  refine ⟨fun n y => if g (encode (⟨n, y⟩ : Σ n, Y n)) = encode (1 : F2) then 1 else 0,
    efficient_iff.2 (.ite (.eq run (.const _)) (.const 1) (.const 0)), fun n x => ?_⟩
  have same : ∀ x', w n x' = w n x → x' = x := fun x' e => by
    obtain ⟨t, s, -, run⟩ := h (γ := Σ n, X n) (e := fun p => .node (enc p.1) (enc (w p.1 p.2))) (n := fun p => p.1)
      (x := fun p => p.2) PTree.self.fst PTree.self.snd
    have first := run ⟨n, x'⟩
    simp only [e] at first
    exact enc_injective (first.unique (run ⟨n, x⟩))
  have := eq ⟨⟨n, w n x⟩, x, rfl⟩
  rw [same _ (Exists.choose_spec (⟨x, rfl⟩ : ∃ x', w n x' = w n x))] at this
  exact (if_congr (Eq.congr_left this |>.trans encode_injective.eq_iff) rfl rfl).trans (F2.eq_ite _).symm

theorem extend (h : Readable w) {m : ℕ → ℕ} (hm : PTime enc m) {f : ∀ n, X n → Str (m n)} (hf : Efficient f) :
    ∃ F : ∀ n, Y n → Str (m n), Efficient F ∧ ∀ n x, F n (w n x) = f n x := by
  have hf := efficient_iff.1 hf
  obtain ⟨F, hF, eq⟩ := extend_bit (Readable.prod h (Readable.id (X := fun n => Fin (m n))))
    (f := fun n (p : X n × Fin (m n)) => f n p.1 p.2) (by efficient)
  have hF := efficient_iff.1 hF
  exact ⟨fun n y i => F n (y, i), by efficient, fun n x => funext fun i => eq n (x, i)⟩

end Readable

variable [∀ n, Bits (X n)] [∀ n, Coded (Idx (X n))]

/-- A way to write the elements of `X n` as strings. -/
structure Writing (X : ℕ → Type) [∀ n, Coded (X n)] [∀ n, Bits (X n)] where
  length : ℕ → ℕ
  position : ∀ n, Fin (length n) ≃ Idx (X n)
  write : ∀ n, X n → Str (length n)
  write_eq : ∀ n x i, write n x i = bit (position n i) x
  ptime_length : PTime enc length
  ptime_write : PTime (ext enc X) fun p => write p.1 p.2
  readable : Readable write

theorem Writing.isProj (W : Writing X) (n : ℕ) : IsProj (W.write n) :=
  IsProj.pi fun i => by simpa only [W.write_eq] using IsProj.id.bit (W.position n i)

theorem exists_writing (h : PSpace enc X) : Nonempty (Writing X) := by
  obtain ⟨φ, hφ, hφ'⟩ := h.idx.exists_equivFin
  have idx := h.idx
  have read := h.read
  have hφ' := hφ'.unlam
  refine ⟨⟨fun n => Fintype.card (Idx (X n)), fun n => (φ n).symm, fun n x i => bit ((φ n).symm i) x, fun _ _ _ => rfl,
    by ptime, by ptime, fun {_ _ n x} hn hx => (h.pull n hn).of_bits ?_⟩⟩
  exact (PTime.app _ _ hx.weaken (hφ.pull n hn).unlam).congr fun _ => by simp

end Cryptography
