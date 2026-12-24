import SecretSBoxes.Cipher.Key.Layer
import SecretSBoxes.Cipher.Key.Rich

/-!
# From a rich set of encryptions to a key (Lemma 9.11)

Lemma 9.10 recovers the first layer and the inverse of the last, each up to a relabelling of the words in the middle. The
middle layer absorbs these relabellings, and its tables can then be read off the encryptions.
-/

set_option synthInstance.maxSize 4096
noncomputable section
namespace SecretSBoxes.Cipher
open Complexity

variable {K w : ℕ}

/-! ## Completing the outer layers to a key -/

/-- The tables of one layer. -/
abbrev Layer (K w : ℕ) : Type := Fin K → Fin K → Table w

/-- The key whose first layer is `T`, listed by diagonals, and whose last layer is the inverse of `U`. -/
def complete (Λ : Mixing K w) (known : Pair K w → Prop) (T U : Layer K w) : Tables K w :=
  ![fun k j => T (k - j) j,
    fun k i => tabulate fun v v' => ∃ p, known p ∧ Λ 0 k (fun j => T k j (Pair.diagonal k p j)) i = v ∧
      (Λ 1 (k - i)).symm (fun j => U (k - i) j (Pair.column (k - i) p j)) i = v',
    fun k j => tabulate fun v v' => U k j v' = v]

theorem complete_equivalent [NeZero K] {Λ : Mixing K w} {S : Key K w} {known : Pair K w → Prop}
    (genuine : ∀ p, known p → encrypt Λ S p.1 = p.2) (rich : ∀ k i, RichAt Λ S known k i)
    {T U β γ : Fin K → Fin K → SBox w}
    (first : ∀ k a i, layer (Λ 0 k) (T k) a i = β k i (middleInputs Λ S k a i))
    (last : ∀ k b i, layer (Λ 1 k).symm (U k) b i = γ k i (middleOutputs Λ S k b i)) :
    Equivalent Λ (complete Λ known (fun k j => T k j) fun k j => U k j) S := by
  let middle (k i : Fin K) : SBox w := ((β k i).symm.trans (S 1 k i)).trans (γ (k - i) i)
  have link (x k i) : middle (k + i) i (layer (Λ 0 (k + i)) (T (k + i)) (shiftRows x (k + i)) i) =
      layer (Λ 1 k).symm (U k) (encrypt Λ S x k) i := by
    simp only [middle, first, last, Equiv.trans_apply, Equiv.symm_apply_apply, middle_link, add_sub_cancel_right]
  have seen {p} (h : known p) (k i) := genuine p h ▸ link p.1 k i
  refine ⟨![fun k j => T (k - j) j, middle, fun k j => (U k j).symm], funext₃ fun layer k i => ?_, funext₂ fun x k => ?_⟩
  · match layer with
    | 0 => rfl
    | 1 =>
      obtain ⟨k, rfl⟩ : ∃ k', k = k' + i := ⟨k - i, (sub_add_cancel _ _).symm⟩
      refine (tabulate_eq (f := middle (k + i) i) fun v v' => ?_).symm
      rw [add_sub_cancel_right]
      refine ⟨fun ⟨p, h, input, output⟩ => input ▸ output ▸ seen h k i, fun maps => ?_⟩
      obtain ⟨p, h, input⟩ := (rich k i).middle ((β (k + i) i).symm v)
      rw [Equiv.eq_symm_apply, ← first] at input
      exact ⟨p, h, input, (seen h k i).symm.trans ((congrArg _ input).trans maps)⟩
    | 2 => exact (tabulate_eq (f := (U k i).symm) fun v v' => eq_comm.trans (U k i).symm_apply_eq.symm).symm
  · refine (column_eq_iff _ _ _ _ _).2 fun i => Eq.trans ?_ (link x k i)
    change middle (k + i) i (layer _ (fun j => T (k + i + j - j) j) _ i) = _
    simp only [add_sub_cancel_right]

theorem complete_size (K : ℕ) : ∃ s, PolyInN s ∧ ∀ w (Λ : Mixing K w),
    HasCirc (fun x : (Pair K w → F2) × Layer K w × Layer K w => complete Λ (x.1 · = 1) x.2.1 x.2.2) (s w) := by
  apply Exists.intro
  refine And.symm ⟨fun w Λ => ?_, ?_⟩
  · have first := wires fun (x : (Pair K w → F2) × Layer K w × Layer K w) k j => x.2.1 (k - j) j
    have middle (k i : Fin K) := tabulate_circuit fun v v' => Decides.any fun p : Pair K w =>
      (Decides.by_table fun y : F2 × Column K w × Column K w =>
        y.1 = 1 ∧ Λ 0 k y.2.1 i = v ∧ (Λ 1 (k - i)).symm y.2.2 i = v').comp <|
      wires fun x : (Pair K w → F2) × Layer K w × Layer K w =>
        (x.1 p, fun j => x.2.1 k j (Pair.diagonal k p j), fun j => x.2.2 (k - i) j (Pair.column (k - i) p j))
    have last (k j : Fin K) := tabulate_circuit fun v v' =>
      Decides.eq (wires fun x : (Pair K w → F2) × Layer K w × Layer K w => x.2.2 k j v') (wires fun _ => v)
    have list : IsProj fun y : Layer K w × Layer K w × Layer K w => ![y.1, y.2.1, y.2.2] :=
      IsProj.id.fst.cons (IsProj.id.snd.fst.cons (IsProj.id.snd.snd.cons (.const _)))
    exact list.comp_circ (first.prodMk ((HasCirc.pi_const fun k => .pi_const (middle k)).prodMk
      (.pi_const fun k => .pi_const (last k))))
  · poly_in_N

/-! ## The whole circuit -/

theorem decides_collide (near far : Pair K w → Column K w) (a a' : Column K w) :
    Decides (fun known : Pair K w → F2 => Collide (known · = 1) near far a a')
      (Fintype.card (Pair K w) * (Fintype.card (Pair K w) * 3 + 3) + 1) :=
  .any fun p => .any (s := 1) fun p' => (IsProj.apply p).op
    (fun b b' => truth (b = 1 ∧ b' = 1 ∧ near p = a ∧ near p' = a' ∧ far p = far p')) (IsProj.apply p')

/-- A circuit of polynomial size is given a set of encryptions, as one bit for each pair of blocks. If the set is rich, it
outputs an equivalent key. -/
theorem key_from_rich (hK : 2 ≤ K) : ∃ s, PolyInN s ∧ ∀ w (Λ : Mixing K w), Admissible Λ →
    ∃ A : (Pair K w → F2) → Tables K w, HasCirc A (s w) ∧ ∀ S (known : Pair K w → Prop),
      (∀ p, known p → encrypt Λ S p.1 = p.2) → (∀ k i, RichAt Λ S known k i) →
      Equivalent Λ (A fun p => truth (known p)) S := by
  have : NeZero K := ⟨by omega⟩
  obtain ⟨s, _, recover⟩ := recover_layer hK
  obtain ⟨s', _, finish⟩ := complete_size K
  apply Exists.intro
  refine And.symm ⟨fun w Λ admissible => ?_, ?_⟩
  · choose first sizeFirst findsFirst using fun k => recover w _ (admissible 0 k).1
    choose last sizeLast findsLast using fun k => recover w _ (admissible 1 k).2
    have equations (near : Pair K w → Column K w) (far : Fin K → Pair K w → Column K w) :=
      HasCirc.pi_const fun i => .pi_const fun a => .pi_const fun a' => (decides_collide near (far i) a a').hasCirc
    have size := (finish w Λ).comp <| (wires fun known => known).prodMk <|
      (HasCirc.pi_const fun k => (sizeFirst k).comp (equations (Pair.diagonal k) fun i => Pair.column (k - i))).prodMk
        (.pi_const fun k => (sizeLast k).comp (equations (Pair.column k) fun i => Pair.diagonal (k + i)))
    refine ⟨_, size, fun S known genuine rich => ?_⟩
    have link {p} (h : known p) (k i) : S 1 (k + i) i (middleInputs Λ S (k + i) (Pair.diagonal (k + i) p) i) =
        middleOutputs Λ S k (Pair.column k p) i := by
      rw [Pair.column, ← genuine p h]
      exact middle_link Λ S p.1 k i
    choose T β isT relabelsT using fun k => findsFirst k (fun j => S 0 (k + j) j)
      (fun i a a' => truth (Collide known (Pair.diagonal k) (Pair.column (k - i)) a a'))
      (fun i a a' collide => by
        obtain ⟨p, p', h, h', rfl, rfl, same⟩ := truth_eq_one.1 collide
        have := (link h (k - i) i).trans (same ▸ link h' (k - i) i).symm
        rw [sub_add_cancel] at this
        exact (S 1 k i).injective this)
      fun i => by simpa only [truth_eq_one, sub_add_cancel, middleInputs] using (rich (k - i) i).first
    choose U γ isU relabelsU using fun k => findsLast k (fun j => (S 2 k j).symm)
      (fun i b b' => truth (Collide known (Pair.column k) (Pair.diagonal (k + i)) b b'))
      (fun i b b' collide => by
        obtain ⟨p, p', h, h', rfl, rfl, same⟩ := truth_eq_one.1 collide
        exact (link h k i).symm.trans (same ▸ link h' k i))
      fun i => by simpa only [truth_eq_one, middleOutputs] using (rich k i).last
    simpa only [truth_eq_one, ← isT, ← isU] using complete_equivalent genuine rich relabelsT relabelsU
  · poly_in_N

end SecretSBoxes.Cipher
