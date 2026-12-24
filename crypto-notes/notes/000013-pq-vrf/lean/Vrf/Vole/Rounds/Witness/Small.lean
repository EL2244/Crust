import Vrf.Vole.Rounds.Main
import Mathlib.FieldTheory.Finite.GaloisField
/-! # Lucky sets at a small size

Each lucky set has members and misses some challenge, and an honest run is accepted with no luck. -/
noncomputable section
namespace Vrf.Vole.Rounds.Witness
open Classical Common Gadget Shape Finset

abbrev Four := GaloisField 2 2
instance : Fintype Four := Fintype.ofFinite _
abbrev Place := {_p : Σ _ : Fin 1, Fin 2 // True}
def basis : Bits Place ≃ₗ[F2] Four := .ofFinrankEq _ _ (by rw [GaloisField.finrank 2 (by decide)]; simp)
/-- One group of four leaves over the field with four elements, one bit of witness, one mask and one line. -/
@[reducible] def toy : Shape where
  K := Four
  E := Empty
  Spare := Empty
  τ := 1
  n _ := 1
  lead _ := True
  lift := basis
  free := 0
  f := nofun
  g := nofun
  weight := nofun
  res := 0
  treeWeight _ := 0
  Head := Empty
  Tail := Unit
  Pad := Empty
  Seed := Unit
  Com := Unit
  Label := Empty
  dm := 1
  ln := 1
  head _ := 0
  cut := 0
theorem inj : Function.Injective toy.lift := basis.injective
/-- The bit x meets x² + x = 0 in the line check and x + 1 = 0 in the degree check. If the challenge of the one further round is false, the degree check fails. -/
@[reducible] def rel : Rel toy.K toy.Wit toy.Pad where
  St := Unit
  M0 := Unit
  Ch := Bool
  Msg := Unit
  NQ := Unit
  NH := Unit
  more := 1
  quad _ _ _ x := x (.inl (.inr ())) ^ 2 + x (.inl (.inr ()))
  high _ _ l _ x := if l.head?.map Prod.fst = some false then 1 else x (.inl (.inr ())) + 1
theorem graded : rel.Graded (toy.dm + 1) where
  quad _ _ _ w v := ⟨(.C (w (.inl (.inr ()))) + .X * .C (v (.inl (.inr ())))) ^ 2 + (.C (w (.inl (.inr ()))) + .X * .C (v (.inl (.inr ())))),
    by compute_degree, fun t => by simp; ring⟩
  high _ _ l _ w v := by
    by_cases h : l.head?.map Prod.fst = some false
    · exact ⟨1, by simp, fun t => by simp only [h, if_true, Polynomial.eval_one]⟩
    · exact ⟨.C (w (.inl (.inr ()))) + .X * .C (v (.inl (.inr ()))) + 1, by compute_degree!, fun t => by simp only [h, if_false]; simp; ring⟩
theorem boolean : rel.Boolean := fun _ _ _ x h _ i => by
  rcases i with i | ⟨⟩
  · exact i.elim
  · exact CharTwo.add_eq_zero.1 (h ())
/-- The bit 0 is doomed for good, and any other point once the further challenge is false. -/
def doom : rel.Doom 1 where
  doomed _ _ x l := x (.inl (.inr ())) = 0 ∨ l.length = 2 ∧ l.head?.map Prod.fst = some false
  step _ _ _ _ _ _ _ := by rw [one_mul]; exact_mod_cast (Finite.card_subtype_le _).trans_eq Nat.card_eq_fintype_card
  last _ _ x l h _ := ⟨(), by
    rcases h with h | ⟨_, h⟩
    · simp only [h]; split <;> simp
    · simp only [h, if_true]; simp⟩
/-- A transcript that is doomed after the first challenge, and escapes at true alone. -/
def gamble : rel.Doom (1 / 2) where
  doomed _ _ _ l := l.length = 1 ∨ l.head?.map Prod.fst = some false
  step _ _ _ l _ h _ := by
    have : Subsingleton {c : Bool // ∃ a : Unit, ¬ (((c, a) :: l).length = 1 ∨ ((c, a) :: l).head?.map Prod.fst = some false)} :=
      ⟨fun ⟨c, _, hc⟩ ⟨c', _, hc'⟩ => by cases c <;> cases c' <;> first | rfl | simp at hc hc'⟩
    have := Finite.card_le_one_iff_subsingleton.2 this
    simpa using this
  last _ _ _ l h e := ⟨(), by rcases h with h | h; · simp [h] at e
                              simp only [h, if_true]; simp⟩
theorem ask (A) : gamble.LuckyAsk () () A [(true, ())] true ∧ ¬ gamble.LuckyAsk () () A [(true, ())] false := by
  simp [Rel.Doom.LuckyAsk, gamble]
theorem chi (A) : rel.LuckyChi () () A [(false, ())] 0 ∧ ¬ rel.LuckyChi () () A [(false, ())] 1 := by
  simp [Rel.LuckyChi, Rel.batch]
theorem last (φ a) (c c' : toy.Chal) (q) (h : c' ≠ c) : let a0 := Rel.const φ a q (toy.lift c)
    LuckyLast {(c, q)} φ a a0 c ∧ ¬ LuckyLast {(c, q)} φ a a0 c' := by
  refine ⟨⟨⟨q, rfl, rfl⟩, (Set.ncard_le_ncard (t := {c}) ?_).trans (by simp)⟩, fun ⟨⟨_, e, _⟩, _⟩ => h (congrArg Prod.fst e)⟩
  exact fun _ ⟨_, e, _⟩ => congrArg Prod.fst e
theorem three {S : Shape} [i : DecidableEq (Point S)] {a b c : Point S} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (y) : cancel {a, b, c} y =
    (S.lift b.1 + S.lift c.1) * y a + (S.lift a.1 + S.lift c.1) * y b + (S.lift a.1 + S.lift b.1) * y c := by
  rw [← cancel_three ab ac bc]; congr <;> exact Subsingleton.elim _ _
/-- Two points share a challenge and differ in the mask of the degree check. -/
def pt (c : toy.Chal) (y : Four) : Point toy := (c, 0, Sum.elim (fun _ => y) 0)
theorem line : rel.LuckyLine () () {pt 1 0, pt 1 1, pt 0 0} 0 ∧ ¬ rel.LuckyLine () () {pt 1 0, pt 1 1, pt 0 0} 1 := by
  have a : pt 1 0 ≠ pt 1 1 := fun e => by simpa [pt] using congrFun (congrArg (·.2.2) e) (.inl 0)
  have one : (1 : toy.Chal) ≠ 0 := fun e => by simpa using congrFun e ⟨⟨0, 0⟩, trivial⟩
  have b (y) : pt 1 y ≠ pt 0 0 := fun e => one (congrArg Prod.fst e)
  have d : basis 1 ≠ 0 := by simpa using one
  refine ⟨⟨{pt 1 0, pt 1 1, pt 0 0}, card_eq_three.2 ⟨_, _, _, a, b _, b _, rfl⟩, by simp, ⟨.inr (.inl 0), ?_⟩, fun r => ?_⟩, ?_⟩
  · rw [three a (b _) (b _)]; simpa [pt, Rel.column] using d
  · rw [three a (b _) (b _)]; simp [pt]
  · rintro ⟨T, c, sub, -, z⟩
    obtain rfl : T = {pt 1 0, pt 1 1, pt 0 0} := eq_of_subset_of_card_le (by simpa using coe_subset.1 (sub.trans_eq (by simp)))
      (c ▸ card_le_three)
    have := z 0
    rw [three a (b _) (b _)] at this
    simp [pt, Rel.column, homog, d] at this

/-- Challenges that are fixed: the matrix M, true in each round, χ, and c. -/
def chain (M : rel.Mat) (χ : Unit → Four) (c : toy.Chal) : Chain rel (fun _ : Empty => Unit) Unit Unit where
  D := Unit
  counters := 1
  first _ _ _ _ := pure ()
  one _ := pure (M, true)
  second _ _ _ _ := pure ()
  ask _ _ := pure true
  next _ _ _ := pure ()
  chi _ := pure χ
  third _ _ _ := pure ()
  last _ _ := pure (some c)
/-- The tags of the bit 1, with zero intercepts and masks. -/
def honest (c : toy.Chal) : toy.Tags := (fun _ => toy.lift c, 0)
/-- For any challenges, the honest run is accepted with no luck, and its slope is the witness. -/
theorem accepted (M χ c) (h : c ≠ 0) : let C := chain M χ c
    let π : C.Later := ⟨(), fun r => M r (.inl (.inl (.inr ()))), (), fun _ => (), 0, c, (0 : Fin 1)⟩
    let P := Set.range fun c => (c, honest c)
    val nofun (C.accepts () () () (honest c) π) = true ∧ (π.c, honest c) ∈ P ∧ ¬ C.Lucky nofun () () () (honest c) π P doom ∧
    slope (C.passed nofun () () () (honest c) π P) (.inl (.inr ())) = 1 := by
  intro C π P
  have nz {x : toy.Chal} (hx : x ≠ 0) : basis x ≠ 0 := by simpa using hx
  have hq (x : toy.Chal) : homog 2 (rel.quad () () ()) (honest x).1 (toy.lift x) = 0 := by
    by_cases hx : x = 0
    · have : (honest x).1 = 0 := funext fun _ => by simp [honest, hx]
      rw [this]; simp [homog, hx]
    · simp [homog, honest, nz hx, CharTwo.add_self_eq_zero]
  have hβ (x : toy.Chal) : rel.beta () () M π.α (honest x) (toy.lift x) = 0 := funext fun r => by
    simp only [Rel.beta, Rel.lines, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, hq]
    simp [honest, π, CharTwo.add_self_eq_zero]
  have hA (x : toy.Chal) (hx : x ≠ 0) : (x, honest x) ∈ C.passed nofun () () () (honest c) π P :=
    ⟨⟨x, rfl⟩, hx, (hβ x).trans (hβ c).symm⟩
  have st : (C.stage nofun () () () (honest c) π 1).2 = [(true, ()), (true, ())] := rfl
  have h0 (x : toy.Chal) (hx : x ≠ 0) : Rel.const (C.φ nofun () () () (honest c) π) π.a (honest x) (toy.lift x) = 0 := by
    rw [Chain.φ, st]
    simp [Rel.const, Rel.batch, homog, honest, π, nz hx, CharTwo.add_self_eq_zero]
  have sl : slope (C.passed nofun () () () (honest c) π P) (.inl (.inr ())) = 1 := by
    obtain ⟨u, v, uv, e⟩ := slope_spec (A := C.passed nofun () () () (honest c) π P)
      ⟨(1, 0), 0, by rintro _ ⟨⟨x, rfl⟩, -⟩; exact ⟨funext fun _ => by simp [honest], by simp [honest]⟩⟩
    obtain ⟨x, x0, xc⟩ : ∃ x : toy.Chal, x ≠ 0 ∧ x ≠ c := by
      obtain ⟨x, -, hx⟩ := exists_mem_notMem_of_card_lt_card (s := {0, c}) (t := univ) (card_le_two.trans_lt (by simp))
      exact ⟨x, by simpa using hx⟩
    have a := congrFun (uv _ (hA x x0)).1 (.inl (.inr ()))
    have b := congrFun (uv _ (hA c h)).1 (.inl (.inr ()))
    simp only [honest, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at a b
    rw [← e]
    exact mul_left_cancel₀ (sub_ne_zero.2 (inj.ne xc)) (by linear_combination b - a)
  refine ⟨(C.val_accepts ..).2 ⟨h, rfl⟩, ⟨c, rfl⟩, ?_, sl⟩
  rintro (⟨T, c3, sub, ⟨k, ne⟩, -⟩ | ⟨r, hr, _, le, d, -⟩ | ⟨⟨k, ne⟩, -⟩ | ⟨-, few⟩)
  · obtain ⟨_, _, _, ab, ac, bc, rfl⟩ := card_eq_three.1 c3
    obtain ⟨⟨x, rfl⟩, ⟨y, rfl⟩, ⟨z, rfl⟩⟩ : _ ∈ P ∧ _ ∈ P ∧ _ ∈ P := by simpa [Set.insert_subset_iff] using sub
    rw [three ab ac bc] at ne
    have t : (2 : Four) = 0 := CharTwo.two_eq_zero
    rcases k with k | k | k
    · exact ne (by simp only [Rel.column, honest, Sum.elim_inl]
                   linear_combination (toy.lift x * toy.lift y + toy.lift x * toy.lift z + toy.lift y * toy.lift z) * t)
    · simp [Rel.column, honest] at ne
    · simp only [Rel.column, Sum.elim_inr, hq] at ne; simp at ne
  · rcases d with d | ⟨d, -⟩
    · exact one_ne_zero (sl.symm.trans d)
    · exact absurd (d ▸ le) (by decide)
  · exact ne (by simp only [st, sl]; simp [CharTwo.add_self_eq_zero])
  · have : ({0}ᶜ : Set toy.Chal).ncard = 3 := by
      rw [Set.ncard_compl, Set.ncard_singleton, Nat.card_eq_fintype_card]; simp
    have := this ▸ Set.ncard_le_ncard (t := passLast _ _ π.a (C.a₀ nofun () () () (honest c) π))
      (fun x hx => ⟨_, hA x hx, (h0 x hx).trans (h0 c h).symm⟩)
    exact absurd (this.trans few) (by decide)
end Vrf.Vole.Rounds.Witness
