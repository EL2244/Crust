import Vrf.Vole.Sound.Witness.Sets
import Vrf.Vole.Sound.Witness.Page
import Vrf.Vole.Sound.Witness.Honest
/-! # The premises of Theorems 1 and 2, listed at the page's sizes -/
noncomputable section
namespace Vrf.Vole.Real
open Classical Common Gadget Fintype Vrf.Math

abbrev leanOuter (c : ℕ) := Outer.fixed (S := (lean c).S) (lean c).R (say _)
abbrev leanDoom (c : ℕ) : (lean c).R.Doom (2 ^ (-128 : ℤ)) := (lean c).R.flatDoom rfl _
abbrev wholeOuter := Outer.fixed (S := whole.S) whole.R (say _)
abbrev wholeDoom : whole.R.Doom (2 ^ (-128 : ℤ)) := whole.R.flatDoom rfl _
theorem shaped : (lean 136).Shaped (9, 112, 17) := ⟨rfl, card_bits _, by decide⟩

/-- Theorem 2 at 9 trees, 112 bits and 17-byte commitments, with the margins x of Lemma 2. -/
theorem met_short : ∃ x : Fin (lean 136).G.τ → ℕ, let F := lean 136
    F.toForm.Page 112 ∧ F.toForm.Ground 112 ∧ (9, 112, 17) ∈ Count.sets ∧ F.Shaped (9, 112, 17) ∧ Function.Injective F.G.lift ∧
    F.R.Graded (F.dm + 1) ∧ F.R.Flat ∧ F.R.Boolean ∧ (leanOuter 136).Dooms (leanDoom 136) ∧ (leanOuter 136).Carries ∧
    card F.Head = 128 ∧ 2 ^ 136 ≤ card F.Com ∧ F.G.τ ≤ 32 ∧ (∀ i, F.G.n i < 64) ∧
    (∀ i, Margin (2 ^ (F.G.n i + 1)) (card F.Com) (x i)) ∧
    (∏ i, (2 ^ (F.G.n i + 1) + 2 * x i : ℝ)) ^ 3 * 2 ^ (-512 : ℤ) / 6 ≤ 2 ^ (-128 : ℤ) ∧
    (F.z.binds ∨ F.sa.Room (2 ^ 256)) ∧ (2 ^ 256 : ℝ) ≤ card F.z.D :=
  have m : (9, 112, 17) ∈ Count.sets := by decide +kernel
  let ⟨x, a, b, c, d, e⟩ := shaped.margin m
  ⟨x, lean_page _, grinds _ _ (by norm_num) rfl rfl, m, shaped, (lean_page _).inj, graded _, flat _, boolean _,
    fixed_dooms (S := (lean 136).S) (flat _) _ _ (boolean _), fixed_carries (S := (lean 136).S) _, card_fin _, a, b, c, d, e, .inr room, room⟩
/-- Theorem 1 for the slim proof at 9 trees, 112 bits, 19 further bits and 256-bit commitments. -/
theorem met_long : let F := lean 256
    F.toForm.Page 112 ∧ F.toForm.Ground 112 ∧ F.z.num * 2 ^ 19 ≤ F.z.den ∧ Function.Injective F.G.lift ∧
    F.R.Graded (F.dm + 1) ∧ F.R.Flat ∧ F.R.Boolean ∧ (leanOuter 256).Reads (leanDoom 256) ∧ (leanOuter 256).Carries ∧
    (F.z.binds ∨ F.sa.Room (2 ^ 256)) ∧ 2 ^ 256 ≤ card F.Com ∧ (2 ^ 256 : ℝ) ≤ card F.z.D ∧ (2 ^ 256 : ℝ) ≤ card F.Com :=
  ⟨lean_page _, grinds _ _ (by norm_num) rfl rfl, by decide, (lean_page _).inj, graded _, flat _, boolean _,
    fixed_reads (S := (lean 256).S) (flat _) _ _, fixed_carries (S := (lean 256).S) _, .inr room, (card_bits _).ge, room, room⟩
/-- Theorem 1 on one comb-shaped tree of 11 groups of 2^11 leaves, with 121 bits and 11 further bits. -/
theorem met_whole : let F := whole
    F.toForm.Page 121 ∧ F.toForm.Ground 121 ∧ F.z.num * 2 ^ 11 ≤ F.z.den ∧ F.toForm.d * 2 ^ 128 ≤ 2 ^ (121 + 11) ∧
    Function.Injective F.G.lift ∧ F.R.Graded (F.dm + 1) ∧ F.R.Flat ∧ F.R.Boolean ∧ wholeOuter.Reads wholeDoom ∧ wholeOuter.Carries ∧
    (F.z.binds ∨ F.sa.Room (2 ^ 256)) ∧ 2 ^ 256 ≤ card F.Com ∧ (2 ^ 256 : ℝ) ≤ card F.z.D ∧ (2 ^ 256 : ℝ) ≤ card F.Com :=
  have p : whole.toForm.Page 121 := page (by decide) _ rfl rfl (card_bits 256).ge
  ⟨p, show 9 * 1 * 2 ^ 128 ≤ 2 ^ 121 * 2 ^ 11 by norm_num, by decide, by decide, p.inj, graded _, flat _, boolean _,
    fixed_reads (S := whole.S) (flat _) _ _, fixed_carries (S := whole.S) _, .inr room, (card_bits _).ge, room, room⟩

theorem search_some {S : Shape} {R : Rel S.K S.Wit S.Pad} {Z : Type} {V : Z → Type} (O : Ops R Z V) (g) {h reveal l c}
    (hl : l ≠ []) (last : ∀ i, val g (O.C.last h i) = some c) (c0 : c ≠ 0) (ho : (val g (reveal c)).isSome) :
    val g (O.search h reveal l) ≠ none := by
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 ho
  rcases l with _ | ⟨i, l⟩
  · exact (hl rfl).elim
  · simp [Ops.search, val_bind, last, c0, ho]
/-- On tables at which each counter passes and gives the challenge c, the prover returns a proof, and it is accepted. -/
theorem honest_at (F : LeanForm) (x : F.G.Exact) (gr : F.R.Graded (F.dm + 1)) (n : 0 < F.z.num) (k : 0 < F.z.counters)
    (c : F.G.Chal) (c0 : c ≠ 0) {s a w} (hw : F.R.Holds (s, a) w) : ∃ g π, val g (F.ops.prove (s, a) w) = some π ∧
      val g ((F.system (Outer.fixed (S := F.S) F.R a)).verify s π) = true := by
  let g : (z : Pt (S := F.S) F.R F.X) → z.Ans := fun | .grind .. => (0 : Fin F.z.den) | .delta .. => c | _ => Classical.arbitrary _
  have last (h i) : val g (F.ops.C.last h i) = some c := by
    show val g (lastCall (R := F.R) (X := F.X) h i) = _
    unfold lastCall
    rw [val_bind]
    exact (congrArg (val g) (if_pos n)).trans rfl
  have hT : F.ops.T.Correct fun _ => True :=
    leanCorrect _ _ _ _ _ _ _ _ _ _ _ fun _ _ _ _ _ => by split <;> first | exact noDraw_call _ | trivial
  have hO : F.ops.Plain := hashed_plain (Space.Chain.Known.facts (.inl rfl)).1
  have m := val_mem_fixed g (F.ops.prove (s, a) w)
  cases h : val g (F.ops.prove (s, a) w) with
  | none =>
    simp only [Ops.prove_eq, val_bind, val_map, Option.map_eq_none_iff] at h
    exact absurd h (search_some _ g (List.ne_nil_of_mem (List.mem_finRange ⟨0, k⟩)) (last _) c0 ((hT.some ..).2 trivial))
  | some π =>
    have v := accepted F.S F.R _ _ F.ops _ x gr hT hO g _ _ hw π (h ▸ m)
    rw [fixed_eq_val g (Ops.noDraw_verify hT hO ..)] at v
    refine ⟨g, π, h, (congrArg (val g) (if_pos trivial)).trans (show val g (F.ops.verify s π) = true from ?_)⟩
    simpa using congrArg (true ∈ ·.support) v.symm
/-- At 9 trees and 112 bits some tables give an honest proof of the statement 1, which the verifier accepts. -/
theorem met_run : ∃ g π, val g ((lean 136).ops.prove ((1 : Gf 128), say _) 1) = some π ∧
    val g (((lean 136).system (leanOuter 136)).verify (1 : Gf 128) π) = true :=
  honest_at (lean 136) Crt.exact_9_112 (graded _) (by decide) (by decide) 1
    (fun e => one_ne_zero (congrFun e ⟨⟨(0 : Fin 9), 0⟩, trivial⟩)) (holds_one _)
/-- A proof of zeros, at the counter k. -/
def zeros {S : Shape} {R : Rel S.K S.Wit S.Pad} {Z : Type} {V : Z → Type} (O : Ops R Z V) (r : O.Sent) (o : O.T.Open) (m : R.M0) (a : R.Msg)
    (k : Fin O.C.counters) : Proof O := ⟨r, 0, 0, o, fun _ => default, m, 0, a, fun _ => a, 0, 0, k⟩
/-- Proofs, simulators and the records of simulated proofs exist at 9 trees and 112 bits, and at 11 groups of 2^11 leaves. -/
theorem met_types : (∀ c, Nonempty (Proof (lean c).ops) ∧ Nonempty (Faker (lean c).ops) ∧ Nonempty ((lean c).ops.Made (lean c).faker)) ∧
    Nonempty (Proof whole.ops) ∧ Nonempty (Faker whole.ops) ∧ Nonempty (whole.ops.Made whole.faker) :=
  have k : Fin (2 ^ 32) := ⟨0, by norm_num⟩
  have a (c) : Proof (lean c).ops := zeros _ () (fun _ => 0) () () k
  have b : Proof whole.ops := zeros _ () [] () () k
  ⟨fun c => ⟨⟨a c⟩, ⟨(lean c).faker⟩, ⟨⟨(0 : Long), a c, fun _ => 0, (0 : Long), fun _ => (0, 0)⟩⟩⟩,
    ⟨b⟩, ⟨whole.faker⟩, ⟨⟨(0 : Long), b, fun _ => 0, (0 : Long), fun _ => (0, 0)⟩⟩⟩
abbrev twoOuter := Outer.fixed (S := two.S) two.R ((), fun _ _ => ())
abbrev twoDoom : two.R.Doom (2 ^ (-128 : ℤ)) := two.R.flatDoom rfl _
/-- The premises on the relation hold at degree 2. -/
theorem met_two : two.R.Flat ∧ two.R.Boolean ∧ twoOuter.Dooms twoDoom ∧ twoOuter.Carries :=
  have b : two.R.Boolean := fun _ _ _ _ h _ i => sub_eq_zero.1 (h (some i))
  have f : two.R.Flat := ⟨inferInstanceAs (IsEmpty Empty), rfl, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  ⟨f, b, fixed_dooms (S := two.S) f _ _ b, fixed_carries (S := two.S) _⟩

/-! ## A further round -/
/-- Bits with w₀ = a and b = 0, tested as w₀ - a + c b = 0 at the challenge c of the further round. -/
@[reducible] def turned {K W : Type} [Field K] [Fintype K] [Fintype W] (w₀ : W) : Rel K W Empty :=
  { round K W with
    NQ := W, finQ := inferInstance, quad _ _ k x := x (.inl k) ^ 2 - x (.inl k)
    high s m l k x := (round K W).high (x (.inl w₀) - s.1, s.2) m l k x }
@[reducible] def turnForm (c : ℕ) : LeanForm :=
  { G := Crt.even 9 112, Tail := Fin 712, Pad := Empty, Com := Bits (Fin c), dm := 8, ln := 4, z := sizes (2 ^ 48 / 9) 64,
    co := .derived (), t := 1, Head := Fin 128, R := turned (.inl 0), sa := .hashed }
theorem share : (1 / card (Gf 128) : ℝ) = 2 ^ (-128 : ℤ) := by rw [card_gf, zpow_neg, one_div, Nat.cast_pow]; rfl
def turnDoom (c : ℕ) : (turnForm c).R.Doom (2 ^ (-128 : ℤ)) where
  doomed (s : Gf 128 × Gf 128) m (x : _ → Gf 128) l := (roundDoom (Gf 128) (Fin 128 ⊕ Fin 712)).doomed (x (.inl (.inl 0)) - s.1, s.2) m x l
  step s m x l h a b := share ▸ (roundDoom (Gf 128) (Fin 128 ⊕ Fin 712)).step _ m x l h a b
  last s m x l h e := (roundDoom (Gf 128) (Fin 128 ⊕ Fin 712)).last _ m x l h e
def turnOuter (c : ℕ) : Outer (S := (turnForm c).S) (turnForm c).R (Gf 128 × Gf 128) (Bits (turnForm c).S.Wit) (Bits (turnForm c).S.Label) :=
  { Outer.fixed (S := (turnForm c).S) (turnForm c).R ((), fun _ _ => ()) with
    rel s w := algebraMap F2 (Gf 128) (w (.inl 0)) = s.1 ∧ s.2 = 0 }
theorem turn_free {c} {s : Gf 128 × Gf 128} {m a l} {x : (Fin 128 ⊕ Fin 712) ⊕ Empty → Gf 128} (n : ¬ (turnDoom c).Fails s m a l x) : (∀ k, x (.inl k) ^ 2 = x (.inl k)) ∧ x (.inl (.inl 0)) = s.1 ∧ s.2 = 0 := by
  have e : ((x (.inl (.inl 0)) - s.1, s.2) : Gf 128 × Gf 128) = 0 := by_contra fun h => n (.inr h)
  exact ⟨fun k => sub_eq_zero.1 (by_contra fun h => n (.inl ⟨k, h⟩)), sub_eq_zero.1 (congrArg Prod.fst e), congrArg Prod.snd e⟩
/-- The premises on the relation hold with one further round of error 2^-128, at 9 trees and 112 bits. -/
theorem met_round (c : ℕ) : let F := turnForm c
    F.R.more = 1 ∧ F.toForm.Page 112 ∧ F.toForm.Ground 112 ∧ F.R.Graded (F.dm + 1) ∧ F.R.Boolean ∧ (turnOuter c).Reads (turnDoom c) ∧
    (turnOuter c).Dooms (turnDoom c) ∧ (turnOuter c).Carries ∧ (turnOuter c).rel (1, 0) 1 ∧ (¬ ∃ w, (turnOuter c).rel (0, 1) w) ∧
    (turnForm 136).Shaped (9, 112, 17) := by
  refine ⟨rfl, page (by decide) _ rfl rfl (card_bits 256).ge, grinds _ _ (by norm_num) rfl rfl,
    ⟨fun _ _ k w v => (graded (K := Gf 128) k).quad (0 : Gf 128) () k w v, fun (s : Gf 128 × Gf 128) _ (l : List (Gf 128 × Unit)) _ w v => ?_⟩,
    fun _ _ _ _ h _ i => sub_eq_zero.1 (h i), fun _ _ _ _ _ w _ _ n => ⟨w, rfl, (turn_free n).2⟩, fun s n _ _ _ _ x => by_contra fun f => ?_,
    ⟨fun _ _ _ _ _ _ => trivial, fun _ _ _ _ _ => trivial⟩, ⟨map_one _, rfl⟩, fun ⟨_, h⟩ => one_ne_zero h.2, shaped⟩
  · refine ⟨.C (w (.inl (.inl 0))) + .C (v (.inl (.inl 0))) * .X - .C s.1 + .C ((l.headD (0, ())).1 * s.2),
      le_trans (b := 1) (by compute_degree) (Nat.le_add_left 1 8), fun t => ?_⟩
    show (_ + t * _) - s.1 + _ = _
    simp [mul_comm t]
  · obtain ⟨a, b, c⟩ := turn_free f
    obtain ⟨y, hy⟩ := exists_bit (a (.inl 0))
    exact n ⟨fun _ => y, hy.trans b, c⟩
end Vrf.Vole.Real
