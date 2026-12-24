import OTThreshold.Interaction.Compile
import OTThreshold.Interaction.Covers
import OTThreshold.Interaction.Draws

/-! # Maps on sources that an efficient protocol carries out

An amplifier is best described by what it does to a source, one step after another: take samples, toss coins, talk, compute.
`Makes e F` says that the map `F` is carried out by an efficient protocol of logarithmically many exchanges. Each step has a
rule, which moves the samples and the coins to the start. At the end, `Makes.exists_amplifier` gives the PPT protocol. -/

noncomputable section
namespace OTThreshold
open Complexity Cryptography

/-- What a protocol starts from: samples of `S` with the index set `ι`, and private coins in `C`. -/
abbrev Source.supplies {X Y : Type} (S : Source X Y) (ι C : Type) [Finite ι] [Finite C] [Nonempty C] :
    Source ((ι → X) × C) ((ι → Y) × C) where
  views := (draws S.views ι C).map fun w => ((fun i => (w.1 i).1, w.2.1), (fun i => (w.1 i).2, w.2.2))
  outA v := (fun i => S.outA (v.1 i), v.2)
  outB v := (fun i => S.outB (v.1 i), v.2)

variable {α X Y : Type} [Coded X] [Coded Y] {e : α → Tree} {A B A' B' T : α → Type} [∀ a, Coded (A a)] [∀ a, Coded (B a)]
  [∀ a, Coded (A' a)] [∀ a, Coded (B' a)] [∀ a, Coded (T a)] {F : ∀ a, Source X Y → Source (A a) (B a)}

/-- One efficient protocol, with logarithmically many exchanges, makes a sample of `F a S` from the outputs of samples of any
source `S`. Its views tell no more than those of `F a S`. -/
inductive Makes (e : α → Tree) (F : ∀ a, Source X Y → Source (A a) (B a)) : Prop
  | intro (ι C T : α → Type) [∀ a, Coded (ι a)] [∀ a, Finite (ι a)] [∀ a, Coded (C a)] [∀ a, Finite (C a)]
    [∀ a, Nonempty (C a)] [∀ a, Coded (T a)] (R : α → ℕ) (τ : ∀ a, (ι a → X) × C a → (ι a → Y) × C a → T a)
    (outA : ∀ a, ((ι a → X) × C a) × T a → A a) (outB : ∀ a, ((ι a → Y) × C a) × T a → B a)
    (samples : Listed e ι) (coins : IsTape e C) (talks : Talks e R τ) (few : PBound e fun a => 2 ^ R a)
    (alice : PTime (ext e fun a => ((ι a → X) × C a) × T a) fun p => outA p.1 p.2)
    (bob : PTime (ext e fun a => ((ι a → Y) × C a) × T a) fun p => outB p.1 p.2)
    (covers : ∀ a (S : Source X Y), (F a S).Covers (((S.supplies (ι a) (C a)).talk (τ a)).map (outA a) (outB a)))

/-! ## Logarithmically many exchanges -/

/-- If `2 ^ R` is polynomial, then `R` is `O(log κ)`. -/
theorem exists_le_mul_log {R : ℕ → ℕ} (few : PBound enc fun κ => 2 ^ R κ) : ∃ c, ∀ κ, R κ ≤ c * κ.log2 + c := by
  obtain ⟨c, le⟩ := few
  refine ⟨3 * c, fun κ => (Nat.pow_le_pow_iff_right one_lt_two).1 ((le κ).trans ?_)⟩
  calc ((enc κ).size + 1) ^ c ≤ (2 ^ (κ.log2 + 2)) ^ c := Nat.pow_le_pow_left (by grind [size_enc_nat, κ.lt_log2_self]) c
    _ ≤ _ := by rw [← pow_mul]; exact Nat.pow_le_pow_right two_pos (by grind)

/-- Polynomially many logarithmic numbers have one logarithmic bound, which can be computed. -/
theorem exists_common_rounds {I : α → Type} [∀ a, Coded (I a)] [∀ a, Finite (I a)] {R : (Σ a, I a) → ℕ} (hι : Listed e I)
    (few : PBound (ext e I) fun p => 2 ^ R p) : ∃ R', PTime e R' ∧ PBound e (fun a => 2 ^ R' a) ∧ ∀ p, R p ≤ R' p.1 := by
  obtain ⟨b, hb, le⟩ := few.exists_forall_le hι.bounded
  obtain ⟨n, hn, le'⟩ := hb.exists_ptime
  refine ⟨_, hn.log2, hn.pbound.two_pow_of_le_log 1 fun _ => (one_mul _).ge, fun p => ?_⟩
  have le := (le p).trans (le' p.1)
  exact (Nat.le_log2 ((Nat.two_pow_pos _).trans_le le).ne').2 le

namespace Makes

theorem of_covers {G : ∀ a, Source X Y → Source (A a) (B a)} (h : Makes e F) (more : ∀ a S, (G a S).Covers (F a S)) :
    Makes e G := by
  obtain ⟨ι, C, T, R, τ, outA, outB, samples, coins, talks, few, alice, bob, covers⟩ := h
  exact ⟨ι, C, T, R, τ, outA, outB, samples, coins, talks, few, alice, bob, fun a S => (more a S).trans (covers a S)⟩

theorem pull {α' : Type} {e' : α' → Tree} (h : Makes e F) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    Makes e' fun a => F (φ a) := by
  obtain ⟨ι, C, T, R, τ, outA, outB, samples, coins, talks, few, alice, bob, covers⟩ := h
  exact ⟨_, _, _, _, _, fun a => outA (φ a), fun a => outB (φ a), samples.pull φ hφ, coins.pull φ hφ, talks.pull φ hφ,
    few.pull φ hφ, alice.substAlong _ (hφ.pull _ ptree_ext) .var, bob.substAlong _ (hφ.pull _ ptree_ext) .var,
    fun a => covers (φ a)⟩

/-! ## Samples and coins -/

theorem self : Makes e fun _ (S : Source X Y) => S :=
  ⟨fun _ => Unit, fun _ => Unit, _, _, _, fun _ w => w.1.1 (), fun _ w => w.1.1 (), .const _, .unit, .silent (.const 0),
    .const _, by ptime, by ptime, fun _ S =>
      .of_views (fun v => ((fun _ => v, ()), ())) (fun v => ((fun _ => v, ()), ())) <| Law.ext' fun φ => by
        simp [draws, Law.ex_prod, iid_unique _ (), Subsingleton.elim _ ()]⟩

theorem coins (C : α → Type) [∀ a, Coded (C a)] [∀ a, Finite (C a)] [∀ a, Nonempty (C a)]
    (h : IsTape e C := by exact .of_pspace (by ptime)) : Makes e fun a (_ : Source X Y) => Source.coins (C a) :=
  ⟨fun _ => Fin 0, C, _, _, _, fun _ w => w.1.2, fun _ w => w.1.2, .const _, h, .silent (.const 0), .const _, by ptime,
    by ptime, fun _ S => .of_views (fun r => ((Fin.elim0, r), ())) (fun r => ((Fin.elim0, r), ())) <| Law.ext' fun φ => by
      simp [draws, Law.ex_prod, Subsingleton.elim _ Fin.elim0]⟩

/-! ## Computing and talking -/

theorem map {f : ∀ a, A a → A' a} {g : ∀ a, B a → B' a} (h : Makes e F)
    (hf : PTime (ext e A) (fun p => f p.1 p.2) := by ptime) (hg : PTime (ext e B) (fun p => g p.1 p.2) := by ptime) :
    Makes e fun a S => (F a S).map (f a) (g a) := by
  obtain ⟨ι, C, T, R, τ, outA, outB, samples, coins, talks, few, alice, bob, covers⟩ := h
  exact ⟨ι, C, T, R, τ, fun a w => f a (outA a w), fun a w => g a (outB a w), samples, coins, talks, few,
    hf.substAlong _ ptree_ext alice, hg.substAlong _ ptree_ext bob, fun a S => (covers a S).map ..⟩

theorem talk {R : α → ℕ} {τ : ∀ a, A a → B a → T a} (h : Makes e F) (talks : Talks e R τ) (few : PBound e fun a => 2 ^ R a) :
    Makes e fun a S => (F a S).talk (τ a) := by
  obtain ⟨ι, C, T₀, R₀, τ₀, outA, outB, samples, coins, talks₀, few₀, alice, bob, covers⟩ := h
  exact ⟨ι, C, fun a => T₀ a × T a, _, _, fun a w => (outA a (w.1, w.2.1), w.2.2), fun a w => (outB a (w.1, w.2.1), w.2.2),
    samples, coins, talks₀.seq talks (fun a x y => outA a (x, τ₀ a x y)) (fun a x y => outB a (y, τ₀ a x y))
      (fun _ _ _ he => alice.substAlong _ he) fun _ _ _ he => bob.substAlong _ he,
    by simpa only [pow_add] using few₀.mul few, by ptime, by ptime, fun a S => ((covers a S).talk _).trans <|
      .of_views (fun v => (v.1.1, v.1.2, v.2)) (fun v => (v.1.1, v.1.2, v.2)) rfl⟩

theorem aliceSends {f : ∀ a, A a → T a} (h : Makes e F) (hf : PTime (ext e A) (fun p => f p.1 p.2) := by ptime) :
    Makes e fun a S => (F a S).talk fun x _ => f a x := h.talk (.aliceSends hf) (.const _)

theorem bobSends {g : ∀ a, B a → T a} (h : Makes e F) (hg : PTime (ext e B) (fun p => g p.1 p.2) := by ptime) :
    Makes e fun a S => (F a S).talk fun _ y => g a y := h.talk (.bobSends hg) (.const _)

/-! ## Independent runs -/

theorem prod {G : ∀ a, Source X Y → Source (A' a) (B' a)} (h : Makes e F) (h' : Makes e G) :
    Makes e fun a S => (F a S).prod (G a S) := by
  obtain ⟨ι, C, T, R, τ, outA, outB, samples, coins, talks, few, alice, bob, covers⟩ := h
  obtain ⟨ι', C', T', R', τ', outA', outB', samples', coins', talks', few', alice', bob', covers'⟩ := h'
  let split {Z : Type} (a : α) (x : (ι a ⊕ ι' a → Z) × C a × C' a) :=
    ((fun i => x.1 (.inl i), x.2.1), (fun i => x.1 (.inr i), x.2.2))
  let join {Z : Type} (a : α) (v : (((ι a → Z) × C a) × T a) × ((ι' a → Z) × C' a) × T' a) :=
    ((Sum.elim v.1.1.1 v.2.1.1, v.1.1.2, v.2.1.2), v.1.2, v.2.2)
  refine .intro (fun a => ι a ⊕ ι' a) (fun a => C a × C' a) (fun a => T a × T' a) _ _
    (outA := fun a w => (outA a ((split a w.1).1, w.2.1), outA' a ((split a w.1).2, w.2.2)))
    (outB := fun a w => (outB a ((split a w.1).1, w.2.1), outB' a ((split a w.1).2, w.2.2)))
    (samples.sum samples') (coins.prod coins') ((talks.prod talks').comp split split ?_ ?_) ?few ?_ ?_ ?covers
  case few => simpa only [pow_add] using few.mul few'
  case covers =>
    refine fun a S => ((covers a S).prod (covers' a S)).trans (.of_views (join a) (join a) ?_)
    simp only [draws_sum, Law.map_prod_map, Law.map_map]
    exact congrArg (Law.map _) (funext fun w => by simp [join, split, funext_iff])
  all_goals dsimp only [split]; ptime

/-- Polynomially many protocols run in step, so the number of exchanges stays logarithmic. -/
theorem pi {I : α → Type} [∀ a, Coded (I a)] [∀ a, Finite (I a)] {G : ∀ p : Σ a, I a, Source X Y → Source (A p.1) (B p.1)}
    (hι : Listed e I) (h : Makes (ext e I) G) : Makes e fun a S => Source.pi fun i => G ⟨a, i⟩ S := by
  obtain ⟨ι, C, T, R, τ, outA, outB, samples, coins, talks, few, alice, bob, covers⟩ := h
  obtain ⟨R', hR', few', le⟩ := exists_common_rounds hι few
  let part {Z : Type} (a : α) (x : ((Σ i, ι ⟨a, i⟩) → Z) × ∀ i, C ⟨a, i⟩) (i : I a) := (fun j => x.1 ⟨i, j⟩, x.2 i)
  let join {Z : Type} (a : α) (v : ∀ i, ((ι ⟨a, i⟩ → Z) × C ⟨a, i⟩) × T ⟨a, i⟩) :=
    ((fun p : Σ i, ι ⟨a, i⟩ => (v p.1).1.1 p.2, fun i => (v i).1.2), fun i => (v i).2)
  refine .intro (fun a => Σ i, ι ⟨a, i⟩) (fun a => ∀ i, C ⟨a, i⟩) (fun a => ∀ i, T ⟨a, i⟩) R' _
    (outA := fun a w i => outA ⟨a, i⟩ (part a w.1 i, w.2 i)) (outB := fun a w i => outB ⟨a, i⟩ (part a w.1 i, w.2 i))
    (hι.sigma samples) (.pi hι coins) ((Talks.pi hι hR' (talks.mono hR'.weaken le)).comp part part ?_ ?_) few' ?_ ?_ ?covers
  case covers =>
    refine fun a S => (Source.Covers.pi fun i => covers ⟨a, i⟩ S).trans (.of_views (join a) (join a) ?_)
    simp only [draws_sigma, Law.pi_map]
    rfl
  all_goals dsimp only [part]; ptime

theorem iid (I : α → Type) [∀ a, Coded (I a)] [∀ a, Finite (I a)] (h : Makes e F) (hι : Listed e I := by ptime) :
    Makes e fun a S => (F a S).iid (I a) := pi hι (h.pull Sigma.fst ptree_ext)

/-! ## The amplifier -/

/-- **What `Makes` describes is a PPT protocol with `O(log κ)` messages that uses only the outputs of its samples.** -/
theorem exists_amplifier [Finite X] [Finite Y] {F : ℕ → Source X Y → Source Sent Received} (h : Makes enc F) :
    ∃ (Amp : Amplifier X Y) (c : ℕ), ∀ κ,
      (Amp.protocol κ).rounds ≤ c * Nat.log2 κ + c ∧ ∀ S, (F κ S).Covers (Amp.run κ S) := by
  obtain ⟨ι, C, T, R, τ, outA, outB, samples, coins, talks, few, alice, bob, covers⟩ := h
  have (κ : ℕ) := Fintype.ofFinite (ι κ)
  obtain ⟨σ, number, -⟩ := samples.exists_equivFin
  let list {Z : Type} (κ : ℕ) (x : ι κ → Z) : List Z := .ofFn fun j => x ((σ κ).symm j)
  have read {Z : Type} [Coded Z] : Readable (list (Z := Z)) := fun _ _ p hκ h =>
    (ptime_on (ptime_reindex (U := fun _ => Z) number) (fun x => (p x).1) hκ (ptime_of_ofFn h)).congr fun _ => by simp
  obtain ⟨π, tape, write, ppt, -, -, runs⟩ := talks.exists_protocol (by ptime) (by ptime) coins read read
    (efficient_iff.2 alice) (efficient_iff.2 bob)
  obtain ⟨c, le⟩ := exists_le_mul_log few
  refine ⟨⟨fun κ => Fintype.card (ι κ), π, by efficient, ppt⟩, 2 * c, fun κ => ?_⟩
  obtain ⟨rounds, views, outputs⟩ := runs κ
  let view {V Z : Type} (out : V → Z) (v : ((ι κ → V) × C κ) × T κ) :=
    (fun j => v.1.1 ((σ κ).symm j), View.mk (list κ fun i => out (v.1.1 i)) (tape κ v.1.2) (write κ v.2))
  refine ⟨by grind, fun S => (covers κ S).trans ⟨view S.outA, view S.outB, ?_, fun _ hw => ?_⟩⟩
  · dsimp only
    rw [Law.iid, ← Law.pi_map_comp (fun _ => S.views) (σ κ).symm.injective]
    exact Law.ext' fun φ => (S.views.iid (ι κ)).ex_congr fun s =>
      congrArg (Law.ex · _) (views (fun i => S.outA (s i).1) fun i => S.outB (s i).2)
  · obtain ⟨v, -, rfl⟩ := Law.mem_support_map.1 hw
    exact outputs (fun i => S.outA (v.1.1 i), v.1.2) (fun i => S.outB (v.2.1 i), v.2.2)

end Makes
end OTThreshold
