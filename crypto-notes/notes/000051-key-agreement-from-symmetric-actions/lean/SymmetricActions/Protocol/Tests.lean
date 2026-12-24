import SymmetricActions.Protocol.Setup
import SymmetricActions.Objects
import SymmetricActions.Circuits
import Shared.Complexity.PolyTime.Machine.Circuit

/-! # An eavesdropper gives tests (Theorem 8.14 (c))

Each test turns its input into a card, simulates a session around this card, calls Eve once, and accepts if she finds the key. -/

noncomputable section
namespace SymmetricActions.Cards
open Equiv Complexity Cryptography
set_option synthInstance.maxSize 2000

/-- A circuit can sample a transcript with its key, and see whether Eve finds the key. -/
theorem exists_guessing_test {α : Type} {e : α → Tree} {X Y : α → Type} [∀ a, Coded (X a)] [∀ a, Bits (X a)]
    [∀ a, Coded (Idx (X a))] [∀ a, Coded (Y a)] [∀ a, Bits (Y a)] [∀ a, Coded (Idx (Y a))] (hX : PSpace e X) (hY : PSpace e Y)
    (short : Bounded e X) {sim : ∀ a, X a → Law (Y a × F2)} (h : PApprox (ext e X) fun p => sim p.1 p.2) {k : α → ℕ} (hk : PTime e k) :
    ∃ s, PBound e s ∧ ∀ a (Q : QuantumModel) (eve : Y a → Law F2) (S : ℝ), Q.Computes eve S →
      ∃ test : X a → Law F2, Q.Computes test (S + s a) ∧
        ∀ x, |(test x).pr (· = 1) - (sim a x).ex fun v => (eve v.1).mass v.2| ≤ 1 / 2 ^ k a := by
  obtain ⟨ν, hν, close⟩ := h.exists_sample hk.weaken
  obtain ⟨r, g, hr, hg, eq⟩ := PSample.common (f := fun a x => ν ⟨a, x⟩) hν short
  have uncurried : PTime (ext e fun a => X a × Str (r a)) fun p => g p.1 p.2.1 p.2.2 := hg⟪fun p => ⟨⟨p.1, p.2.1⟩, p.2.2⟩⟫
  obtain ⟨s₁, hs₁, sample⟩ := PTime.hasCirc (X := fun a => X a × Str (r a)) (Y := fun a => Y a × F2)
    (f := fun a p => g a p.1 p.2) uncurried (by polytime) (by polytime)
  obtain ⟨s₂, hs₂, select⟩ := PTime.hasCirc (e := e) (f := fun a (p : X a × Y a × F2) => p.2.1)
    (by polytime) (by polytime) (by polytime)
  obtain ⟨s₃, hs₃, compare⟩ := PTime.hasCirc (e := e) (f := fun a (p : (X a × Y a × F2) × F2) => p.2 + p.1.2.2 + 1)
    (by polytime) (by polytime) (by polytime)
  have lenX : PBound e fun a => len (X a) := hX.idx.pbound_card
  have lenY : PBound e fun a => len (Y a) := hY.idx.pbound_card
  refine ⟨_, (PBound.const 2000).mul ((((((hs₁.add hr.pbound).add hs₂).add hs₃).add lenX).add lenY).add (.const 1)),
    fun a Q eve S heve => ?_⟩
  have draws : HasRandomCirc (fun x => ν ⟨a, x⟩) (s₁ a + r a) := ⟨r a, by omega, _, (sample a).mono (by omega), eq a⟩
  refine ⟨_, ((QuantumModel.Computes.of_hasRandomCirc draws).bind ((heve.comp (select a)).map (compare a))).mono ?_, fun x => ?_⟩
  · have one : len F2 = 1 := Nat.card_unique (α := Unit)
    simp only [len_prod, one]
    push_cast
    linarith [(s₁ a + r a).cast_nonneg (α := ℝ), (s₂ a).cast_nonneg (α := ℝ), (s₃ a).cast_nonneg (α := ℝ),
      (len (X a)).cast_nonneg (α := ℝ), (len (Y a)).cast_nonneg (α := ℝ), Nat.cast_add (R := ℝ) (s₁ a) (r a)]
  · simp only [Law.pr_bind, Law.pr_map, (by decide : ∀ a b : F2, a + b + 1 = 1 ↔ a = b)]
    exact (close ⟨a, x⟩).abs_ex_sub_le (fun _ => Law.mass_nonneg ..) fun _ => Law.mass_le_one ..

/-- The card on which the point `u i` has the color `colors i`. -/
def paint {n k : ℕ} {X : Type} (colors : Fin k → Color n) (y : X) (u : Fin k → Fin n) : Card n X :=
  (y, fun l => {p | ∃ i, colors i = l ∧ u i = p}, ∅)

theorem paint_eq_shuffle {n k : ℕ} {X : Type} [MulAction (Perm (Fin n)) X] {colors : Fin k → Color n} {ρ : Claim n}
    (onto : ∀ l, l ∈ ρ ↔ ∃ i, colors i = l) (x : X) (g : Perm (Fin n)) (b : F2) :
    paint colors (g • x) (g ∘ fun i => endpoint (colors i) b) = shuffle g (face x ρ b) := by
  refine Prod.ext rfl (Prod.ext (funext fun l => Finset.ext fun p => ?_) (Finset.image_empty _).symm)
  by_cases mem : l ∈ ρ <;> simp [paint, shuffle_def, face, side, mem] <;> grind

/-- The pairs of a small claim can be listed, with repetitions, at exactly `k` places. -/
theorem exists_colors {n : ℕ} (pos : 0 < n) (k : ℕ) (ρ : Claim n) :
    ∃ colors : Fin k → Color n, ρ ≠ ∅ → ρ.card ≤ k → ∀ l, l ∈ ρ ↔ ∃ i, colors i = l := by
  by_cases h : ρ ≠ ∅ ∧ ρ.card ≤ k
  · have := (Finset.nonempty_of_ne_empty h.1).to_subtype
    obtain ⟨colors, onto⟩ := (Function.exists_surjective_iff (α := Fin k) (β := ρ)).2
      ⟨inferInstance, Function.Embedding.nonempty_of_card_le (by simpa using h.2)⟩
    exact ⟨(colors ·), fun _ _ l => ⟨fun mem => (onto ⟨l, mem⟩).imp fun _ => congrArg _, fun ⟨i, eq⟩ => eq ▸ (colors i).2⟩⟩
  · exact ⟨fun _ => (⟨0, pos⟩, ⟨0, pos⟩), fun ne le => absurd ⟨ne, le⟩ h⟩

section
variable {α : Type} {e : α → Tree} {n m N d k p : α → ℕ} {I J : α → Type} [∀ a, Fintype (I a)] [∀ a, DecidableEq (I a)]
  [∀ a, Coded (I a)] [∀ a, Fintype (J a)] [∀ a, DecidableEq (J a)] [∀ a, Coded (J a)] {A : Action}

theorem relabels_objects (hA : A.IsEfficient) (hn : PTime e n) : Relabels e n fun a => A.Object (n a) :=
  hA.ptime_smul hn.weaken PTime.var.fst PTime.var.snd

@[ptime] theorem bounded_objects (length : PTime e fun a => A.length (n a)) : Bounded e fun a => A.Object (n a) :=
  let ⟨b, hb, le⟩ : Bounded e fun a => Str (A.length (n a)) := by polytime
  ⟨b, hb, fun a x => le a x.1⟩

theorem papprox_simulate {P : ∀ a, J a → Program (n a) (I a) (m a)} {hint : ∀ a, Hint (n a) (I a) (J a × Fin (N a + 1))}
    {x : ∀ a, A.Object (n a)} {challenge : ∀ a, Card (n a) (A.Object (n a))} (hn : PTime e n)
    (hX : Relabels e n fun a => A.Object (n a)) (hm : PTime e m) (hI : Listed e I) (hJ : Listed e J) (hN : PTime e N) (hP : PTime e P)
    (hd : Listed e fun a => Fin (d a) → Fin (n a)) (runnable : ∀ a, Runnable (P a) (d a)) (hh : PTime e hint) (hx : PTime e x)
    (hc : PTime e challenge) :
    PApprox e fun a => (law (simulate (P a) (hint a) (x a) (challenge a))).map fun v => ((x a, v.1), v.2) := by
  let Coins (a) := GadgetCoins (n a) (I a) (m a) × SessionCoins (n a) (I a) (m a) (J a) (N a)
  have session := ptime_simulate (e := ext e Coins) (coins := fun q => q.2) hn.weaken (hX.pull _ ptree_ext) hm.weaken
    (hI.pull _ ptree_ext) (hJ.pull _ ptree_ext) hN.weaken hP.weaken (hd.pull _ ptree_ext) (fun q => runnable q.1) hh.weaken hx.weaken
    hc.weaken .var
  exact (PApprox.law (X := Coins) (f := fun a => simulate (P a) (hint a) (x a) (challenge a)) (by unfold Coins; polytime) session).map
    ((hx.weaken.pair PTime.var.fst).pair PTime.var.snd)

/-- A distinguisher, for programs, hints and colors that are given in polynomial time. -/
theorem exists_distinguisher {P : ∀ a, J a → Program (n a) (I a) (m a)} {hint : ∀ a, Hint (n a) (I a) (J a × Fin (N a + 1))}
    {colors : ∀ a, Fin (k a) → Color (n a)} (hA : A.IsEfficient) (hn : PTime e n) (hm : PTime e m) (hI : Listed e I)
    (hJ : Listed e J) (hN : PTime e N) (hP : PTime e P) (hd : Listed e fun a => Fin (d a) → Fin (n a))
    (runnable : ∀ a, Runnable (P a) (d a)) (length : PTime e fun a => A.length (n a)) (hk : PTime e k) (hp : PTime e p)
    (hh : PTime e hint) (hc : PTime e colors) :
    ∃ s, PBound e s ∧ ∀ a (Q : QuantumModel) eve (S : ℝ), Q.Computes eve S → ∃ test : Test A (n a) (k a),
      Q.Computes test (S + s a) ∧ ∀ x y u,
        |(test (x, y, u)).pr (· = 1) - score (P a) eve (hint a) x (paint (colors a) y u)| ≤ 1 / 2 ^ p a := by
  let Input (a) := A.Object (n a) × A.Object (n a) × (Fin (k a) → Fin (n a))
  have session := papprox_simulate (e := ext e Input) (x := fun q => q.2.1) (challenge := fun q => paint (colors q.1) q.2.2.1 q.2.2.2)
    hn.weaken (relabels_objects hA hn.weaken) hm.weaken (hI.pull _ ptree_ext) (hJ.pull _ ptree_ext) hN.weaken hP.weaken
    (hd.pull _ ptree_ext) (fun q => runnable q.1) hh.weaken PTime.var.fst (by unfold Input paint; polytime)
  obtain ⟨s, hs, test⟩ := exists_guessing_test (X := Input)
    (Y := fun a => A.Object (n a) × View (n a) (I a) (m a) (J a × Fin (N a + 1)) (A.Object (n a)))
    (sim := fun a input => (law (simulate (P a) (hint a) input.1 (paint (colors a) input.2.1 input.2.2))).map
      fun v => ((input.1, v.1), v.2)) (by unfold Input; polytime) (by polytime) (by unfold Input; polytime) session hp
  exact ⟨s, hs, fun a Q eve S heve => (test a Q eve S heve).imp fun _ h => ⟨h.1, fun x y u => h.2 (x, y, u)⟩⟩

end

/-- A circuit also knows the length of an object. -/
def clockWithLength (d : ℕ → ℕ) (A : Action) (n : ℕ) : Tree := .node (clock d n) (enc (A.length n))

/-- Short advice does not spoil a polynomial bound. -/
theorem exists_bound_of_advice {d : ℕ → ℕ} {A : Action} (hA : A.IsEfficient) {Advice : ℕ → Type} [∀ n, Coded (Advice n)]
    (short : Bounded (clock d) Advice) {s} (hs : PBound (ext (clockWithLength d A) Advice) s) :
    ∃ b, PBound (clock d) b ∧ ∀ a, s a ≤ b a.1 := by
  obtain ⟨b, hb, le⟩ := hs.exists_forall_le (short.pull (e' := clockWithLength d A) (fun n => n) PTree.self.fst)
  obtain ⟨c, hc⟩ := hA.short
  have size : PBound (clock d) fun n => (clockWithLength d A n).size :=
    (PBound.size.add (((ptime_degree.pbound.pow c).add (.const c)).of_le hc).size_enc_nat).add (.const 1)
  exact ⟨b, hb.pull_of_size (fun n => n) size, le⟩

namespace Setup
variable {d : ℕ → ℕ} (U : Setup d) {A : Action}

/-- Each distinguisher is a circuit, up to the precision `2 ^ (-p n)`. -/
theorem exists_test (hA : A.IsEfficient) {p : ℕ → ℕ} (hp : PTime (clock d) p) :
    ∃ s, PBound (clock d) s ∧ ∀ n, 0 < n → ∀ (Q : QuantumModel) eve (S : ℝ), Q.Computes eve S →
      ∀ k ≤ n, ∀ (hint : Hint n (U.I n) (U.Runs n)) (colors : Fin k → Color n),
        ∃ test : Test A n k, Q.Computes test (S + s n) ∧ ∀ x y u,
          |(test (x, y, u)).pr (· = 1) - score (U.program n) eve hint x (paint colors y u)| ≤ 1 / 2 ^ p n := by
  -- The advice consists of the hint and the colors, and of a point, which shows that there is one.
  let e := clockWithLength d A
  let Advice (n : ℕ) := Fin n × Hint n (U.I n) (U.Runs n) × Σ k : Fin (n + 1), Fin k → Color n
  have time : PTree (ext e Advice) fun a => clock d a.1 := PTree.self.fst.fst
  have hn : PTime (ext e Advice) fun a => a.1 := time.fst
  have length : PTime (ext e Advice) fun a => A.length a.1 := PTree.self.fst.snd
  have hk : PTime (ext e Advice) fun a => a.2.2.2.1.1 := PTime.var.snd.snd.sigmaFst.finVal
  have hint : PTime (ext e Advice) fun a => a.2.2.1 := PTime.var.snd.fst
  have colors : PTime (ext e Advice) fun a => a.2.2.2.2 := PTree.self.snd.snd.snd.snd
  obtain ⟨s, hs, test⟩ := exists_distinguisher (P := fun a : Σ n, Advice n => U.program a.1) hA hn (U.ptime_m.pull _ time)
    (U.listedI.pull _ time) (U.listedJ.pull _ time) (U.ptime_runs.pull _ time) (U.ptime_program.pull _ time)
    (U.listed_images.pull _ time) (fun a => U.runnable _ a.2.1.pos) length hk (hp.pull _ time) hint colors
  have short : Bounded (clock d) Advice := by
    unfold Advice; polytime [U.listedI, U.listedJ, U.ptime_runs]
  obtain ⟨b, hb, le⟩ := exists_bound_of_advice hA short hs
  refine ⟨b, hb, fun n pos Q eve S heve k hk hint colors => ?_⟩
  obtain ⟨test, computes, close⟩ := test ⟨n, ⟨0, pos⟩, hint, ⟨k, Nat.lt_succ_of_le hk⟩, colors⟩ Q eve S heve
  exact ⟨test, computes.mono (by gcongr; exact le _), close⟩

/-- **If all the claims of a satisfying set look true, and the conclusion is false, then Eve has little advantage.** -/
theorem exists_tests (hA : A.IsEfficient) :
    ∃ B, PBound (clock d) B ∧ ∀ n, 0 < n → ∀ (Q : QuantumModel) eve (S : ℝ), Q.Computes eve S →
      ∀ k ≤ n, ∀ j (Λ : Claim n → Prop), (∀ ρ, Λ ρ → ρ.card ≤ k) → (U.program n j).premise.SatisfiedBy Λ →
        ∃ tests : List (Test A n k), tests.length ≤ B n ∧ (∀ test ∈ tests, Q.Computes test (S + B n)) ∧
          ∀ x (γ : ℝ), 0 ≤ γ → active (U.program n) x j → (∀ ρ, Λ ρ → LooksTrue tests γ x ρ) →
            ((U.protocol n).acting (A.Object n)).advantage x eve ≤ B n * γ + 1 / 2 ^ (n + 1) := by
  let steps (n : ℕ) := (U.runs n + 1) * Fintype.card (Leaf n (U.I n) × F2)
  have hsteps : PTime (clock d) steps := by polytime [U.ptime_runs, U.listedI]
  obtain ⟨s, hs, exists_test⟩ := U.exists_test hA (p := fun n => steps n + (n + 3)) (hsteps.addNat (by polytime))
  refine ⟨fun n => 4 * steps n + s n, ((PBound.const 4).mul hsteps.pbound).add hs, ?_⟩
  rintro n pos Q eve S heve k le j Λ small ⟨c, hc, support⟩
  choose test size close using exists_test n pos Q eve S heve k le
  choose colors onto using fun e => exists_colors pos k ((U.program n j).premise.claim e)
  refine ⟨(allOf _).map fun h => test (hintOf j c h) (colors h.1.1), ?_, ?_, fun x γ nonneg active looks => ?_⟩
  · refine le_trans (le_of_eq ?_) (Nat.le_add_right ..)
    rw [List.length_map, length_allOf, Nat.card_eq_fintype_card, Fintype.card_prod]
    simp only [steps, Fintype.card_prod, Fintype.card_fin, ZMod.card]
    ring
  · exact List.forall_mem_map.2 fun _ _ => (size ..).mono (by gcongr; exact Nat.le_add_left ..)
  let ε : ℝ := 1 / 2 ^ (steps n + (n + 3))
  refine ((U.runnable n pos).advantage_le (U.fair n) active hc eve (γ := γ + 2 * ε) fun h => ?_).trans ?_
  · intro accepts
    by_cases same : c h.1.1 = 0 ∨ (U.program n j).premise.claim h.1.1 = ∅
    · have eq : accepts (c h.1.1 + h.1.2) = accepts h.1.2 := by
        obtain zero | empty := same
        · rw [zero, zero_add]
        · simp only [accepts, empty, face, show ∀ b, side (∅ : Claim n) b = fun _ => ∅ from fun _ => rfl]
      rw [eq, sub_self, abs_zero]
      positivity
    rw [not_or] at same
    have mem := (support _ same.1).resolve_left same.2
    have onto := onto _ same.2 (small _ mem)
    have near (b) : |acceptance (test (hintOf j c h) (colors h.1.1)) x x (fun i => endpoint (colors h.1.1 i) b) - accepts b| ≤ ε :=
      Law.abs_ex_sub_le_const _ fun g => paint_eq_shuffle onto x g b ▸ close ..
    have gap := (looks _ mem _ (List.mem_map_of_mem (mem_allOf h)) (fun i => endpoint (colors h.1.1 i) 0)
      (fun i => endpoint (colors h.1.1 i) 1) fun i => (onto _).2 ⟨i, rfl⟩).le
    have any (b b') : |accepts b - accepts b'| ≤ γ + 2 * ε := by
      simp only [abs_le] at near gap ⊢
      obtain rfl | rfl := F2.eq_zero_or_one b <;>
        obtain rfl | rfl := F2.eq_zero_or_one b' <;>
        constructor <;> linarith [(near 0).1, (near 0).2, (near 1).1, (near 1).2, gap.1, gap.2]
    exact any ..
  calc _ = steps n * γ + (steps n * (2 * ε) + 2 / 2 ^ (n + 3)) := by simp only [steps]; push_cast; ring
    _ ≤ (4 * steps n + s n : ℕ) * γ + (2 ^ steps n * (2 * ε) + 2 / 2 ^ (n + 3)) := by
      gcongr
      · omega
      · exact_mod_cast Nat.lt_two_pow_self.le
    _ = _ := by simp only [ε, pow_add]; congr 1; field_simp; norm_num

end Setup
end SymmetricActions.Cards
