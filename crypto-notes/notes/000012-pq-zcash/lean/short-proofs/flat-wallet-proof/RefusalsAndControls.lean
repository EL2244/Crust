import RefusalAwareCompleteness
import FlatWalletRowShapes
import BadEventBounds

/-! The verifier's refusals are rare; the games tell a true statement from a false one at the running example. -/
open Polynomial Finset Module
namespace SampledLists
open UniformProbability (Pr Pr_mono Pr_false)
namespace Pt
/-- Restoring states helps: against one fair coin, n moves win with probability 1 - 2^(-n). -/
theorem sr_attains (ε : ℚ) : ∀ (n : ℕ) (L : List (Pt Prop)), (∀ a, ret a ∈ L → a) →
    round ε Unit Bool inferInstance (fun _ c => ret (c = true)) ∈ L → SRVal id L n (1 - 1 / 2 ^ n)
  | 0, L, h, _ => by
    convert SRVal.stop (P := id) (L := L) (n := 0)
    rw [if_neg fun ⟨a, b, c⟩ => c (h a b)]; norm_num
  | n + 1, L, h, m => by
    convert SRVal.move () (fun c : Bool => if c then 1 - 1 / 2 ^ n else 1) m fun c => ?_ using 1
    · simp [Ex]; ring
    · cases c
      · have := SRVal.stop (P := id) (L := ret (false = true) :: L) (n := n)
        rwa [if_pos ⟨_, List.mem_cons_self, by simp⟩] at this
      · refine sr_attains ε n _ (fun a e => ?_) (List.mem_cons_of_mem _ m)
        rcases List.mem_cons.1 e with e | e
        · cases e; rfl
        · exact h a e

/-- three trees of one shape whose leaves exclude each other; the labels of the last two add up to less than 1 -/
inductive Clash : Pt Prop → Pt Prop → Pt Prop → Prop
  | ret {a b c : Prop} : (a → b → ¬ c) → Clash (ret a) (ret b) (ret c)
  | round {ε₁ ε₂ ε₃ M C fin k₁ k₂ k₃} : ε₂ + ε₃ < 1 → Nonempty C → (∀ m c, Clash (k₁ m c) (k₂ m c) (k₃ m c)) →
      Clash (round ε₁ M C fin k₁) (round ε₂ M C fin k₂) (round ε₃ M C fin k₃)
lemma Clash.not {t₁ t₂ t₃} (h : Clash t₁ t₂ t₃) : Wins id t₁ → Holds id t₂ → ¬ Holds id t₃ := by
  induction h with
  | ret h => rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; exact h a b c
  | @round _ _ _ _ C fin _ _ _ e n _ ih =>
    intro a b c
    cases a with | round m a => ?_
    cases b with | round b1 b2 b3 => ?_
    cases c with | round c1 c2 c3 => ?_
    have k := (PinProtocolCounts.Pr_or (b2 m) (c2 m)).trans_lt e
    obtain ⟨x, hx⟩ : ∃ x, ¬ (b1 m x ∨ c1 m x) := not_forall.1 fun z => by
      rw [show (fun x => b1 m x ∨ c1 m x) = fun _ => True from funext fun x => eq_true (z x)] at k
      simp [Pr] at k
    exact ih m x (a x) (b3 m x fun z => hx (.inl z)) (c3 m x fun z => hx (.inr z))
/-- all labels are below 1/2 and no set of challenges is empty -/
inductive Small {α : Type} : Pt α → Prop
  | ret {a} : Small (ret a)
  | round {ε M C fin k} : ε + ε < 1 → Nonempty C → (∀ m c, Small (k m c)) → Small (round ε M C fin k)
lemma Small.bind {α β : Type} {t : Pt α} {f : α → Pt β} (h : Small t) (hf : ∀ a, Small (f a)) : Small (t.bind f) := by
  induction h with
  | ret => exact hf _
  | round a b _ ih => exact .round a b ih
lemma Small.clash {α : Type} {t : Pt α} (h : Small t) {f g k : α → Pt Prop} (hf : ∀ a, Clash (f a) (g a) (k a)) :
    Clash (t.bind f) (t.bind g) (t.bind k) := by
  induction h with
  | ret => exact hf _
  | round a b _ ih => exact .round a b ih
end Pt

namespace BuiltInstances
open Pt MaskedFront FlatSoundness Fold PinProtocolCounts
variable {F K G Row Z I X U ι J Ω : Type} [Field F] [Fintype F] [Field K] [Fintype K] [Algebra Z2 F]
  [Algebra Z2 K] [Algebra F K] [IsScalarTower Z2 F K] [Fintype G] [DecidableEq G] [Fintype Row]
  [DecidableEq Row] [Fintype Z] [DecidableEq Z] [Fintype I] [Fintype U] [DecidableEq U] [Fintype ι]
  [DecidableEq ι] [Fintype J] [DecidableEq J] [Fintype Ω] {l hc m n r q lh : ℕ}
lemma iter_nz {ε M} (h : 1 / (Fintype.card K : ℚ) ≤ ε) : ∀ l u (v : K), Holds (fun o => ∀ b, o.1 b ≠ 0) (iter ε M l u v)
  | 0, _, _ => .ret fun b => b.elim0
  | l + 1, _, _ => .round (fun _ x => x = 0) (fun _ => (Pr_one fun _ _ a b => a.trans b.symm).trans h)
      fun _ _ e => (iter_nz h l _ _).bind fun _ k => .ret (Fin.cases e k)
lemma runs_ok {W H : Type} [AddCommGroup W] [Module K W] [AddCommGroup H] [Module K H]
    {Ls : ℕ → FlatSoundness.Lay K W H l} (h' : ∀ i, 0 ≤ (Ls i).εt) :
    ∀ d s, s.ok → Holds (fun s => s.ok) (FlatSoundness.runs Ls d s)
  | 0, _, k => .ret k
  | d + 1, _, k => Holds.bind (P := fun s => s.ok) ((iter_triv (by positivity) _ _ _).bind fun _ _ =>
      (iter_nz (by gcongr; norm_num) _ _ _).bind fun _ z => .round (fun _ _ => False)
        (fun _ => (Pr_false (by simp)).trans_le (h' d)) fun _ _ _ => .ret ⟨k, z⟩) (runs_ok h' d)
lemma small_iter {ε M} (h : ε + ε < 1) : ∀ l u (v : K), Small (iter ε M l u v)
  | 0, _, _ => .ret
  | l + 1, _, _ => .round h inferInstance fun _ _ => (small_iter h l _ _).bind fun _ => .ret
lemma small_draws {ε g} (h : ε + ε < 1) : ∀ n, Small (draws K ε g n)
  | 0 => .ret
  | n + 1 => .round h inferInstance fun _ _ => (small_draws h n).bind fun _ => .ret
lemma small_runs {W H : Type} [AddCommGroup W] [Module K W] [AddCommGroup H] [Module K H]
    {Ls : ℕ → FlatSoundness.Lay K W H l} (h : 2 / (Fintype.card K : ℚ) + 2 / Fintype.card K < 1)
    (h' : ∀ i, (Ls i).εt + (Ls i).εt < 1) : ∀ d s, Small (FlatSoundness.runs Ls d s)
  | 0, _ => .ret
  | d + 1, _ => Small.bind ((small_iter h _ _ _).bind fun _ => (small_iter h _ _ _).bind fun _ =>
      .round (h' d) inferInstance fun _ _ => .ret) (small_runs h h' d)

variable (S : Shape F K G Row Z I (Fin r) X U l hc m n) (ka : Basis (Fin 4) F K) (A : Fin q → Finset F)
  (r4 : Rows4 r lh)
variable (ι) in
open Classical in
/-- the tree of fl and of fl_complete, with the guard gd, the label εζ and the sentence at the leaf left open -/
noncomputable def flTree (ξ a : Ω → J → K) (a0 : ℕ) (gd : Prop → Prop) (εp εζ εg εQ : ℚ)
    (cl : X → Prop → Prop → Prop) : Pt Prop :=
  let D := S.fd ξ (fun ω j i => a ω j ^ (i.1 / 4) * ka ⟨i.1 % 4, by omega⟩)
    fun Q : ∀ s, A s => univ.image fun s => (Q s).1
  D.xp.ytree ι (ka.coord 0) (fun Q s => (Q s).1) r4.dig
    (r4.Bx D.xp fun ω j i => a ω j ^ (i / 4) * ka ⟨i % 4, by omega⟩) (fun s => gd s.1.ok)
    (4 * 2 ^ m * n + (q + 1) - 1) a0 εp εζ εg εQ (q / Fintype.card K) (6 / Fintype.card K)
    fun st good acc _ => cl st good acc

/-- Whatever the prover sends, the guard of fl_complete fails only on bad sets: density 2^(-64) at ζ, and within the
labels 2/|K| and 6/|K| at the rounds that refuse the challenge 0. -/
theorem fl_refusals (ξ a : Ω → J → K) (a0 : ℕ) :
    Holds id (flTree ι S ka A r4 ξ a a0 id 0 (1 / 2 ^ 64) 0 0 fun _ good _ => good) := by
  classical
  have z : ∀ {C : Type} [Fintype C] {ε : ℚ}, 0 ≤ ε → Pr (fun _ : C => False) ≤ ε := fun h =>
    (Pr_false (by simp)).trans_le h
  refine .round _ (fun _ => z le_rfl) fun _ _ _ => .round _ (fun _ => z le_rfl) fun _ _ _ =>
    Holds.bind (P := fun s => s.1.ok) (Holds.bind (P := fun s => s.ok)
      ((draws_triv (ε := 10 / _) (by positivity) _ _).1.bind fun _ _ => .round (ε := 4 / _) _
        (fun _ => z (by positivity)) fun _ _ _ =>
        (runs_ok (fun _ => show (0 : ℚ) ≤ 4 / _ by positivity) _ _ trivial).bind fun _ k =>
          (iter_nz (by gcongr; norm_num) _ _ _).bind fun _ k1 => (iter_nz (by gcongr; norm_num) _ _ _).bind
            fun _ k2 => .ret ⟨k, k1, k2⟩)
      fun _ k => (iter_triv (ε := 1 / _) (by positivity) _ _ _).bind fun _ _ => .ret k) fun s k =>
    .round (fun _ ζ => ζ ∉ Aset K) (fun _ => ?_) fun h ζ hζ => ?_
  · have c := A_card S.hF S.hK
    have e := card_filter_add_card_filter_not (s := (univ : Finset K)) fun ζ => ζ ∈ Aset K
    rw [filter_univ_mem, card_univ, cardK S.hF S.hK] at e
    unfold Pr
    rw [cardK S.hF S.hK, div_le_div_iff₀ (by positivity) (by positivity)]
    have : #{ζ : K | ζ ∉ Aset K} ≤ 2 ^ 64 := by omega
    refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le_of_eq_of_le (by congr) this)) (by positivity)) ?_
    norm_num
  · split_ifs with hz
    swap
    · exact absurd hz hζ
    exact .round _ (fun _ => z le_rfl) fun _ _ _ => .round _ (fun _ => z le_rfl) fun _ _ _ =>
      .round _ (fun _ => z (by positivity)) fun _ _ _ => (iter_nz (by gcongr; norm_num) _ _ _).bind
        fun _ e => .ret ⟨k, e⟩

/-- The running example: J = 9, 32 components, 174 rows, 23·2^16 points, 12 strata, 201 samples, agreement 2,582.
There is a shape (all gates zero, one public word) and a domain that meet the hypotheses of flat_j9_q12_p201. The
statement true has no witness, so by that theorem it is accepted with probability at most 2^(-132) a move. The
statement false has one, and the same tree with "the verifier rejects false" at the leaf has no bad sets within the labels. -/
theorem running_example (hF : finrank Z2 F = 32) (hK : finrank F K = 4) :
    ∃ (S : Shape F K Unit Unit Unit (Fin (finrank Z2 K)) (Fin 174) Bool (Fin (finrank Z2 K)) 11 10 5 9)
      (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (A : Fin 12 → Finset F) (ka : Basis (Fin 4) F K) (r4 : Rows4 174 4),
      Fintype.card ι = 1507328 ∧ (Pairwise fun s s' => Disjoint (A s) (A s')) ∧
      (∀ s, (A s).card = if s.1 < 11 then 2 ^ 17 else 2 ^ 16) ∧
      (∀ st i, let t := (S.τ st).T i
        t.A = 0 ∧ t.B = 0 ∧ t.tg = 0 ∧ t.C = 0 ∧ t.ow = 0 ∧ t.ga = 0 ∧ t.gb = 0 ∧ t.gr = 0 ∧ t.gc = 0) ∧
      (∀ om, ¬ (S.τ true).Rel (S.bits om) om) ∧ (∃ om, (S.τ false).Rel (S.bits om) om) ∧
      ¬ Holds id (flTree ι S ka A r4 (fun (ω : Fin 201 → Aset K × K) j => (ω j).1.1) (fun ω j => (ω j).2) 2582
        (fun _ => True) (1 / 2 ^ 132) ((8 * 9 + 2 : ℕ) / Fintype.card K) (1 / 2 ^ 125) (1 / 2 ^ 110)
        fun st good acc => good → st = false → ¬ acc) := by
  classical
  have : Module.Finite Z2 K := Module.Finite.of_finite
  have : Module.Finite F K := Module.Finite.of_finite
  obtain ⟨et, het⟩ := et_ex hF hK
  obtain ⟨x, hx⟩ := powers_ex (K := K)
  obtain ⟨nm⟩ : Nonempty (Nm 11 6 ↪ Fin 12 × Fin 8) := Function.Embedding.nonempty_of_card_le (by simp)
  have p : Fin 174 × Fin (2 ^ 5) × Fin 9 := (0, 0, 0)
  let S : Shape F K Unit Unit Unit (Fin (finrank Z2 K)) (Fin 174) Bool (Fin (finrank Z2 K)) 11 10 5 9 :=
    ⟨hF, hK, finBasis _ _, et, het, by norm_num, 4, fun _ => p, ⟨6, 12, 7, nm, fun _ =>
      ⟨10, 3, fun _ _ => true, 0, 0, 0, 0, 0, by simp, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, _, hx, 0, fun _ => p,
      fun _ => none, fun _ => true, 0, 0, 0, fun _ => rfl, fun _ => rfl, fun _ => (p, p), fun _ => (p, p)⟩,
      fun st _ _ => if st then 1 else 0, fun _ _ => none⟩
  let ι := Σ s : Fin 12, Fin (if s.1 < 11 then 2 ^ 17 else 2 ^ 16)
  have hι : Fintype.card ι = 1507328 := by
    rw [Fintype.card_sigma]; simp only [Fintype.card_fin]; decide +kernel
  obtain ⟨e⟩ : Nonempty (ι ↪ F) := Function.Embedding.nonempty_of_card_le (by rw [hι, cardF hF]; norm_num)
  let A : Fin 12 → Finset F := fun s => univ.map ((Function.Embedding.sigmaMk s).trans e)
  have hA : ∀ s, (A s).card = if s.1 < 11 then 2 ^ 17 else 2 ^ 16 := fun s => by
    rw [card_map, card_univ, Fintype.card_fin]
  have nA : ∀ s, Nonempty (A s) := fun s => (card_pos.1 (by rw [hA]; split_ifs <;> norm_num)).to_subtype
  have nι : Nonempty ι := Fintype.card_pos_iff.1 (by rw [hι]; norm_num)
  have nK : Nonempty (Aset K) := ⟨⟨et, het⟩⟩
  let ka := finBasisOfFinrankEq F K hK
  let r4 : Rows4 174 4 := ⟨176, by norm_num, by norm_num⟩
  have w : ∀ om, (S.τ false).Rel (S.bits om) om := fun om => ⟨⟨fun _ _ _ => rfl, fun c j => by
      rw [HonestLayersModel.gl0 (S.τ false) fun _ => ⟨rfl, rfl, rfl⟩]; exact dvd_zero _⟩,
      fun _ _ => ⟨fun _ _ => rfl, fun _ => rfl⟩⟩
  refine ⟨S, ι, inferInstance, inferInstance, A, ka, r4, hι, fun s s' n => disjoint_left.2 fun u a b => ?_, hA,
    fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    fun om h => zero_ne_one ((h.2 0 (by norm_num)).2 fun _ => true), ⟨0, w 0⟩, ?_⟩
  · obtain ⟨i, -, rfl⟩ := mem_map.1 a
    obtain ⟨j, -, z⟩ := mem_map.1 b
    exact n (congrArg Sigma.fst (e.injective z)).symm
  have c := cardK hF hK
  have sm : ∀ j : ℚ, j ≤ 100 → j / Fintype.card K + j / Fintype.card K < 1 := fun j h => by
    rw [c, ← add_div, div_lt_one (by positivity)]; norm_num; linarith
  refine Clash.not ?_ (fl_complete S ka A r4 (ξ := fun (ω : Fin 201 → Aset K × K) j => (ω j).1.1)
    (a := fun ω j => (ω j).2) (a0 := 2582) (e1 := 0) (e2 := 0) (e3 := 0) (e4 := 0) (e5 := 0)
    (fun ω j g g0 d => A_gen hF hK (ω j).1.2 g g0 (by omega)) (by norm_num) e
    (fun s u a => let ⟨_, _, z⟩ := mem_map.1 a; ⟨_, z⟩) false 0 (fun i => ?_) (fun i c => ?_) ?_ ?_)
    (fl_refusals (ι := ι) S ka A r4 (fun (ω : Fin 201 → Aset K × K) j => (ω j).1.1) (fun ω j => (ω j).2) 2582)
  · refine .round (by norm_num) inferInstance fun _ _ => .round (by norm_num) inferInstance fun _ _ =>
      Small.clash (Small.bind ((small_draws (sm 10 (by norm_num)) _).bind fun _ =>
        .round (sm 4 (by norm_num)) inferInstance fun _ _ =>
        (small_runs (sm 2 (by norm_num)) (fun _ => sm 4 (by norm_num)) _ _).bind fun _ =>
          (small_iter (sm 2 (by norm_num)) _ _ _).bind fun _ => (small_iter (sm 2 (by norm_num)) _ _ _).bind
            fun _ => .ret) fun _ => (small_iter (sm 1 (by norm_num)) _ _ _).bind fun _ => .ret) fun _ =>
      .round (by rw [c]; norm_num) inferInstance fun _ _ => ?_
    split_ifs
    · exact .round (by norm_num) inferInstance fun _ _ => .round (by norm_num) inferInstance fun _ _ =>
        .round (sm _ (by norm_num)) inferInstance fun _ _ => (small_iter (sm 6 (by norm_num)) _ _ _).clash
          fun _ => .ret fun a b z => z ⟨trivial, b.2⟩ (a b).1 (a b).2
    · exact .ret fun _ b => b.elim
  · simp [asmX]
  · simp only [Pi.zero_apply, natDegree_zero]; exact (by norm_num : 4 * 9 - 1 + 0 ≤ 8 * 9 - 1)
  · exact w _
  · simp [FD.del, FD.sym]
end BuiltInstances
end SampledLists
#print axioms SampledLists.Pt.sr_attains
#print axioms SampledLists.BuiltInstances.fl_refusals
#print axioms SampledLists.BuiltInstances.running_example
