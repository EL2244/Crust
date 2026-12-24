import PRFDepth.Constructions.Attacks
import PRFDepth.PolyTime.Trees
import PRFDepth.Background.Growth
/-!
# One security proof for both models

The depth of a construction need not be a computable function of `n`, so we let the reduction read it from a string of advice.
Short advice gives a reduction in the paper's model. When the advice is just the length, we get a machine.
-/
noncomputable section
namespace PRFDepth
open Complexity Cryptography Shared Filter

variable {m : ℕ → ℕ} {G : Game m} [∀ n, Coded (G.Input n)] [∀ n, Coded (G.Output n)] {advice : ℕ → Tree} {c : ℕ}

/-- Given `advice k` at the length `k`, a machine exploits a quantity that is negligible only if the adversary fails. -/
def Game.ReducesWith (G : Game m) [∀ n, Coded (G.Input n)] [∀ n, Coded (G.Output n)] (advice : ℕ → Tree) (c : ℕ) : Prop :=
  ∃ Δ : G.World × ℕ → ℝ, Exploits (fun a => advice a.2) Δ (fun a => a.1) (fun a => a.2) ∧
    ∀ w, Negligible (fun k => Δ (w, k)) → ¬G.Breaks c w.oracle w.adversary

/-- What can be computed from the advice can be computed in every world. -/
theorem Game.inWorlds (G : Game m) {P : ℕ → ℕ} (h : PTime advice P) :
    PTime (fun a : G.World × ℕ => advice a.2) fun a => P a.2 := h.pull Prod.snd .self

/-- It is enough to exploit the adversary's advantage, up to a negligible error. -/
theorem Exploits.reducesWith {Δ : G.World × ℕ → ℝ} (h : Exploits (fun a => advice a.2) Δ (fun a => a.1) fun a => a.2)
    {δ : ℕ → ℝ} (hδ : Negligible δ) (le : ∀ᶠ n in atTop, ∀ w, G.advantage w.oracle n (w.adversary n) ≤ Δ (w, n) + δ n) :
    G.ReducesWith advice c :=
  ⟨Δ, h, fun w useless breaks => not_negligible_iff.2
    ⟨c, breaks.mp (le.mono fun _ le large => (large.trans (le w)).trans (le_abs_self _))⟩ (useless.add hδ)⟩

/-- The machine, with its random choice made from a string of fair coins. -/
theorem Game.ReducesWith.exists_test (h : G.ReducesWith advice c) (short : PBound enc fun k => (advice k).size) :
    ∃ (d : ℕ) (D : ∀ a : G.World × ℕ, Str (poly d a.2) → Str (m a.2) → Bool),
      OTime (ext (ext (fun a : G.World × ℕ => advice a.2) fun a => Str (poly d a.2)) fun p => Str (m p.1.2))
        (fun p => D p.1.1 p.1.2 p.2) (fun p => p.1.1.1.both) ∧
      ∀ w : G.World, G.Breaks c w.oracle w.adversary →
        ¬Negligible fun k => (unif _).ex fun coins => w.advantage k (D (w, k) coins) := by
  obtain ⟨Δ, ⟨B, hB, Z, _, μ, D, ⟨s, draw, hs, hdraw, drawn⟩, hD, advantage⟩, secure⟩ := h
  have small := short.pull (e' := fun a : G.World × ℕ => enc a.2) Prod.snd .self
  obtain ⟨P, ⟨d, hP⟩, le⟩ := exists_polyBounded ((hs.pbound.add hB.succ.pbound).pull_of_size id small)
  have fits (a) : s a ≤ poly d a.2 := (le_of_add_le_left (le a)).trans (hP _)
  have magnitude {δ : ℕ → ℝ} (h : Negligible δ) : Negligible fun k => |δ k| := by simpa only [negligible_def, abs_abs] using h
  refine ⟨d, fun a coins => D a (draw a fun i => coins (i.castLE (fits a))), by ptime, fun w breaks useless =>
    secure w (((magnitude useless).poly_mul (m := P) ⟨d, hP⟩).of_le (.of_forall fun k => ?_)) breaks⟩
  have loss : (B (w, k) + 1 : ℝ) ≤ P k := by exact_mod_cast le_of_add_le_right (le (w, k))
  have same := advantage (w, k)
  rw [drawn, ← law_comp (law_restrict (Fin.castLE_injective (fits (w, k)))), ex_law, div_eq_iff (by positivity)] at same
  rw [same, mul_comm, abs_mul, abs_of_pos (by positivity)]
  exact mul_le_mul_of_nonneg_right loss (abs_nonneg _)

/-! ## Without advice -/

theorem Game.ReducesWith.inPolyTime (h : G.ReducesWith enc c) (calls : Recognized enc G.Input) : G.ReducesInPolyTime c := by
  obtain ⟨d, D, hD, wins⟩ := h.exists_test .size
  let Run := Σ p : Σ a : G.World × ℕ, Str (poly d a.2), Str (m p.1.2)
  let input (p : Run) : ℕ × Point × Point := (p.1.1.2, ⟨_, p.1.2⟩, ⟨_, p.2⟩)
  have reads : OTime (fun p => enc (input p)) (fun p => D p.1.1 p.1.2 p.2) fun p => p.1.1.1.both :=
    hD.pull id ((PTree.self.fst.node PTree.self.snd.fst.snd).node PTree.self.snd.snd.snd)
  obtain ⟨M, time, computes, -⟩ := reads.exists_algorithm_of_short (.inl ⟨0, 0⟩) false
    (((PBound.const 1).add (psize_point (p := fun p : Run => p.1.1.1.oracle.answer ⟨0, 0⟩) (.const (m 0)))).add (.const 1))
    (.sum (by ptime) (.sigma (δ := fun _ => G.Input) .nat (calls.pull _ PTime.var)))
  refine ⟨⟨poly d, M, (PTime.self.poly d).polyTime, time⟩, fun f A breaks useless => wins ⟨f, A⟩ breaks ?_⟩
  have run (k coins y) : M.run (G.both f A) (k, ⟨poly d k, coins⟩, ⟨m k, y⟩) = D (⟨f, A⟩, k) coins y :=
    computes ⟨⟨(⟨f, A⟩, k), coins⟩, y⟩
  unfold Machine.advantage at useless
  simp only [run] at useless
  exact useless

/-! ## With short advice -/

/-- Whatever its code is, a computation in polynomial time is a tree of polynomial depth. -/
theorem inRounds_of_otime {α : Type} {e : α → Tree} {w : α → G.World} {D : α → Bool} (h : OTime e D fun a => (w a).both) :
    ∃ c, ∀ t : Tree, ∃ Φ, InRounds ((t.size + 1) ^ c) 1 (fun q : G.Call => q.length ≤ (t.size + 1) ^ c) Φ ∧
      ∀ a, e a = t → Φ (G.answers (w a).oracle (w a).adversary) = D a := by
  classical
  obtain ⟨R, needed, hR, ⟨c, few⟩, -, resolves⟩ := h
  obtain ⟨next, -, same⟩ := hR.exists_on_trees (.inl .nil)
  refine ⟨c, fun t => ?_⟩
  -- Starting from a table of answers, the tree asks the missing questions one by one.
  have finish (left : ℕ) (table : List (Tree × Tree)) :
      ∃ Φ, InRounds left 1 (fun q : G.Call => q.length ≤ (t.size + 1) ^ c) Φ ∧ ∀ a T, e a = t →
        answerTable (w a).both T = table → ((needed a).toFinset \ T.toFinset).card < left →
        Φ (G.answers (w a).oracle (w a).adversary) = D a := by
    induction left generalizing table with
    | zero => exact ⟨_, .const false, by simp⟩
    | succ left ih =>
      choose Φ rounds correct using ih
      by_cases asks : ∃ q : Point ⊕ Σ n, G.Input n, next (enc (t, table)) = .inl (enc q) ∧ (enc q).size ≤ (t.size + 1) ^ c
      · obtain ⟨q, asks, short⟩ := asks
        refine ⟨_, (inRounds_asBoth q short).bind fun y => rounds ((enc q, enc y) :: table), ?_⟩
        rintro a T rfl rfl missing
        rw [same (a, T)] at asks
        obtain ⟨q', mem, new, asks'⟩ := (resolves a T).resolve_left (by simp [asks])
        obtain rfl : q = q' := enc_injective (Sum.inl.inj (asks.symm.trans asks'))
        refine correct _ a (q :: T) rfl rfl (lt_of_lt_of_le (Finset.card_lt_card ⟨fun x => ?_, fun sub => ?_⟩)
          (Nat.le_of_lt_succ missing))
        · simp +contextual
        · simpa using @sub q (by simp [mem, new])
      · refine ⟨_, .const (decide (next (enc (t, table)) = .inr (enc true))), ?_⟩
        rintro a T rfl rfl -
        rw [same (a, T)] at asks ⊢
        have done := (resolves a T).resolve_right fun ⟨q, mem, _, h⟩ => asks ⟨q, h, by
          have := (size_le_size_answerTable (w a).both mem).trans (few a); omega⟩
        simp [done, enc_injective.eq_iff]
  obtain ⟨Φ, rounds, correct⟩ := finish ((t.size + 1) ^ c) []
  refine ⟨Φ, rounds, fun a code => correct a [] code rfl ?_⟩
  have := (length_lt_size_enc _).trans_le (few a)
  simp only [answerTable, List.length_map, code] at this
  simpa using (needed a).toFinset_card_le.trans_lt this

theorem Game.ReducesWith.reducesTo (h : G.ReducesWith advice c) (short : PBound enc fun k => (advice k).size)
    (hm : PTime advice m) : G.ReducesTo c (pseudorandomness m) := by
  obtain ⟨d, D, hD, wins⟩ := h.exists_test short
  obtain ⟨c, trees⟩ := inRounds_of_otime hD
  choose Φ rounds correct using trees
  obtain ⟨b, hb, coins⟩ : Bounded enc fun k => Str (poly d k) := .pi (.fin (PTime.self.poly d)) (.const F2)
  obtain ⟨b', hb', challenge⟩ : Bounded advice fun k => Str (m k) := .pi (.fin hm) (.const F2)
  obtain ⟨S, hS, le⟩ := exists_polyBounded (n := fun k => k)
    ((((short.add hb).add (hb'.pull_of_size (fun k => k) short)).add (.const 3)).pow c)
  let code (k) (ρ : Str (poly d k)) (y : Str (m k)) : Tree := .node (.node (advice k) (enc ρ)) (enc y)
  obtain ⟨R, polynomial, advantage⟩ := exists_reduction (G := G) (H := pseudorandomness m) (fun k => unif (Str (poly d k)))
    (fun k ρ y => Φ (code k ρ y)) hS fun k ρ y => by
      have fits : ((code k ρ y).size + 1) ^ c ≤ S k := (Nat.pow_le_pow_left (by
        have := And.intro (coins k ρ) (challenge k y); simp only [code, Tree.size]; omega) c).trans (le k)
      exact (rounds _).mono fits le_rfl fun _ h => h.trans fits
  refine ⟨R, polynomial, fun f A breaks useless => wins ⟨f, A⟩ breaks ?_⟩
  have run (k ρ y) : Φ (code k ρ y) (G.answers f A) = D (⟨f, A⟩, k) ρ y := correct _ ⟨⟨(⟨f, A⟩, k), ρ⟩, y⟩ rfl
  rw [funext (advantage f A)] at useless
  simp only [run] at useless
  exact useless

/-- Short advice tells the length `k`, and the values up to `k` of some polynomially bounded functions. -/
theorem exists_advice (functions : List (ℕ → ℕ)) (h : ∀ P ∈ functions, PolyBounded P) :
    ∃ advice : ℕ → Tree, (PBound enc fun k => (advice k).size) ∧ (PTime advice fun k => k) ∧
      ∀ P ∈ functions, PTime advice P ∧ PTime (ext advice fun _ => ℕ) fun p => P (min p.2 p.1) := by
  induction functions with
  | nil => exact ⟨enc, .size, .self, by simp⟩
  | cons P rest ih =>
    rw [List.forall_mem_cons] at h
    obtain ⟨old, short, length, others⟩ := ih h.2
    obtain ⟨Q, hQ, mono, le⟩ := h.1.exists_monotone
    let table (k : ℕ) := (List.range (k + 1)).map P
    let advice (k : ℕ) : Tree := .node (old k) (enc (table k))
    have first : PTree advice old := PTree.self.fst
    have second : PTime advice table := PTree.self.snd
    have length : PTime advice fun k => k := length.pull _ first
    have read : PTime (ext advice fun _ => ℕ) fun p => P (min p.2 p.1) :=
      (second.weaken.getD (PTime.var.minNat length.weaken) (.const 0)).congr fun p => by simp [table, Nat.lt_succ_iff]
    obtain ⟨b, hb, small⟩ := SmallIf.list (e := enc) PTime.self.succ.pbound (.le (pbound_comp hQ PTime.self.pbound))
    refine ⟨advice, (short.add (hb.of_le fun k => small k (table k) ⟨by simp [table], ?_⟩)).add (.const 1), length,
      List.forall_mem_cons.2 ⟨⟨(read.subst (f := fun k n => P (min n k)) length).congr (by simp), read⟩, fun P mem =>
        ⟨(others P mem).1.pull _ first, (others P mem).2.pull _ (first.ext_map fun _ => ℕ)⟩⟩⟩
    simpa [table] using fun n hn => (le n).trans (mono (Nat.le_of_lt_succ hn))

end PRFDepth
