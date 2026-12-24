import Shared.Complexity.Machines.Halting
import Shared.Complexity.Machines.Space
import Shared.Complexity.Machines.Time
import Shared.Complexity.Machines.Universal

/-! PSPACE is what the calculus of polynomial space decides. Its closure properties follow, and a normal form: iterating
one easy map on strings of a fixed length. -/

noncomputable section

namespace Complexity

universe u

theorem PBound.exists_le_length_pow {n : List Bool → ℕ} (h : PBound enc n) : ∃ c, ∀ x, n x ≤ (x.length + 2) ^ c := by
  obtain ⟨c, hc⟩ := h
  refine ⟨2 * c, fun x => (hc x).trans ?_⟩
  have : (enc x).size ≤ 4 * x.length + 1 := Tree.size_ofBits_le x
  rw [pow_mul]
  exact Nat.pow_le_pow_left (by rw [show (x.length + 2) ^ 2 = x.length ^ 2 + 4 * x.length + 4 by ring]; omega) c

namespace TuringMachine

variable {α : Type u} {e : α → Tree}

/-- `t` steps within a window of `s` cells on each side and with room for `o` bits of output. -/
def boundedRun (M : TuringMachine) (x : List Bool) (s o t : ℕ) : M.Snapshot x.length s o :=
  (Snapshot.step x)^[t] ((M.run x 0).snapshot x.length s o)

theorem Outputs.boundedRun {M : TuringMachine} {x y : List Bool} {s o t : ℕ} (h : M.Outputs x y t) (space : M.UsesSpace x s)
    (short : y.length ≤ o) : (M.boundedRun x s o t).2.1 = y := by
  have eq (u) (hu : u ≤ t) : M.boundedRun x s o u = (M.run x u).snapshot x.length s o := by
    induction u with
    | zero => rfl
    | succ u ih =>
      rw [TuringMachine.boundedRun, Function.iterate_succ_apply', ← TuringMachine.boundedRun, ih (by omega), Snapshot.step,
        config_snapshot_run (fun v _ => space v) ((M.output_prefix x (Nat.le_of_succ_le hu)).length_le.trans (h.2 ▸ short))]
      rfl
  rw [eq t le_rfl]
  exact (congrArg (List.take o) h.2).trans (List.take_of_length_le short)

theorem UMachine.boundedRun {M : α → TuringMachine} {x : α → List Bool} {s o m : α → ℕ} (hM : UMachine e M) (hx : PTime e x)
    (hs : PTime e s) (ho : PTime e o) (hm : PTime e m) : SpaceFun e fun a => ((M a).boundedRun (x a) (s a) (o a) (2 ^ m a)).2.1 :=
  let ⟨_, hb, le⟩ := hM.bounded_snapshot hx.length hs ho
  (SpaceFun.iterate_two_pow (β := fun a => (M a).Snapshot (x a).length (s a) (o a)) (next := fun a => Snapshot.step (x a))
    ((hM.pull _ ptree_ext).snapshot_step hx.weaken hs.weaken ho.weaken .var).space hm
    ((hM.run_zero (x := x)).snapshot hM hx.length hs ho).space hb fun _ _ => le _ _).map (fun _ p => p.2.1) PTime.var.snd.subtypeVal

/-- The number of bits that a clock needs. -/
theorem exists_clock (M : TuringMachine) : ∃ c, ∀ x y t s m, M.Outputs x y t → M.UsesSpace x s →
    x.length + 1 + c * (s + 1) ≤ m → M.Outputs x y (2 ^ m) :=
  let ⟨c, hc⟩ := M.exists_time_of_space
  ⟨c, fun x _ _ _ _ h space le => (hc _ _ _ _ h space).mono <|
    ((Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := x.length + 1))).trans_eq (pow_add ..).symm).trans
      (Nat.pow_le_pow_right two_pos le)⟩

/-- The output of a machine that halts in polynomial space. -/
theorem spaceFun_of_outputs {M : TuringMachine} {x y : α → List Bool} {s : α → ℕ} (hx : PTime e x) (hs : PBound e s)
    (hy : PBound e fun a => (y a).length) (h : ∀ a, (∃ t, M.Outputs (x a) (y a) t) ∧ M.UsesSpace (x a) (s a)) :
    SpaceFun e y := by
  obtain ⟨S, hS, le⟩ := hs.exists_ptime
  obtain ⟨o, ho, short⟩ := hy.exists_ptime
  obtain ⟨c, hc⟩ := M.exists_clock
  refine ((UMachine.const M).boundedRun hx hS ho (hx.length.succ.addNat ((PTime.const c).mulNat hS.succ))).congr fun a => ?_
  obtain ⟨⟨t, out⟩, space⟩ := h a
  exact ((hc _ _ _ _ _ out (space.mono (le a)) le_rfl).boundedRun (space.mono (le a)) (short a)).symm

end TuringMachine

open TuringMachine

variable {L : Lang}

theorem mem_PSPACE_iff : L ∈ PSPACE ↔ SpaceDec enc (· ∈ L) := by
  classical
  constructor
  · rintro ⟨k, M, c, h⟩
    have out : SpaceFun enc fun x => [decide (x ∈ L)] := spaceFun_of_outputs .self
      (((PBound.const c).mul (PTime.self.length.pbound.pow k)).add (.const c)) (.const 1) h
    exact (out.test (fun _ y => y = [true]) (.eq .var (.const _))).congr fun x => by simp
  · intro h
    obtain ⟨t, b, hb, ev⟩ := SpaceFun.map h (fun _ b => [b]) (.cons .var .nil)
    obtain ⟨M, c, _, space⟩ := t.exists_machine
    obtain ⟨k, hk⟩ := ((PBound.const c).mul hb).exists_le_length_pow
    exact ⟨k, M, 3 ^ k, fun x => (space _ _ _ (ev x)).imp_right (·.mono ((hk x).trans (add_two_pow_le ..)))⟩

/-- Calling a language of PSPACE. -/
theorem spaceDec_mem {α : Type u} {e : α → Tree} {x : α → List Bool} (h : L ∈ PSPACE) (hx : PTime e x) :
    SpaceDec e fun a => x a ∈ L := (mem_PSPACE_iff.1 h).pull x hx

theorem P_subset_PSPACE : P ⊆ PSPACE := fun _ h => mem_PSPACE_iff.2 (mem_P_iff.1 h).pdec.space

theorem co_PSPACE : co PSPACE = PSPACE := Set.ext fun L =>
  ⟨fun h => mem_PSPACE_iff.2 (((mem_PSPACE_iff (L := Lᶜ)).1 h).not.congr fun _ => by simp),
    fun h => (mem_PSPACE_iff (L := Lᶜ)).2 (mem_PSPACE_iff.1 h).not⟩

theorem withWitness_subset_PSPACE {C : Set Lang} (sub : C ⊆ PSPACE) : withWitness C ⊆ PSPACE := fun _ ⟨V, hV, c, h⟩ =>
  mem_PSPACE_iff.2 ((SpaceDec.ex (r := fun (x : List Bool) w => encode (x, w) ∈ V)
    (spaceDec_mem (sub hV) (PTime.self.weaken.pair .var).encode) (PTime.self.length.poly c)).congr h)

theorem NP_subset_PSPACE : NP ⊆ PSPACE := withWitness_subset_PSPACE P_subset_PSPACE

theorem PH_subset_PSPACE : PH ⊆ PSPACE := by
  have level (k : ℕ) : SigmaP k ⊆ PSPACE := by
    induction k with
    | zero => exact P_subset_PSPACE
    | succ k ih => exact withWitness_subset_PSPACE fun L h => co_PSPACE.subset (ih h)
  exact fun _ ⟨k, h⟩ => level k h

theorem KarpReduces.mem_PSPACE {K : Lang} (red : L ≤ₚ K) (h : K ∈ PSPACE) : L ∈ PSPACE :=
  let ⟨_, hf, iff⟩ := red
  mem_PSPACE_iff.2 ((spaceDec_mem h hf.ptime).congr iff)

theorem PWith_subset_PSPACE {C : Set Lang} (sub : C ⊆ PSPACE) : PWith C ⊆ PSPACE := by
  classical
  rintro L ⟨O, hO, M, hM, run, -⟩
  let answers := M.answers fun q => decide (q ∈ O)
  have length (x i) : (answers x i).length = i := by
    induction i with
    | zero => rfl
    | succ i ih => exact List.length_append.trans (congrArg (· + 1) ih)
  have ask : SpaceDec (ext enc fun _ : List Bool => List Bool) fun p => M.query p.1 p.2 ∈ O :=
    spaceDec_mem (sub hO) (hM.query.ptime.pull (fun p : Σ _ : List Bool, List Bool => (p.1, p.2)) .self)
  have all := SpaceFun.loop (σ := answers) (n := M.rounds) (next := fun x l => l ++ [decide (M.query x l ∈ O)])
    (stop := fun x l => l.length = M.rounds x) (PTime.const []).space
    (SpaceFun.map ask (fun p b => p.2 ++ [b]) (by ptime)) (PDec.eq PTime.var.length hM.rounds.ptime.weaken).space
    (((PBound.const 4).mul hM.rounds.ptime.pbound).add (.const 1))
    (fun x i hi => (Tree.size_ofBits_le (answers x i)).trans (by rw [length]; omega))
    (fun x i hi => ⟨by rw [length]; omega, rfl⟩) fun x => length ..
  have out := all.test (fun x l => M.output x l = true)
    (.eq (hM.output.ptime.pull (fun p : Σ _ : List Bool, List Bool => (p.1, p.2)) .self) (.const true))
  exact mem_PSPACE_iff.2 (out.congr fun x => by
    rw [show M.output x (answers x (M.rounds x)) = _ from congrFun run x, decide_eq_true_iff])

theorem PSPACE_subset_EXP : PSPACE ⊆ EXP := fun L ⟨k, h⟩ => by
  classical
  obtain ⟨d, M, c, h⟩ := exists_dtime_of_dspace h
  have out : PTime (paddedBy fun x : List Bool => 2 ^ x.length ^ k) fun x => [decide (x ∈ L)] :=
    ptime_of_outputs .paddedBy_self (((PBound.const c).mul ((PTime.paddedBy_self.length.pbound.add (.const 2)).mul
      ((PTime.paddedBy_bound fun x : List Bool => 2 ^ x.length ^ k).pbound.two_pow_of_le_mul d fun _ => le_rfl))).add (.const c)) h
  exact mem_EXP_iff.2 ⟨k, (PDec.eq out (.const [true])).congr fun x => by simp⟩

/-- **The normal form of PSPACE.** One map, computed in polynomial time, is iterated on strings of a fixed polynomial length
`m`, and from `2 ^ m` iterations on the first bit is the answer. -/
theorem exists_iterate_of_mem_PSPACE (h : L ∈ PSPACE) : ∃ (start step : List Bool → List Bool) (c : ℕ),
    PolyTime start ∧ PolyTime step ∧ (∀ x, (start x).length = poly c x.length) ∧ (∀ w, (step w).length = w.length) ∧
      ∀ x t, 2 ^ poly c x.length ≤ t → (x ∈ L ↔ (step^[t] (start x)).head? = some true) := by
  classical
  obtain ⟨k, M, d, h⟩ := h
  obtain ⟨s, hs, h⟩ : ∃ s : List Bool → ℕ, PTime enc s ∧ ∀ x, (∃ t, M.Outputs x [decide (x ∈ L)] t) ∧ M.UsesSpace x (s x) :=
    ⟨_, ((PTime.const d).mulNat (PTime.self.length.powConst k)).addNat (.const d), h⟩
  obtain ⟨r, clock⟩ := M.exists_clock
  obtain ⟨b, hb, small⟩ := M.bounded_snapshot PTime.self.length hs (.const 1)
  obtain ⟨c, hc⟩ : ∃ c, ∀ x : List Bool, (enc x).size + b x + 2 + (x.length + 1 + r * (s x + 1)) ≤ poly c x.length := by
    obtain ⟨j, hj⟩ := (((PBound.size.add hb).add (.const 2)).add
      (PTime.self.length.succ.addNat ((PTime.const r).mulNat hs.succ)).pbound).exists_le_length_pow
    obtain ⟨c, hc⟩ := ((PolyBd.var.add (.const 2)).pow j).le_canon
    exact ⟨c, fun x => (hj x).trans (hc _)⟩
  let S := Σ x : List Bool, M.Snapshot x.length (s x) 1
  let W (q : S) : List Bool :=
    decide (q.2.2.1 = [true]) :: (encode q ++ List.replicate (poly c q.1.length - (codeLength q + 1)) false)
  have length (q : S) : (W q).length = poly c q.1.length := by
    have : (encode q).length = (enc q.1).size + (enc q.2).size + 1 := Tree.length_word _
    have := hc q.1; have := small q.1 q.2
    simp only [W, List.length_cons, List.length_append, List.length_replicate, codeLength]
    omega
  have self : PTime (enc : S → Tree) fun q => q := .self
  have write : PTime (enc : S → Tree) W := .cons (.decide (.eq self.sigmaSnd.snd.subtypeVal (.const _)))
    (self.encode.append (((self.sigmaFst.length.poly c).subNat self.codeLength.succ).replicate (.const false)))
  have read : PTime (fun q : S => enc (W q)) fun q => q :=
    (PTree.parse (PTime.tail (l := W) PTree.self)).fst.congr fun q => (congrArg Tree.fst (Tree.parse_word_append (enc q) _)).symm
  have next : PTime (fun q : S => enc (W q)) fun q => W ⟨q.1, q.2.step q.1⟩ := write.pull _
    (PTree.node read.sigmaFst (ptime_snapshot_step read.sigmaFst (hs.pull _ read.sigmaFst) (.const 1) read.sigmaSnd))
  obtain ⟨N, j, hN⟩ := next.exists_machine
  let g (w : List Bool) := (N.result w ((w.length + 2) ^ j)).getD []
  have hg (q : S) : g (W q) = W ⟨q.1, q.2.step q.1⟩ := congrArg (Option.getD · []) (result_eq_some.2 (hN q))
  have fast : PTime enc g := .optionGetD (N.ptime_result .self ((PTime.self.length.addNat (.const 2)).powConst j)) .nil
  let step (w : List Bool) := if (g w).length = w.length then g w else w
  have iter (x t) : step^[t] (W ⟨x, M.boundedRun x (s x) 1 0⟩) = W ⟨x, M.boundedRun x (s x) 1 t⟩ := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply', ih]
      exact (ite_eq_left (by rw [hg, length, length])).trans
        ((hg _).trans (congrArg (fun p => W ⟨x, p⟩) (Function.iterate_succ_apply' ..).symm))
  refine ⟨fun x => W ⟨x, M.boundedRun x (s x) 1 0⟩, step, c, PTime.polyTime (write.pull _ (PTree.self.node
    (((UMachine.const M).run_zero (x := fun x => x)).snapshot (.const M) PTime.self.length hs (.const 1)))),
    PTime.polyTime (.ite (.eq fast.length PTime.self.length) fast .self), fun x => length _,
    fun w => by dsimp only [step]; split <;> simp [*], fun x t ht => ?_⟩
  obtain ⟨⟨u, out⟩, space⟩ := h x
  have := ((clock _ _ _ _ (poly c x.length) out space (by have := hc x; omega)).mono ht).boundedRun (o := 1) space le_rfl
  rw [iter]
  simp [W, this]

end Complexity
