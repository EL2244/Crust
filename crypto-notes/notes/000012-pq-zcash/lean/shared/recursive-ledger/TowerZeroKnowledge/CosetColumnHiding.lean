import TowerZeroKnowledge.MaskedTopCheckedFormat
import TowerZeroKnowledge.SealedTreeCosets
/-! Joined to MkT.hide: the masked top with coset columns on true coins is witness indistinguishable under any column hashes and any strategy. -/
open Finset Classical HashProofs HashProofs.CompileCore
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 700
namespace TowerProofs
open PT CosetLeafHiding
namespace MkT
variable {K Msg Cell S : Type} [Field K] [Fintype K] [CharP K 2] [Fintype Cell] {P : Slot K} (Z : MkT K Cell P) (N : Core K Msg Cell S) (dX : S → T3 K) (dL : S → ℕ → K × K)
  (enc : List K → Msg) (Fq : Subfield K) (Mc Ac Rc : ℕ → Prop) (JR : Finset ℕ) (p0 : ℕ)
abbrev Col := (Fin 128 → Fq) × K
noncomputable def encC (m : Col Fq) : List K := vec 128 (fun i => ((ex0 m.1 i : Fq) : K)) ++ [m.2]
noncomputable def leaf (D : Z.La N → ℕ → K) (ω : Z.Om N Fq) (a : Fin N.L0.c.n) : Col Fq :=
  (fun ρ => if h : (N.L0.c.enc a fun I => Z.fO N Fq Mc Ac Rc D ω (ρ + 128 * I)) ∈ Fq then ⟨_, h⟩ else 0, N.L0.c.enc a (ex0 ω.2.2))
def pos (St : List (List K) → Cell) (v : Option (List (List K))) : List (Fin N.L0.c.n) := (v.bind fun l => N.L0.qch (St l.dropLast)).elim [] fun w => N.L0.ps w.1
noncomputable def ans (St : List (List K) → Cell) (v : Option (List (List K))) : Fin N.L0.c.n → Col Fq := epsilon fun c => v.bind List.getLast? = some ((pos N St v).map fun a => encC Fq (c a)).flatten
noncomputable def vw (x D St) (ω : Z.Om N Fq) := view St (Z.prover N dX dL x enc Fq Mc JR p0 (Z.fO N Fq Mc Ac Rc D ω) (ex0 ω.2.2))
instance : Nonempty (Z.Om N Fq) := ⟨0⟩
variable {V Ky Y : Type} [Fintype V] [Fintype Ky] [Fintype Y] [Nonempty V] [Nonempty Ky] (T : Ky → V → Col Fq)
noncomputable def realC (x D) (hs : Fin N.L0.c.n → Col Fq × V → Y) (St : Ky → (Fin N.L0.c.n → Y) → List (List K) → Cell) :=
  real T hs (fun k d v a => a ∈ pos N (St k d) v) (Z.leaf N Fq Mc Ac Rc D) fun k d => Z.vw N dX dL enc Fq Mc Ac Rc JR p0 x D (St k d)
variable {Z N dX dL enc Fq Mc Ac Rc JR p0 T} (z : Z.TZ N Fq Mc Ac Rc JR p0)
include z
theorem leaf1 {x D} (B : Z.Bd N dX dL x Fq p0 D) (ω a) (ρ : Fin 128) : ((Z.leaf N Fq Mc Ac Rc D ω a).1 ρ : K) = N.L0.c.enc a fun I => Z.fO N Fq Mc Ac Rc D ω (ρ + 128 * I) := by
  simp only [leaf, dif_pos (enc_mem z (fun _ => fO_mem B _ _) _)]
theorem ans_ok {x D} (B : Z.Bd N dX dL x Fq p0 D) (St ω a) (e : a ∈ pos N St (Z.vw N dX dL enc Fq Mc Ac Rc JR p0 x D St ω)) :
    ans N Fq St (Z.vw N dX dL enc Fq Mc Ac Rc JR p0 x D St ω) a = Z.leaf N Fq Mc Ac Rc D ω a := by
  generalize hv : Z.vw N dX dL enc Fq Mc Ac Rc JR p0 x D St ω = v at e
  obtain _ | l := v; cases e
  have d : (some l).bind List.getLast? = some ((pos N St (some l)).map fun a => encC Fq (Z.leaf N Fq Mc Ac Rc D ω a)).flatten := by
    simp only [vw, view, prover, play_chal, play, play_bind, check, Option.map_eq_some_iff, Option.bind_eq_some_iff] at hv
    obtain ⟨r, ⟨_, -, _, -, y⟩, rfl⟩ := hv
    split_ifs at y; swap; cases y
    simp only [play, play_chal, Option.bind_eq_some_iff] at y
    obtain ⟨_, -, y⟩ := y
    split_ifs at y; swap; cases y
    simp only [play, play_chal, Option.bind_eq_some_iff] at y
    obtain ⟨w, u, y⟩ := y
    split_ifs at y; swap; cases y
    cases y
    simp only [pos, Option.bind_some, List.dropLast_concat, u, Option.elim_some, List.getLast?_concat]
    exact congrArg _ (congrArg _ (List.map_congr_left fun a _ => congrArg (· ++ _) (vec_congr fun i l => by rw [ex0, dif_pos l, leaf1 z B])))
  have := List.map_inj_left.mp (List.eq_iff_flatten_eq.mpr ⟨Option.some.inj ((epsilon_spec (p := fun c : Fin N.L0.c.n → Col Fq =>
    (some l).bind List.getLast? = some ((pos N St (some l)).map fun a => encC Fq (c a)).flatten) ⟨_, d⟩).symm.trans d), by simp [encC]⟩) a e
  obtain ⟨s, t⟩ := List.append_inj this (by simp)
  exact Prod.ext (funext fun i => Subtype.ext (by have := vec_inj s i i.2; simp only [ex0, dif_pos i.2] at this; exact this)) (List.cons.inj t).1
variable (m0 : Mc 0) (g0 : ∀ a : Fin N.L0.c.n, N.L0.c.gen a 0 = 1)
include m0 g0
theorem leaf_unif {x D} (B : Z.Bd N dX dL x Fq p0 D) (a) : Unif (Z.leaf N Fq Mc Ac Rc D · a) := by
  have k0 := (z.cols 0).1 (.inl m0)
  have e : ∀ (f g : ℕ → K) y, (∀ I < N.L0.c.k, g I = f I + if I = 0 then y else 0) → N.L0.c.enc a g = N.L0.c.enc a f + y := fun f g y h => by
    rw [Code.enc, sum_congr rfl fun I m => by rw [h I (mem_range.mp m)]]; simp [Code.enc, add_mul, sum_add_distrib, k0, g0]
  have u := Unif.unit.add (Z.leaf N Fq Mc Ac Rc D · a) fun d => ⟨(0, fun i => ex0 d.1 i, fun c => if c.1 = 0 then d.2 else 0), fun ω => ⟨rfl, Prod.ext (funext fun ρ => Subtype.ext ?_) (e _ _ _ fun I l => ?_)⟩⟩
  · intro c; simpa using u ((), c)
  · have := fO_add (D := D) z (ex0 d.1) (fun i n => .inl (by rwa [Nat.div_eq_of_lt (by by_contra y; exact n (dif_neg y))])) ω
    rw [Prod.fst_add, Pi.add_apply, Subfield.coe_add, leaf1 z B, leaf1 z B]
    refine e _ _ _ fun I _ => (congrFun this _).trans ?_
    rw [Pi.add_apply, add_right_inj]
    split_ifs with y; exacts [by simp [y, ex0], by simp only [ex0, dif_neg (show ¬ ρ + 128 * I < 128 by omega)]; rfl]
  · simp [ex0, l]
/-- m adaptive tops; list, children, hashes and strategy read all earlier releases -/
theorem coset_many {ε} (h : Z.OK N ε) (hd : ∀ m, N.dK (enc m) = (m.getD · 0)) (hT : DU T) (x : List (Out (Fin N.L0.c.n) V Ky Y (Option (List (List K)))) → S) (D : Bool → List _ → _)
    (B : ∀ b l, Z.Bd N dX dL (x l) Fq p0 (D b l)) (hs : List _ → _) (St : List _ → _) (m : ℕ) (φ) (h0 : ∀ l, 0 ≤ φ l) (h1 : ∀ l, φ l ≤ 1) :
    let re := fun b => seq (fun l => Z.realC N dX dL enc Fq Mc Ac Rc JR p0 T (x l) (D b l) (hs l) (St l)) m [] φ
    |re false - re true| ≤ 2 * √(m * (N.L0.c.n * (Fintype.card Y / Fintype.card V)) / 2) := by
  have a := fun b => many (fun _ => real_ex ..) (fun _ => ideal_ex ..) (fun l => one_tree (h := hs l) (op := fun k d v a => a ∈ pos N (St l k d) v) (an := fun k d => ans N Fq (St l k d))
    (vw := fun k d => Z.vw N dX dL enc Fq Mc Ac Rc JR p0 (x l) (D b l) (St l k d)) (sv := fun k d => Z.vw N dX dL enc Fq Mc Ac Rc JR p0 (x l) (D false l) (St l k d)) hT (leaf_unif z m0 g0 (B b l)) none
    (fun k d v n => by obtain _ | v := v; exacts [(n rfl).elim, hide z h hd (B b l) (B false l) _ v]) fun k d ω a e => ans_ok z (B b l) _ ω a (of_decide_eq_true e)) m φ h0 h1
  rw [Fintype.card_fin] at a
  exact (abs_sub_le _ _ _).trans (by rw [two_mul]; exact add_le_add (a false) ((abs_sub_comm _ _).le.trans (a true)))
end MkT
namespace ReferenceVerifier
open WeightExact Fmt IndexMaps
attribute [local irreducible] instFintypeQ
variable {Msg Cell V Ky Y : Type} [Fintype Cell] [Fintype V] [Fintype Ky] [Fintype Y] [Nonempty V] [Nonempty Ky] {c : Coin Cell} (dK un : Msg → ℕ → Q) {f : Fmt} {P : SlotProgramsModel.Prog} {TB : T2 Q} {D : Pads} {lb : ℕ} {q u r p v s}
/-- at the built format; T = any difference-uniform coset map -/
theorem topC (h : GoodT f P TB D lb q u r p v s) (m : 4096 ≤ c.n) {p0} (k : tzOK f p.k p0) (dp : q.lk + lg q.nco ≤ 32) {enc} (hd : ∀ m, dK (enc m) = (m.getD · 0)) (dX dL) (T : Ky → V → MkT.Col (fix Q 32)) (hT : DU T) :
    let Z := mkT c f P D lb; let N := c.core f.X dK (soY (2048 * 2 ^ f.gg) ((kl f).sys P)) (f.LN + 10) (lvM c un f q p) ([] : List (LvX Q Cell Msg))
    ∀ (x : List (Out (Fin N.L0.c.n) V Ky Y (Option (List (List Q)))) → Msg) (W : Bool → List _ → _), (∀ b l, Z.Bd N dX dL (x l) (fix Q 32) p0 (W b l)) → ∀ (hs : List _ → _) (St : List _ → _) (n : ℕ) (φ), (∀ l, 0 ≤ φ l) → (∀ l, φ l ≤ 1) →
    let re := fun b => seq (fun l => Z.realC N dX dL enc (fix Q 32) (· < 1024) (fun a => 256 * bmT f ≤ a ∧ a < 256 * bmT f + 192) (fun a => 256 * bmT f + 192 ≤ a ∧ a < 256 * bmT f + 256)
      (Ico (128 * (256 * bmT f + 192)) (128 * (256 * bmT f + 256))) p0 T (x l) (W b l) (hs l) (St l)) n [] φ
    |re false - re true| ≤ 2 * √(n * ((2 ^ (q.lk + lg q.nco) : ℕ) * (Fintype.card Y / Fintype.card V)) / 2) := fun x W B hs St n φ a0 a1 =>
  MkT.coset_many (tz dK un h m k) (by omega) (fun a => (if_pos (a.2.trans_le (Nat.pow_le_pow_right two_pos dp))).trans (by simp)) (mkT_ok dK h m _) hd hT x W B hs St n φ a0 a1
/-- 33 words to a column; β = any placing of the 128 x 32 symbol bits in the first 32 words -/
def symW (β : Fin 128 × Fin 32 ≃ Fin 32 × Fin 128) (y : Fin (32 + 1) → Q) (ρ : Fin 128) : Q := ∑ i : Fin 32, if (y (β (ρ, i)).1.castSucc).bit (β (ρ, i)).2 then tfQ i else 0
theorem symW_add (β a b ρ) : symW β (a + b) ρ = symW β a ρ + symW β b ρ := by
  rw [symW, symW, symW, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by rw [Pi.add_apply, Q.bit_add]; cases (a _).bit _ <;> cases (b _).bit _ <;> simp [CharTwo.add_self_eq_zero]
noncomputable def Et (β : Fin 128 × Fin 32 ≃ Fin 32 × Fin 128) : (Fin (32 + 1) → Q) →+ MkT.Col (fix Q 32) := AddMonoidHom.mk' (fun y => (fun ρ => ⟨symW β y ρ,
  sum_mem fun i _ => by split_ifs; exacts [tfQ_fix i, zero_mem _]⟩, y (.last 32))) fun a b => Prod.ext (funext fun ρ => Subtype.ext (symW_add β a b ρ)) rfl
theorem Et_bij (β) : Function.Bijective (Et β) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr fun y e => funext fun k => ?_, fun ⟨a, p⟩ => ?_⟩
  · have e1 : ∀ ρ, symW β y ρ = 0 := fun ρ => congrArg Subtype.val (congrFun (congrArg Prod.fst e) ρ)
    have e2 : y (.last 32) = 0 := congrArg Prod.snd e
    refine Fin.lastCases e2 (fun k => BitVec.eq_of_getLsbD_eq fun b l => ?_) k
    obtain ⟨⟨ρ, i⟩, z⟩ := β.surjective (k, ⟨b, l⟩)
    have := Finset.ext_iff.mp (tfQ_indep (a₁ := {i | (y (β (ρ, i)).1.castSucc).bit (β (ρ, i)).2}) (a₂ := ∅) ((sum_filter _ _).trans ((e1 ρ).trans sum_empty.symm))) i
    simp only [mem_filter, mem_univ, true_and, z, notMem_empty, iff_false, Bool.not_eq_true] at this
    exact this.trans BitVec.getLsbD_zero.symm
  · choose w hw using fun k => bit_surj fun b => decide (Coin.cdQ (a (β.symm (k, b)).1) (β.symm (k, b)).2 = 1)
    obtain ⟨y, e2, e3⟩ : ∃ y : Fin (32 + 1) → Q, y (.last 32) = p ∧ ∀ k, y k.castSucc = w k := ⟨Fin.lastCases p w, Fin.lastCases_last .., fun k => Fin.lastCases_castSucc ..⟩
    have e1 : ∀ ρ, symW β y ρ = a ρ := fun ρ => by
      rw [Coin.cdQ_ok.2 _ (a ρ).2, sum_range, symW]
      refine sum_congr rfl fun i _ => ?_
      rw [e3, show (w _).bit _ = _ from congrFun (hw (β (ρ, i)).1) (β (ρ, i)).2, Prod.mk.eta, β.symm_apply_apply]
      rcases Coin.cdQ_ok.1 (a ρ) i with y | y <;> simp [y]
    exact ⟨y, Prod.ext (funext fun ρ => Subtype.ext (e1 ρ)) e2⟩
/-- the built coset map (37 key words, 5 salt words) meets the hypothesis of topC, and the bound is 2 sqrt(n N / 2^385) -/
theorem top_key (β) (hY : Fintype.card Y = 2 ^ 256) (n N : ℕ) : (DU fun (a : Fin (32 + 1 + 5 - 1) → Q) (s : Fin 5 → Q) => Et β (hank a s)) ∧
    (n : ℝ) * (N * (Fintype.card Y / Fintype.card (Fin 5 → Q))) / 2 = n * N / 2 ^ 385 :=
  ⟨hank_du _ (Et_bij β).2, by rw [hY, Fintype.card_fun, card_Q, Fintype.card_fin]; push_cast; ring⟩
#print axioms topC
#print axioms top_key
end ReferenceVerifier
end TowerProofs
