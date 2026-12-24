import TowerZeroKnowledge.LiftListPhase
import TowerZeroKnowledge.CosetColumnHiding
/-! Joined to MkG.hide and to hideL: the top with fixed runs (list in order, lift, mask, cosets) on true coins, any column hashes, any strategy. -/
open Finset Classical HashProofs HashProofs.CompileCore
set_option linter.unusedSectionVars false
namespace TowerProofs
open PT CosetLeafHiding
namespace MkG
open MkT (Col encC ans)
variable {K Msg Cell S : Type} [Field K] [Fintype K] [CharP K 2] [Fintype Cell] {P : Slot K} (Z : MkG K Cell P) (N : Core K Msg Cell S) (dX : S → T3 K)
  (pre : S → IP Msg Cell ((ℕ → Cm K × AV K P.n) × List (AV K P.n))) {Rel : S → (ℕ → T2 K) → Prop} (Y : Pre K Cell) (enc : List K → Msg) (Fq : Subfield K) (Mc Ac Rc : ℕ → Prop) (JR : Finset ℕ) (p0 : ℕ)
noncomputable def leaf (D : Z.La N Y → ℕ → K) (ω : Z.Om N Y Fq) (a : Fin N.L0.c.n) : Col Fq :=
  (fun ρ => if h : (N.L0.c.enc a fun I => Z.fO N Y Fq Mc Ac Rc D ω (ρ + 128 * I)) ∈ Fq then ⟨_, h⟩ else 0, N.L0.c.enc a (ex0 ω.2.2))
noncomputable def vw (x D St) (ω : Z.Om N Y Fq) := view St (Z.prover N dX pre Y x enc Fq Mc JR p0 (Z.fO N Y Fq Mc Ac Rc D ω) (ex0 ω.2.2))
instance : Nonempty (Z.Om N Y Fq) := ⟨0⟩
variable {V Ky O : Type} [Fintype V] [Fintype Ky] [Fintype O] [Nonempty V] [Nonempty Ky] (T : Ky → V → Col Fq)
noncomputable def realC (x D) (hs : Fin N.L0.c.n → Col Fq × V → O) (St : Ky → (Fin N.L0.c.n → O) → List (List K) → Cell) :=
  real T hs (fun k d v a => a ∈ MkT.pos N (St k d) v) (Z.leaf N Y Fq Mc Ac Rc D) fun k d => Z.vw N dX pre Y enc Fq Mc Ac Rc JR p0 x D (St k d)
variable {Z N dX pre Y enc Fq Mc Ac Rc JR p0 T} (z : Z.TZ N Y Fq Mc Ac Rc JR p0)
include z
theorem leaf1 {x D} (B : Z.Bd N dX Rel Y x Fq p0 D) (ω a) (ρ : Fin 128) : ((Z.leaf N Y Fq Mc Ac Rc D ω a).1 ρ : K) = N.L0.c.enc a fun I => Z.fO N Y Fq Mc Ac Rc D ω (ρ + 128 * I) := by
  simp only [leaf, dif_pos (enc_mem z (fun _ => fO_mem B _ _) _)]
theorem ans_ok {x D} (B : Z.Bd N dX Rel Y x Fq p0 D) (St ω a) (e : a ∈ MkT.pos N St (Z.vw N dX pre Y enc Fq Mc Ac Rc JR p0 x D St ω)) :
    ans N Fq St (Z.vw N dX pre Y enc Fq Mc Ac Rc JR p0 x D St ω) a = Z.leaf N Y Fq Mc Ac Rc D ω a := by
  generalize hv : Z.vw N dX pre Y enc Fq Mc Ac Rc JR p0 x D St ω = v at e
  obtain _ | l := v; cases e
  have d : (some l).bind List.getLast? = some ((MkT.pos N St (some l)).map fun a => encC Fq (Z.leaf N Y Fq Mc Ac Rc D ω a)).flatten := by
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
    simp only [MkT.pos, Option.bind_some, List.dropLast_concat, u, Option.elim_some, List.getLast?_concat]
    exact congrArg _ (congrArg _ (List.map_congr_left fun a _ => congrArg (· ++ _) (vec_congr fun i l => by rw [ex0, dif_pos l, leaf1 z B])))
  have := List.map_inj_left.mp (List.eq_iff_flatten_eq.mpr ⟨Option.some.inj ((epsilon_spec (p := fun c : Fin N.L0.c.n → Col Fq =>
    (some l).bind List.getLast? = some ((MkT.pos N St (some l)).map fun a => encC Fq (c a)).flatten) ⟨_, d⟩).symm.trans d), by simp [encC]⟩) a e
  obtain ⟨s, t⟩ := List.append_inj this (by simp)
  exact Prod.ext (funext fun i => Subtype.ext (by have := vec_inj s i i.2; simp only [ex0, dif_pos i.2] at this; exact this)) (List.cons.inj t).1
variable (m0 : Mc 0) (g0 : ∀ a : Fin N.L0.c.n, N.L0.c.gen a 0 = 1)
include m0 g0
theorem leaf_unif {x D} (B : Z.Bd N dX Rel Y x Fq p0 D) (a) : Unif (Z.leaf N Y Fq Mc Ac Rc D · a) := by
  have k0 := (z.cols 0).1 (.inl m0)
  have e : ∀ (f g : ℕ → K) y, (∀ I < N.L0.c.k, g I = f I + if I = 0 then y else 0) → N.L0.c.enc a g = N.L0.c.enc a f + y := fun f g y h => by
    rw [Code.enc, sum_congr rfl fun I m => by rw [h I (mem_range.mp m)]]; simp [Code.enc, add_mul, sum_add_distrib, k0, g0]
  have u := Unif.unit.add (Z.leaf N Y Fq Mc Ac Rc D · a) fun d => ⟨(0, fun i => ex0 d.1 i, fun c => if c.1 = 0 then d.2 else 0), fun ω => ⟨rfl, Prod.ext (funext fun ρ => Subtype.ext ?_) (e _ _ _ fun I l => ?_)⟩⟩
  · intro c; simpa using u ((), c)
  · have := fO_add (D := D) z (ex0 d.1) (fun i n => .inl (by rwa [Nat.div_eq_of_lt (by by_contra y; exact n (dif_neg y))])) ω
    rw [Prod.fst_add, Pi.add_apply, Subfield.coe_add, leaf1 z B, leaf1 z B]
    refine e _ _ _ fun I _ => (congrFun this _).trans ?_
    rw [Pi.add_apply, add_right_inj]
    split_ifs with y; exacts [by simp [y, ex0], by simp only [ex0, dif_neg (show ¬ ρ + 128 * I < 128 by omega)]; rfl]
  · simp [ex0, l]
omit z
/-- m adaptive tops; law is MkG.hide -/
theorem coset_many (hT : DU T) (x : List (Out (Fin N.L0.c.n) V Ky O (Option (List (List K)))) → S) (Y : S → Pre K Cell) (z : ∀ x, Z.TZ N (Y x) Fq Mc Ac Rc JR p0)
    (law : ∀ x D D', Z.Bd N dX Rel (Y x) x Fq p0 D → Z.Bd N dX Rel (Y x) x Fq p0 D' → ∀ St v, pr (Z.vw N dX pre (Y x) enc Fq Mc Ac Rc JR p0 x D St · = some v) = pr (Z.vw N dX pre (Y x) enc Fq Mc Ac Rc JR p0 x D' St · = some v))
    (D : Bool → ∀ l, Z.La N (Y (x l)) → ℕ → K) (B : ∀ b l, Z.Bd N dX Rel (Y (x l)) (x l) Fq p0 (D b l)) (hs : List _ → _) (St : List _ → _) (m : ℕ) (φ) (h0 : ∀ l, 0 ≤ φ l) (h1 : ∀ l, φ l ≤ 1) :
    let re := fun b => seq (fun l => Z.realC N dX pre (Y (x l)) enc Fq Mc Ac Rc JR p0 T (x l) (D b l) (hs l) (St l)) m [] φ
    |re false - re true| ≤ 2 * √(m * (N.L0.c.n * (Fintype.card O / Fintype.card V)) / 2) := by
  have a := fun b => many (fun _ => real_ex ..) (fun _ => ideal_ex ..) (fun l => one_tree (h := hs l) (op := fun k d v a => a ∈ MkT.pos N (St l k d) v) (an := fun k d => ans N Fq (St l k d))
    (vw := fun k d => Z.vw N dX pre (Y (x l)) enc Fq Mc Ac Rc JR p0 (x l) (D b l) (St l k d)) (sv := fun k d => Z.vw N dX pre (Y (x l)) enc Fq Mc Ac Rc JR p0 (x l) (D false l) (St l k d)) hT (leaf_unif (z _) m0 g0 (B b l)) none
    (fun k d v n => by obtain _ | v := v; exacts [(n rfl).elim, law _ _ _ (B b l) (B false l) _ v]) fun k d ω a e => ans_ok (z _) (B b l) _ ω a (of_decide_eq_true e)) m φ h0 h1
  rw [Fintype.card_fin] at a
  exact (abs_sub_le _ _ _).trans (by rw [two_mul]; exact add_le_add (a false) ((abs_sub_comm _ _).le.trans (a true)))
end MkG
namespace ReferenceVerifier
open WeightExact Fmt IndexMaps
attribute [local irreducible] instFintypeQ
variable {Msg Cell O : Type} [Fintype Cell] [Fintype O] {c : Coin Cell} (dK un : Msg → ℕ → Q) {f : Fmt} {P : SlotProgramsModel.Prog} {TB : T2 Q} {D : Pads} {lb la : ℕ} {q u r p v s}
/-- Hiding of the top with fixed runs, with the key of 37 words (on 33 words, five salt words) -/
theorem topL (h : GoodT f P TB D 4 q u r p v s) (y : lb + 4 ≤ f.sp ∧ la ≤ 15 ∧ lg (f.gg + max f.sp 19) ≤ 64) (m : 4096 ≤ c.n) {p0} (k : lzOK f p.k p0) (dp : q.lk + lg q.nco ≤ 32)
    {enc} (hd : ∀ m, dK (enc m) = (m.getD · 0)) (dX) (L T : Msg → ℕ → Q × Q) (β) (hO : Fintype.card O = 2 ^ 256) :
    let Z := mkL c f P D; let N := (c.core f.X dK (soY (shO f) ((kl f).sys P)) (f.LN + 10) (lvM c un f q p) ([] : List (LvX Q Cell Msg)))
    let c0 := c.rd (5 + f.X) fun w => (w (f.gg + lb), fun i : Fin (f.gg + lb) => w i)
    let pre := fun x => (soS (shO f) ((kl f).slot P.z12)).mlift (f.sp - 4 - lb) lb la (L x) (T x) dK (c.src f.X) c0 (fun i => brev f.sp (D.lw i)) (fun i j => brev f.sp (D.lp i j)) (k1L f) (ktL f lb la) fun k => kpT f 4 (f.gg + k)
    let Rel := fun x V => (soS (shO f) ((kl f).slot P.z12)).Lift V (f.sp - 4 - lb) lb la (L x) (T x)
    let Y := fun x => (soS (shO f) ((kl f).slot P.z12)).preL (f.sp - 4 - lb) lb la (T x) (c.src f.X) c0 (k1L f) (ktL f lb la) fun k => kpT f 4 (f.gg + k)
    ∀ (x : List (Out (Fin N.L0.c.n) (Fin 5 → Q) (Fin (32 + 1 + 5 - 1) → Q) O (Option (List (List Q)))) → Msg) (W : Bool → ∀ l, Z.La N (Y (x l)) → ℕ → Q), (∀ b l, Z.Bd N dX Rel (Y (x l)) (x l) (fix Q 32) p0 (W b l)) →
    ∀ (hs : List _ → _) (St : List _ → _) (n : ℕ) (φ), (∀ l, 0 ≤ φ l) → (∀ l, φ l ≤ 1) →
    let re := fun b => seq (fun l => Z.realC N dX pre (Y (x l)) enc (fix Q 32) (· < 1024) (fun a => 256 * bmT f ≤ a ∧ a < 256 * bmT f + 192) (fun a => 256 * bmT f + 192 ≤ a ∧ a < 256 * bmT f + 256)
      (Ico (128 * (256 * bmT f + 192)) (128 * (256 * bmT f + 256))) p0 (fun a s => Et β (hank a s)) (x l) (W b l) (hs l) (St l)) n [] φ
    |re false - re true| ≤ 2 * √(n * (2 ^ (q.lk + lg q.nco) : ℕ) / 2 ^ 385) := by
  intro Z N c0 pre Rel Y x W B hs St n φ a0 a1
  rw [← (top_key β hO n _).2]
  exact MkG.coset_many (by omega) (fun a => (if_pos (a.2.trans_le (Nat.pow_le_pow_right two_pos dp))).trans (by simp)) (top_key β hO 0 0).1 x Y (fun _ => lz dK un h m k rfl)
    (fun x => hideL dK un h y m k hd dX L T x) W B hs St n φ a0 a1
#print axioms topL
end ReferenceVerifier
end TowerProofs
