import WrittenTop.CoreUniformity
import MaskedHiding.Sweep
open Finset Classical
set_option linter.unusedSectionVars false
namespace TowerProofs
open PT AV
open MkT (O2 d1 prw PR slp pinm D2 colT TTests T4' m8 fold_col)
namespace MkG
variable {K Msg Cell S : Type} [Field K] [Fintype K] [CharP K 2] [Fintype Cell]
variable {P : Slot K} {Z : MkG K Cell P} {N : Core K Msg Cell S} {dX : S → T3 K} {pre : S → IP Msg Cell ((ℕ → Cm K × AV K P.n) × List (AV K P.n))} {Rel : S → (ℕ → T2 K) → Prop} {Y : Pre K Cell} {x : S} {enc : List K → Msg}
  {Fq : Subfield K} {Mc Ac Rc : ℕ → Prop} {JR : Finset ℕ} {p0 : ℕ} {η : N.L0.H} {f p f' p' : ℕ → K} (z : Z.TZ N Y Fq Mc Ac Rc JR p0) {cs : ℕ → Cell} {X1 X2 W1 W2 o1 b1 b1' o2 F F'}
variable [Nonempty Cell] {U : Up N}
theorem law_of_pr {Ω α : Type} [Fintype Ω] [Nonempty Ω] {a b : Ω → α} (h : ∀ φ : α → Prop, (pr fun ω => φ (a ω)) = pr fun ω => φ (b ω)) :
    (Reproofs.Law.unif Ω).map a = (Reproofs.Law.unif Ω).map b := by
  have k : ∀ q : Ω → Prop, (Reproofs.Law.unif Ω).Pr q = pr q := fun q => by simp [Reproofs.Law.Pr, Reproofs.Law.E_unif, pr]
  ext v; simp only [Reproofs.Law.w_map, k]; exact h (· = v)
theorem cfn_cons (a : Cell) (l : List Cell) : (∀ i ≤ l.length, cfn (a :: l) i = cfn l i) ∧ cfn (a :: l) (l.length + 1) = a :=
  ⟨fun i n => by rw [cfn, cfn, List.reverse_cons, ← List.cons_append, List.getD_append _ _ _ _ (by simp; omega)], by simp [cfn]⟩
noncomputable def rd1 (U : Up N) (t : List (List K)) (D : ℕ → K) (C : Fin N.L0.c.n → Option (ColA Fq)) (l : List Cell) : List K × (Fin N.L0.c.n → Option (ColA Fq)) :=
  (if l.length ≤ U.n0 then t.getD l.length [] else U.up l t (vec N.L0.c.k D), fun a => if l.length = U.n1 then C a else none)
theorem msgs_eq {md t o y w} (a : play (fx cs) (Z.front N dX pre Y x enc md f p) [] = some (t, η, o)) (n : t.length = U.n0) : ∀ l : List Cell, (∀ i ≤ l.length, cs i = cfn l i) →
    (U.n0 < l.length → zAt N U l = y) → (U.n1 ≤ l.length → w = N.L0.ps (U.pts (l.drop (l.length - U.n1)))) →
    MaskedHiding.msgs (Z.msgU N dX pre Y x enc Fq U md f p) l = MaskedHiding.msgs (rd1 U t (D2 f p o.2.2 y) fun a => if a ∈ w then some (colA N Fq f p a) else none) l := by
  have one : ∀ l : List Cell, (∀ i ≤ l.length, cs i = cfn l i) → (U.n0 < l.length → zAt N U l = y) → (U.n1 ≤ l.length → w = N.L0.ps (U.pts (l.drop (l.length - U.n1)))) →
      Z.msgU N dX pre Y x enc Fq U md f p l = rd1 U t (D2 f p o.2.2 y) (fun a => if a ∈ w then some (colA N Fq f p a) else none) l := fun l c hz hw => by
    refine Prod.ext ?_ (funext fun j => ?_)
    · simp only [msgU, rd1]
      by_cases k : l.length < U.n0
      · rw [if_pos k.le, if_pos k.le]
        obtain ⟨u, e⟩ := pre_congr (S := fx cs) (S' := fx (cfn l)) (v := t.take (l.length + 1)) (fun h _ m => c _ (by simp at m; omega)) (Z.front N dX pre Y x enc md f p) [] (by rw [trace_play _ _ _ _ a]; exact List.take_prefix _ _)
        rw [← e, List.getD_append _ _ _ _ (by simp; omega)]; simp [List.getD]
      · have b := play_congr (S' := fx (cfn l)) _ _ (fun h m => c _ (by have := m.length_le; simp at this; omega)) _ a
        rw [trace_play _ _ _ _ b, b]
        split_ifs with m; rfl
        rw [hz (by omega)]; rfl
    · simp only [msgU, rd1]
      by_cases k : l.length = U.n1
      · simp [k, hw k.ge]
      · simp [k]
  intro l; induction l with
  | nil => exact fun a b c => by simp only [MaskedHiding.msgs, Reproofs.fed, one _ a b c]
  | cons u l ih =>
    intro c hz hw
    have := ih (fun i m => (c i (by simp; omega)).trans ((cfn_cons u l).1 i m)) (fun m => by rw [← hz (by simp; omega), zAt, zAt, (cfn_cons u l).1 _ m])
      fun m => by rw [hw (by simp; omega), List.length_cons, Nat.sub_add_comm m, List.drop_succ_cons]
    exact congrArg₂ List.cons (one _ c hz hw) this
theorem msgs_take (t : List (List K)) (D C) {n} : ∀ l : List Cell, l.length < n → n ≤ U.n0 → MaskedHiding.msgs (rd1 (Fq := Fq) U t D C) l = MaskedHiding.msgs (rd1 U (t.take n) 0 fun _ => none) l := by
  have one : ∀ l : List Cell, l.length < n → n ≤ U.n0 → rd1 (Fq := Fq) U t D C l = rd1 U (t.take n) 0 (fun _ => none) l := fun l a b => by
    have := U.lt
    simp only [rd1, if_pos (show l.length ≤ U.n0 by omega), if_neg (show l.length ≠ U.n1 by omega), List.getD, List.getElem?_take, if_pos a]
  intro l; induction l with
  | nil => exact fun a b => by simp only [MaskedHiding.msgs, Reproofs.fed, one _ a b]
  | cons u l ih => exact fun a b => congrArg₂ List.cons (one _ a b) (ih (by simp at a; omega) b)
theorem msgs_nil (md) : MaskedHiding.msgs (Z.msgU N dX pre Y x enc Fq U md f p) [] = [([], fun _ => none)] := by
  have := U.lt
  obtain ⟨u, e⟩ : [[]] <+: trace (fx (cfn [])) (Z.front N dX pre Y x enc md f p) [] := trace_pre _ _ _
  simp only [MaskedHiding.msgs, Reproofs.fed, msgU, ← e]; simp; funext a; rw [if_neg (by omega)]
theorem opens_ok (md) (j a) : ∀ l, (MaskedHiding.msgs (Z.msgU N dX pre Y x enc Fq U md f p) l).findSome? (·.2 j) = some a → colA N Fq f p j = a := by
  have k : ∀ l, ∀ m ∈ MaskedHiding.msgs (Z.msgU N dX pre Y x enc Fq U md f p) l, ∃ l', m = Z.msgU N dX pre Y x enc Fq U md f p l' := fun l => by
    induction l with
    | nil => exact fun m e => ⟨[], by simpa [MaskedHiding.msgs, Reproofs.fed] using e⟩
    | cons u l ih => exact fun m e => (List.mem_cons.mp e).elim (fun e => ⟨_, e⟩) (ih m)
  intro l e
  obtain ⟨m, n, e⟩ := List.exists_of_findSome?_eq_some e
  obtain ⟨l', rfl⟩ := k l m n
  simp only [msgU] at e; split_ifs at e; exact Option.some.inj e
instance : Nonempty (Z.Om N Y Fq) := ⟨0⟩
include z
theorem col_unif (m0 : Mc 0) (g0 : ∀ a : Fin N.L0.c.n, N.L0.c.gen a 0 = 1) {D} (B : Z.BdA N dX Y x Fq p0 D) (a) :
    (Reproofs.Law.unif (Z.Om N Y Fq)).map (fun ω => colA N Fq (Z.fO N Y Fq Mc Ac Rc D ω) (ex0 ω.2.2) a) = @Reproofs.Law.unif _ _ ⟨0⟩ := by
  have k0 := (z.cols 0).1 (.inl m0)
  have l1 : ∀ ω q (ρ : Fin 128), ((colA N Fq (Z.fO N Y Fq Mc Ac Rc D ω) q a).1 ρ : K) = N.L0.c.enc a fun I => Z.fO N Y Fq Mc Ac Rc D ω (ρ + 128 * I) := fun ω q ρ => by
    simp only [colA, dif_pos (enc_mem z (fun _ => fO_memA B _ _) _)]
  have e : ∀ (f g : ℕ → K) y, (∀ I < N.L0.c.k, g I = f I + if I = 0 then y else 0) → N.L0.c.enc a g = N.L0.c.enc a f + y := fun f g y h => by
    rw [Code.enc, sum_congr rfl fun I m => by rw [h I (mem_range.mp m)]]; simp [Code.enc, add_mul, sum_add_distrib, k0, g0]
  have : Nonempty (ColA Fq) := ⟨0⟩
  refine MaskedHiding.unif_of_shift _ fun d => ⟨(0, fun i => ex0 d.1 i, fun c => if c.1 = 0 then d.2 else 0), fun ω => Prod.ext (funext fun ρ => Subtype.ext ?_) (e _ _ _ fun I l => ?_)⟩
  · have := fO_add (D := D) z (ex0 d.1) (fun i n => .inl (by rwa [Nat.div_eq_of_lt (by by_contra y; exact n (dif_neg y))])) ω
    rw [Prod.fst_add, Pi.add_apply, Subfield.coe_add, l1, l1]
    refine e _ _ _ fun I _ => (congrFun this _).trans ?_
    rw [Pi.add_apply, add_right_inj]
    split_ifs with y; exacts [by simp [y, ex0], by simp only [ex0, dif_neg (show ¬ ρ + 128 * I < 128 by omega)]; rfl]
  · simp [ex0, l]
variable {ε : ℝ} (h : Z.OK N pre Rel ε ∧ Z.PreOK pre Rel Y x enc) (hd : ∀ m, N.dK (enc m) = (m.getD · 0)) (H : ∀ g U, AL enc g (Y.q U) (pre x))
include h hd
theorem m8_eq (Hn : Z.Hon N dX Rel Y x f) (r : Z.RunU N dX pre Y x enc η f p cs X1 X2 o1 b1 o2 F) {z0 : K} (g : z0 ≠ 0 ∧ z0 ≠ 1) : m8M N η f p none o2 F = m8M N η f p (some z0) o2 F := by
  have nz : z0 + z0 ^ 2 ≠ 0 := by rw [pow_two, ← mul_one_add]; exact mul_ne_zero g.1 fun e => g.2 (by linear_combination e - two0 (K := K))
  simp only [m8M, m8, Option.elim]; congr 3
  rw [eq_div_iff nz, run_eU z h hd Hn r]
  simp only [ip, mul_sum, sum_mul, mul_add, ← sum_add_distrib, D2]
  exact sum_congr rfl fun i _ => by
    linear_combination (z0 * folds o2.2.2 o2.2.1.1 i * folds o2.2.2 f i - folds o2.2.2 o2.2.1.1 i * folds o2.2.2 f i - z0 * folds o2.2.2 o2.2.1.1 i * p i - z0 * cf F i * folds o2.2.2 f i) * two0 (K := K)
include H
theorem front_all (e : N.L0.pin (cs 1) = some η) (r0 : Z.RunU N dX pre Y x enc η f' p' cs X1 X2 o1 b1 o2 F) (md f p) :
    ∃ t, play (fx cs) (Z.front N dX pre Y x enc md f p) [] = some (t, η, o2) ∧ t.length = X1.length + X2.length + 4 ∧
      (Z.Hon N dX Rel Y x f → md = none → ∀ y, y ≠ 0 ∧ y ≠ 1 → play (fx cs) (Z.front N dX pre Y x enc (some y) f p) [] = some (t, η, o2)) := by
  obtain ⟨Y1, Y2, b, G, r⟩ := run_syncU (f := f) z h hd H r0 p
  have := pairU z h.2 r r0; have a := congrArg List.length this.1.1; have b := congrArg List.length this.2.2.1
  exact ⟨_, front_run e r, by simp at a b ⊢; omega, fun Hn m y g => by rw [front_run e r, m, m8_eq z h hd Hn r g]⟩
theorem fed_law {D D0} (B : Z.Bd N dX Rel Y x Fq p0 D) (B0 : Z.BdA N dX Y x Fq p0 D0) {l} (al : l ≠ [] → Z.Alive N dX pre Y x enc Fq Mc JR p0 U l) {y} (gy : y ≠ 0 ∧ y ≠ 1)
    (hz : U.n0 < l.length → zAt N U l = y) :
    (Reproofs.Law.unif (Z.Om N Y Fq)).map (fun ω => MaskedHiding.msgs (Z.msgU N dX pre Y x enc Fq U none (Z.fO N Y Fq Mc Ac Rc D ω) (ex0 ω.2.2)) l) =
      (Reproofs.Law.unif (Z.Om N Y Fq)).map fun ω => MaskedHiding.msgs (Z.msgU N dX pre Y x enc Fq U (some y) (Z.fO N Y Fq Mc Ac Rc D0 ω) (ex0 ω.2.2)) l := by
  by_cases n : l = []
  · simp only [n, msgs_nil]
  obtain ⟨c, t, η, o, ag, a, ln, g4, g0, gX, g2, -, g5⟩ := al n
  obtain ⟨e, X1, X2, o1, b1, F, r0, ln'⟩ := front_ex z h hd H a
  refine law_of_pr fun φ => ?_
  by_cases s4 : U.n0 ≤ l.length + 2; swap
  · have := coreE z h hd H ⟨B.mem, B.fix, B.pad, B.rab⟩ B0 e r0 g4 (n := l.length + 1) (by omega) (fun _ => g0 (by omega)) (fun _ => gX (by omega)) none (some y) fun u => φ (MaskedHiding.msgs (rd1 U u 0 fun _ => none) l)
    convert this using 3 with ω ω
    · obtain ⟨t, a, b, -⟩ := front_all z h hd H e r0 none (Z.fO N Y Fq Mc Ac Rc D ω) (ex0 ω.2.2)
      rw [msgs_eq a (by omega) l ag hz fun _ => rfl, msgs_take _ _ _ l (Nat.lt_succ_self _) (by omega), trace_play _ _ _ _ a]
    · obtain ⟨t, a, b, -⟩ := front_all z h hd H e r0 (some y) (Z.fO N Y Fq Mc Ac Rc D0 ω) (ex0 ω.2.2)
      rw [msgs_eq a (by omega) l ag hz fun _ => rfl, msgs_take _ _ _ l (Nat.lt_succ_self _) (by omega), trace_play _ _ _ _ a]
  obtain ⟨w, g4, hw⟩ : ∃ w, T4L N Fq Mc η w ∧ (U.n1 ≤ l.length → w = N.L0.ps (U.pts (l.drop (l.length - U.n1)))) := by
    by_cases k : U.n1 ≤ l.length; exacts [⟨_, g5 k, fun _ => rfl⟩, ⟨_, g4, fun a => (k a).elim⟩]
  have := core z h hd H ⟨B.mem, B.fix, B.pad, B.rab⟩ B0 e r0 (g0 (by omega)) (g2 s4) gy g4 fun u => φ (MaskedHiding.msgs (rd1 U (u.1.elim [] (·.1)) u.2.1 u.2.2) l)
  dsimp only at this
  convert this using 3 with ω ω
  · obtain ⟨t, a, b, k⟩ := front_all z h hd H e r0 none (Z.fO N Y Fq Mc Ac Rc D ω) (ex0 ω.2.2)
    rw [msgs_eq a (by omega) l ag hz hw, k (fO_hon z B ω) rfl y gy]; rfl
  · obtain ⟨t, a, b, -⟩ := front_all z h hd H e r0 (some y) (Z.fO N Y Fq Mc Ac Rc D0 ω) (ex0 ω.2.2)
    rw [msgs_eq a (by omega) l ag hz hw, a]; rfl
theorem mass4 {D} (B : Z.Bd N dX Rel Y x Fq p0 D) (n4 : 4 ≤ N.L0.np) {l} (al : Z.Alive N dX pre Y x enc Fq Mc JR p0 U l) (ll : l.length + 1 = U.n0) :
    ∃ ψ : Z.Om N Y Fq → Fin 4 → K, (∀ ω, (Z.msgU N dX pre Y x enc Fq U none (Z.fO N Y Fq Mc Ac Rc D ω) (ex0 ω.2.2) l).1 = List.ofFn (ψ ω)) ∧
      MaskedHiding.UnifGiven (Reproofs.Law.unif (Z.Om N Y Fq)) (fun ω => Reproofs.fed (Z.msgU N dX pre Y x enc Fq U none (Z.fO N Y Fq Mc Ac Rc D ω) (ex0 ω.2.2)) l) ψ := by
  obtain ⟨c, t, η, o, ag, a, ln, g4, -⟩ := al
  obtain ⟨e, X1, X2, o1, b1, F, r0, ln'⟩ := front_ex z h hd H a
  obtain ⟨ψ, k1, k2⟩ := dmove z h hd H B e r0 g4 n4
  choose t a b using fun ω : Z.Om N Y Fq => front_all z h hd H e r0 none (Z.fO N Y Fq Mc Ac Rc D ω) (ex0 ω.2.2)
  simp only [trace_play _ _ _ _ (a _)] at k1 k2
  have m := fun ω => List.cons.inj (msgs_eq (U := U) (Fq := Fq) (y := 0) (a ω) (by have := (b ω).1; omega) l ag (by omega) fun _ => rfl)
  have fd : ∀ (t : List (List K)) D C (l : List Cell), l.length < U.n0 → t.length = U.n0 → Reproofs.fed (rd1 (Fq := Fq) U t D C) l = Reproofs.fed (rd1 U t.dropLast 0 fun _ => none) l := fun t D C l => by
    induction l with
    | nil => exact fun _ _ => rfl
    | cons u l ih =>
      intro a b; simp only [List.length_cons] at a; have := U.lt
      simp only [Reproofs.fed, ih (by omega) b, rd1, if_pos (show l.length ≤ U.n0 by omega), if_neg (show l.length ≠ U.n1 by omega), List.getD, List.getElem?_dropLast, if_pos (show l.length < t.length - 1 by omega)]
  refine ⟨ψ, fun ω => ?_, ?_⟩
  · have := (b ω).1
    rw [(m ω).1, rd1, if_pos (by omega), k1 ω, List.getD_append_right _ _ _ _ (by simp; omega), show l.length - (t ω).dropLast.length = 0 by simp; omega]; rfl
  · simp only [fun ω => (m ω).2.trans (fd _ _ _ l (by omega) (by have := (b ω).1; omega))]
    exact (MaskedHiding.given_of_shift (fun ω => (t ω).dropLast) ψ k2).comp fun t => Reproofs.fed (rd1 U t 0 fun _ => none) l
end MkG
end TowerProofs
