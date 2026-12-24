import Join.SealListedRows
import Seal.Gates
import Seal.RegroupedRows
/-! The plan of a list from the programs of its types; sites, first entry, weights, gates. The row equivalence, type by type. -/
open Finset Module Classical
open scoped NNReal
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LoggedLedger
open TapeTheorems TapeTheorems.CompiledLine WitnessLedger Seal BlockRowFolds PolyMultLevels
variable {K : Type} [Field K] [Fintype K] [Algebra F2 K]
def cube (n i : ℕ) : Cube n := fun b => i.testBit b
theorem sum_cube {n N : ℕ} (le : N ≤ 2 ^ n) (f : Cube n → ℕ → K) :
    ∑ i : Fin N, f (cube n i) i = ∑ c : Cube n, if Nat.ofBits c < N then f c (Nat.ofBits c) else 0 := by
  have e : ∀ i : Fin N, Nat.ofBits (cube n i) = i := fun i => (Nat.ofBits_testBit _ _).trans (Nat.mod_eq_of_lt (i.2.trans_le le))
  refine sum_of_injOn (fun i => cube n i) (fun i _ j _ h => Fin.ext ((e i).symm.trans ((congrArg _ h).trans (e j)))) (by simp)
    (fun c _ h => if_neg fun l => h ⟨⟨_, l⟩, by simp, funext fun b => Nat.testBit_ofBits_lt _ _ b.2⟩) fun i _ => by rw [e, if_pos i.2]
/-- A batched group is one unit on n bits; a thin one has a unit a record. -/
theorem sum_units (b : Bool) {n N : ℕ} (le : N ≤ 2 ^ n) (r f : ℕ → K) :
    ∑ u : Fin (bif b then 1 else N), mle (fun i : Cube (bif b then n else 0) => if Nat.ofBits i + u < N then
      (bif b then 1 else eqw (fun k : Fin n => r k) (cube n u)) * f (Nat.ofBits i + u) else 0) (fun k => r k) =
    mle (fun i : Cube n => if Nat.ofBits i < N then f (Nat.ofBits i) else 0) fun k => r k := by
  cases b
  · refine (sum_congr rfl fun u _ => ?_).trans ((sum_cube le fun c i => eqw (fun k : Fin n => r k) c * f i).trans (by simp [mle]))
    exact (mle_zero _ _).trans ((Fintype.sum_subsingleton (ι := Cube 0) _ Fin.elim0).trans (by simp [show (u : ℕ) < N from u.2]))
  · exact (Fin.sum_univ_one _).trans (by simp; rfl)
theorem mon_deg (n m : ℕ) {i r : ℕ} (j : ℕ) (lt : i < 2 ^ r) : (bitMon (Sum.elim (cube n i) (cube m j))).sum (fun _ k => k) ≤ r + m := by
  rw [((bitMon_spec (F := ZMod 2)).2 _).1, ← card_range (r + m)]
  refine card_le_card_of_injOn (Sum.elim (fun b => b.1 + m) (·.1)) ?_ ?_
  · rintro (b | b) h <;> simp only [coe_range, Set.mem_Iio, Sum.elim_inl, Sum.elim_inr]
    · exact Nat.add_lt_add_right (by_contra fun n => by
        simp [cube, Nat.testBit_lt_two_pow (lt.trans_le (Nat.pow_le_pow_right two_pos (not_lt.1 n)))] at h) _
    · omega
  · rintro (b | b) - (c | c) - h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h <;> first | omega | (congr 1; ext; omega)
variable (K) in
/-- The program of a type in one mode: C calls at stride s, nr rows on a record ρ and the (Out, In) of its calls. Circuit, public
words and first form read the weights o of the rows; circuit and form read the record if thin. -/
structure Prg (N It : Type) where
  bat : Bool
  (C s nr : ℕ)
  le : C ≤ s
  (Wi Cv : Type)
  [fW : Fintype Wi] [fC : Fintype Cv]
  row : It → (Fin C → N → K) → Fin nr → K
  circ : (Fin nr → K) → Option It → Circ K Wi Cv
  cd : Cv → ℕ
  cd_eq : ∀ o ρ, (circ o ρ).cd = cd
  top : ∀ o ρ w, (circ o ρ).dep w ≤ 4
  view : It → (Fin C → N → K) →ₗ[K] Wi → K
  pub : (Fin nr → K) → It → Wi → K
  φ : (Fin nr → K) → Option It → Dual K (Wi → K)
  weigh : ∀ o ρ io x, (circ o (bif bat then none else some ρ)).Sat (view ρ io + pub o ρ) x →
    φ o (bif bat then none else some ρ) x = ∑ j, o j * row ρ io j
attribute [instance] Prg.fW Prg.fC
/-- Any circuit with rows a_j + Σ_t p_(j,t) y_t, the p public and regrouped under words, is a program (I empty: no regrouping). -/
noncomputable def Prg.of {N It Wi Cv I : Type} [Fintype Wi] [Fintype Cv] [Fintype I] (bat : Bool) {C s nr : ℕ} (le : C ≤ s)
    (G : Option It → Circ K Wi Cv) (cd : Cv → ℕ) (hc : ∀ ρ, (G ρ).cd = cd) (top : ∀ ρ w, (G ρ).dep w ≤ 4)
    (view : It → (Fin C → N → K) →ₗ[K] Wi → K) (pub : It → Wi → K) (a : Option It → Fin nr → Dual K (Wi → K))
    (p : It → Fin nr → I → K) (y : I → Wi) (d : ℕ) (d4 : d ≤ 4) (hd : ∀ ρ t, (G ρ).dep (y t) + bat.toNat ≤ d) : Prg K N It where
  bat := bat; C := C; s := s; nr := nr; le := le
  Wi := Wi ⊕ Option I
  Cv := Cv ⊕ I
  row ρ io j := let m := bif bat then none else some ρ; let v := (G m).val (view ρ io + pub ρ); a m j v + ∑ t, p ρ j t * v (y t)
  circ o ρ := (G ρ).grow y d (bif bat then d else 5) (bif bat then 1 else 0)
    (fun t => by have := hd ρ t; cases bat <;> simp at this ⊢ <;> omega) fun t => ρ.elim 0 fun ρ => ∑ j, o j * p ρ j t
  cd := Sum.elim cd fun _ => bif bat then d else 5
  cd_eq _ ρ := by rw [← hc ρ]; rfl
  top _ ρ := by rintro (w | _ | _); exacts [top ρ w, d4, Nat.zero_le _]
  view ρ := LinearMap.pi (Sum.elim (fun w => LinearMap.proj w ∘ₗ view ρ) 0)
  pub o ρ := Sum.elim (pub ρ) fun t => t.elim 0 fun t => ∑ j, o j * p ρ j t
  φ o ρ := (∑ j, o j • a ρ j) ∘ₗ LinearMap.funLeft K K .inl + LinearMap.proj (.inr none)
  weigh o ρ io x h := Wired.weigh o _ (p ρ) _ _ (((G _).grow_sat _ _ _ _ _ (P := fun t => ∑ j, o j * p ρ j t) fun w =>
    (h w).trans (congrArg (· + _) (by cases w <;> simp))).imp_right (·.trans (sum_congr rfl fun _ _ => by cases bat <;> simp)))

variable {N It Ty : Type} [Fintype N] [Inhabited It] (pr : Ty → Prg K N It) (x : List (Ty × List It))
namespace GroupPlan
abbrev lg := Nat.clog 2
abbrev ty (a : Fin x.length) := pr x[a].1
abbrev cnt (a : Fin x.length) := x[a].2.length
def rc (a : Fin x.length) (i : ℕ) : It := x[a].2.getD i default
/-- The degree bound; the sites. Other caps only refuse more. -/
def Fits : Prop := (∀ a, lg (ty pr x a).nr + lg x.length + lg (cnt x a) ≤ 32) ∧ ∑ a, cnt x a * (ty pr x a).s ≤ 2 ^ 21
abbrev U := Σ a : Fin x.length, Fin (bif (ty pr x a).bat then 1 else cnt x a)
abbrev nU (u : U pr x) := bif (ty pr x u.1).bat then lg (cnt x u.1) else 0
/-- The order of groups on the sites and of eq rounds, places of cover entries, lengths, numbers of cross rounds. -/
structure Ord where
  rk : Fin x.length ↪ ℕ
  us : List (U pr x)
  all : us.Nodup ∧ ∀ u, u ∈ us
  (len kc : ℕ → ℕ)
  pos : ∀ d, (Σ u : U pr x, {z // (ty pr x u.1).cd z = d}) ↪ Fin (len d)
/-- Batched groups with products first. -/
noncomputable instance : Inhabited (Ord pr x) :=
  ⟨⟨⟨fun a => if (ty pr x a).bat ∧ ∃ z, (ty pr x a).cd z ≤ 4 then a else x.length + a, fun a b e => by
    dsimp only at e; split_ifs at e <;> omega⟩, univ.toList, ⟨nodup_toList _, by simp⟩, _, fun _ => 0, fun _ => (Fintype.equivFin _).toEmbedding⟩⟩
abbrev σ := Fin (univ.sup fun a => lg (ty pr x a).nr) ⊕ Fin (lg x.length)
abbrev IB := univ.sup fun a => lg (cnt x a)
variable {pr x} (f : Fits pr x)
/-- Row j of record i of group a weighs et^a eq(r_a, i) th^j. -/
noncomputable def mix : Mix (Σ a, Fin (ty pr x a).nr) (σ pr x) (IB x) 32 where
  mon e := bitMon (Sum.elim (cube _ e.2) (cube _ e.1))
  inj := by
    have k : ∀ {n m : ℕ} (i j : Fin m), lg m ≤ n → cube n i = cube n j → i = j := fun {n m} i j l e => Fin.ext <| by
      have : ∀ i : Fin m, Nat.ofBits (cube n i) = i := fun i => (Nat.ofBits_testBit _ _).trans
        (Nat.mod_eq_of_lt (i.2.trans_le ((Nat.clog_le_iff_le_pow one_lt_two).1 l)))
      rw [← this i, e, this]
    rintro ⟨a, i⟩ ⟨b, j⟩ e
    have e := congrFun ((bitMon_spec (F := ZMod 2)).1 e)
    obtain rfl := k a b le_rfl (funext fun s => e (.inr s))
    rw [k i j (le_sup (f := fun a => lg (ty pr x a).nr) (mem_univ a)) (funext fun s => e (.inl s))]
  n e := lg (cnt x e.1)
  le e := le_sup (f := fun a => lg (cnt x a)) (mem_univ _)
  deg e := le_trans (Nat.add_le_add_right (mon_deg _ _ _ (e.2.2.trans_le (Nat.le_pow_clog one_lt_two _))) _) (f.1 e.1)
variable (l : ℕ) (O : Ord pr x) (c : σ pr x ⊕ Fin (IB x) → K)
/-- Record (a, i) owns the sites c_a + i s_a + m. -/
def no (a : Fin x.length) (i m : ℕ) : ℕ := ∑ b with O.rk b < O.rk a, cnt x b * (ty pr x b).s + (i * (ty pr x a).s + m)
theorem no_lt {a i m} {t : Finset _} (hi : i < cnt x a) (hm : m < (ty pr x a).s) (h : ∀ b, O.rk b ≤ O.rk a → b ∈ t) :
    no O a i m < ∑ b ∈ t, cnt x b * (ty pr x b).s := by
  have := Nat.mul_le_mul_right (ty pr x a).s (Nat.succ_le_of_lt hi)
  have := sum_le_sum_of_subset (f := fun b => cnt x b * (ty pr x b).s) (s := insert a (univ.filter (O.rk · < O.rk a)))
    (insert_subset (h a le_rfl) fun b y => h b (mem_filter.1 y).2.le)
  rw [sum_insert (by simp), Nat.succ_mul, no] at *
  omega
theorem no_inj {a i m a' i' m'} (hi : i < cnt x a) (hm : m < (ty pr x a).s) (hi' : i' < cnt x a') (hm' : m' < (ty pr x a').s)
    (e : no O a i m = no O a' i' m') : a = a' ∧ i = i' ∧ m = m' := by
  obtain rfl : a = a' := O.rk.injective (le_antisymm
    (not_lt.1 fun h => (no_lt O hi' hm' fun b y => mem_filter.2 ⟨mem_univ _, y.trans_lt h⟩).not_ge (e ▸ Nat.le_add_right _ _))
    (not_lt.1 fun h => (no_lt O hi hm fun b y => mem_filter.2 ⟨mem_univ _, y.trans_lt h⟩).not_ge (e ▸ Nat.le_add_right _ _)))
  have e := Nat.add_left_cancel e
  have d := congrArg (· % (ty pr x a).s) e
  simp only [Nat.mul_add_mod_of_lt hm, Nat.mul_add_mod_of_lt hm'] at d
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_right (by omega : 0 < (ty pr x a).s) (by omega), d⟩
def site (a : Fin x.length) (i : ℕ) (m : Fin (ty pr x a).C) : Cube l := cube l (no O a i m)
def pt (k : ℕ) : K := if h : k < IB x then c (.inr ⟨k, h⟩) else 0
noncomputable def wt (u : U pr x) (j : Fin (ty pr x u.1).nr) : K := (bif (ty pr x u.1).bat then 1 else
  eqw (fun k : Fin (lg (cnt x u.1)) => pt c k) (cube _ u.2)) * ((mix f).mon ⟨_, j⟩).prod fun s k => c (.inl s) ^ k
def md (u : U pr x) : Option It := bif (ty pr x u.1).bat then none else some (rc x u.1 u.2)
noncomputable def circ (u : U pr x) : Circ K (ty pr x u.1).Wi (ty pr x u.1).Cv :=
  {(ty pr x u.1).circ (wt f c u) (md u) with cd := (ty pr x u.1).cd, hb := (ty pr x u.1).cd_eq _ _ ▸ Circ.hb _}
noncomputable abbrev prog : Seal.Prog K N l where
  U := U pr x
  Wi u := (ty pr x u.1).Wi
  n := nU pr x
  live u i := Nat.ofBits i + u.2 < cnt x u.1
  us := O.us
  all := O.all
  ds := down (circ f c) O.len O.kc O.pos 5
  view u i := (ty pr x u.1).view (rc x u.1 (Nat.ofBits i + u.2)) ∘ₗ LinearMap.funLeft K _ (site l O u.1 (Nat.ofBits i + u.2))
  pub u i := (ty pr x u.1).pub (wt f c u) (rc x u.1 (Nat.ofBits i + u.2))
  s0 := (fun _ k => pt c k, fun u => (ty pr x u.1).φ (wt f c u) (md u))
def row (io : Cube l → N → F2) (a : Fin x.length) (i : ℕ) := (ty pr x a).row (rc x a i) fun m => up K (io (site l O a i m))
noncomputable def rows (io : Cube l → N → F2) (e : Σ a, Fin (ty pr x a).nr) (i : Cube (lg (cnt x e.1))) : K :=
  if Nat.ofBits i < cnt x e.1 then row l O io e.1 (Nat.ofBits i) e.2 else 0
theorem unit (io) (u : U pr x) (i) : let P := prog f l O c
    P.s0.2 u (wires P.live P.ds (base P.live P.view P.pub fun c => up K (io c)) u i) = if Nat.ofBits i + u.2 < cnt x u.1 then
      (bif (ty pr x u.1).bat then 1 else eqw (fun k : Fin (lg (cnt x u.1)) => pt c k) (cube _ u.2)) *
        ∑ j, (((mix f).mon ⟨u.1, j⟩).prod fun s k => c (.inl s) ^ k) * row l O io u.1 (Nat.ofBits i + u.2) j else 0 := by
  intro P
  by_cases h : Nat.ofBits i + u.2 < cnt x u.1
  · have s := wires_sat (circ f c) O.len O.kc O.pos P.live (base P.live P.view P.pub fun c => up K (io c))
      (fun u w => Nat.lt_succ_of_le ((ty pr x u.1).top _ _ w)) h
    rw [show base P.live P.view P.pub (fun c => up K (io c)) u i = _ from if_pos h] at s
    have m : ∀ (b : Bool) n (i : Cube (bif b then n else 0)) (k : ℕ), (bif b then none else some (rc x u.1 (Nat.ofBits i + k))) =
      bif b then none else some (rc x u.1 k) := by rintro (_ | _) _ i _ <;> simp
    have k := (ty pr x u.1).weigh (wt f c u) (rc x u.1 (Nat.ofBits i + u.2)) fun m => up K (io (site l O u.1 (Nat.ofBits i + u.2) m))
    rw [m] at k
    rw [if_pos h, mul_sum]
    exact (k _ s).trans (sum_congr rfl fun _ _ => mul_assoc _ _ _)
  · exact (congrArg _ (if_neg h)).trans ((map_zero _).trans (if_neg h).symm)
theorem mle_sum {n M : ℕ} {R : Type} [Fintype R] (o : R → K) (g : ℕ → R → K) (r : Fin n → K) :
    mle (fun i : Cube n => if Nat.ofBits i < M then ∑ j, o j * g (Nat.ofBits i) j else 0) r =
    ∑ j, o j * mle (fun i : Cube n => if Nat.ofBits i < M then g (Nat.ofBits i) j else 0) r := by
  simp only [mle, smul_eq_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  split_ifs
  exacts [(mul_sum _ _ _).trans (sum_congr rfl fun _ _ => mul_left_comm _ _ _), by simp]
theorem start (io) : (prog f l O c).val io = (mix f).val (rows l O io) c := by
  unfold Seal.Prog.val claim Mix.val
  rw [Fintype.sum_sigma, Fintype.sum_sigma]
  refine sum_congr rfl fun a _ => ?_
  have e : (fun k : Fin (lg (cnt x a)) => pt c k) = fun k => c (.inr (k.castLE (le_sup (f := fun a => lg (cnt x a)) (mem_univ a)))) :=
    funext fun k => dif_pos _
  have k := sum_units (ty pr x a).bat (Nat.le_pow_clog one_lt_two (cnt x a)) (pt c) fun i =>
    ∑ j, (((mix f).mon ⟨a, j⟩).prod fun s k => c (.inl s) ^ k) * row l O io a i j
  rw [mle_sum] at k
  refine .trans (sum_congr rfl fun u _ => ?_) (k.trans (by rw [e]; rfl))
  rw [← funext (unit f l O c io ⟨a, u⟩)]
  exact map_mle ((ty pr x a).φ _ _).toAffineMap _ _
/-- The bits, from the depths that have products. -/
noncomputable def bits : ℕ → List ℕ
  | 0 => []
  | d + 1 => ((O.us.flatMap fun u => if Nonempty {z // (ty pr x u.1).cd z = d} then List.replicate (nU pr x u) (5 + 1) else []) ++
      if Nonempty (Σ u : U pr x, {z // (ty pr x u.1).cd z = d}) then List.replicate (O.kc d) (5 + 2) ++ [5 + 1] else []) ++ bits d
theorem bits_eq (d) : (down (circ f c) O.len O.kc O.pos d).flatMap (Depth.bits O.us 5 (nU pr x)) = bits O d := by
  induction d with
  | zero => rfl
  | succ d ih => exact congrArg (_ ++ ·) ih
end GroupPlan

variable {B K' Yy J Pos Col : Type} [Field B] [Fintype B] [Algebra B K] [Inhabited Col] [Field K'] [Fintype K'] [Algebra F2 K']
  [CharP K' 2] [Fintype Yy] [DecidableEq Yy] [Fintype J] {S : Sys} {F : Fmt S} {is : F.Is} {P : Par S.Hash}
/-- (Out, In) of a call with input v: twelve rounds. -/
def _root_.Seal.Kp.io (p : Kp Yy) (v : Fin 5 × Yy → F2) := Sum.elim (p.perm 3 v) v
variable (K') in
/-- Any four double stages on 2^9 · 4 entries that compute (Out, In) from w. -/
structure Stages (p : Kp Yy) where
  Mid : Type
  LA : ℕ → Layer K' (Mid → K') (Fin 5 × Yy ⊕ Fin 5 × Yy → K') 9 4
  LB : ℕ → Layer K' (Fin 5 × Yy ⊕ Fin 5 × Yy → K') (Mid → K') 9 4
  gates : ∀ w, st LA LB 4 (up K' (Sum.elim w w)) = up K' (p.io (p.In 3 w))
/-- The gates, with ANY forms a, b, k that write them. -/
def Stages.of {p : Kp Yy} (em : Option (Cv Yy) ↪ Cube 9 × Fin 4) (LA : ℕ → Layer K' _ _ 9 4) (LB : ℕ → Layer K' _ _ 9 4)
    (a : ∀ k, (LA k).gate = (LAk (K := K') p em 3 k).gate) (b : ∀ k, (LB k).gate = (LBk (K := K') p em 3 k).gate) : Stages K' p :=
  ⟨_, LA, LB, fun w => Eq.trans (by simp only [st, a, b]) (Seal.gates p em 3 w)⟩
/-- The plan of a list that fits: an inhabitant of Plan for every list that fits. -/
noncomputable def GroupPlan.plan {pr : Ty → Prg K (Fin 5 × Yy ⊕ Fin 5 × Yy) It} {x} (f : GroupPlan.Fits pr x) (l : ℕ) (O : GroupPlan.Ord pr x) (p : Kp Yy)
    (ι : K ≃+* K') (em : Stages K' p) : Plan K K' (Fin 5 × Yy) l :=
  { E := _, σ := _, Mid := _, L := _, D := 32, j := 9, e := 4, nd := 4, mix := GroupPlan.mix f, row := GroupPlan.rows l O, prog := GroupPlan.prog f l O
    start := fun io c => GroupPlan.start f l O c io, ι := ι, LA := em.LA, LB := em.LB, io := fun w => p.io (p.In 3 w)
    gates := em.gates }
theorem GroupPlan.plan_rows {pr : Ty → Prg K (Fin 5 × Yy ⊕ Fin 5 × Yy) It} {x} (f : GroupPlan.Fits pr x) (l O p) (ι : K ≃+* K') (em w) :
    (GroupPlan.plan f l O p ι em).Rows w ↔ ∀ a, ∀ i < GroupPlan.cnt x a,
      (GroupPlan.ty pr x a).row (GroupPlan.rc x a i) (fun m => up K (p.io (p.In 3 (w (GroupPlan.site l O a i m))))) = 0 := by
  refine ⟨fun h a i lt => funext fun j => ?_, fun h e i => ite_eq_right_iff.2 fun lt => congrFun (h _ _ lt) _⟩
  have e : Nat.ofBits (cube (GroupPlan.lg (GroupPlan.cnt x a)) i) = i :=
    (Nat.ofBits_testBit _ _).trans (Nat.mod_eq_of_lt (lt.trans_le (Nat.le_pow_clog one_lt_two _)))
  have : GroupPlan.rows _ _ _ ⟨a, j⟩ (cube _ i) = 0 := h ⟨a, j⟩ (cube _ i)
  rwa [GroupPlan.rows, e, if_pos lt] at this
variable (B K K' Yy J Pos Col) in
/-- The seal of a branch: programs by type, orders, the permutation and its stages, a verifier built to each entry, field maps. key y is what step 0
hashes of item y; kind τ y, that V may give y type τ. eq says, one way, for one record, that inputs that meet the rows give data
that pass. Binding is built in: programs read key y and step 1's coins only. -/
structure Types (Z : Reads (F.heads is) P) where
  (Ty It Ex : Type)
  [iI : Inhabited It]
  pr : Ty → Prg K (Fin 5 × Yy ⊕ Fin 5 × Yy) It
  ord : ∀ x, GroupPlan.Ord pr x
  p : Kp Yy
  ι : K ≃+* K'
  em : Stages K' p
  sb : Fin 5 × Yy ↪ Fin 200 × Fin 8
  jb : Fin 16 × Fin 8 ↪ J
  e : Basis J F2 K
  es : J → K
  dual : ∀ j j', Algebra.trace F2 K (es j * e j') = if j' = j then 1 else 0
  cards : Fintype.card B = 2 ^ 32 ∧ Fintype.card K = 2 ^ 128
  Y : {E // E ∈ ents} → Type
  [fY : ∀ E, Fintype (Y E)]
  Sg : ∀ E, (ℕ → ℝ≥0) → BlockRowFolds.Stage K (Y E) × IStage Pos Col K (Y E)
  built : ∀ E, Seal.Built B E.1.top E.1.ins (Y E) (Sg E)
  κ : ∀ E, Fin E.1.lv0.w × Fin E.1.lv0.k ↪ Y E
  key : Shown S → It
  kind : Ty → Shown S → Prop
  dec : ∀ τ, It → (Fin (pr τ).C → Fin 5 × Yy → F2) → Data F
  eq : ∀ τ y v, kind τ y → (pr τ).row (key y) (fun m => up K (p.io (v m))) = 0 → Z.Passes (y.fill (dec τ (key y) v))
attribute [instance] Types.iI Types.fY
namespace Types
variable {Z : Reads (F.heads is) P} (Θ : Types K B K' Yy J Pos Col Z) (d0 : Data F)
/-- Lists that fit, with any further data. -/
abbrev Sh := {x // GroupPlan.Fits Θ.pr x} × Θ.Ex
/-- The first entry that holds the sites. -/
noncomputable def ent (x : Θ.Sh) : {E // E ∈ ents} := ⟨_, List.mem_of_find?_eq_some (first_entry x.1.2.2).choose_spec.1⟩
def At (x : Θ.Sh) (y : Shown S) (z : Fin x.1.1.length × ℕ) : Prop :=
  z.2 < GroupPlan.cnt _ z.1 ∧ Θ.kind x.1.1[z.1].1 y ∧ GroupPlan.rc _ z.1 z.2 = Θ.key y
noncomputable def lists : Lists B K K' (Fin 5 × Yy) J Pos Col Z where
  Sh := Θ.Sh
  E x := Θ.ent x
  hE x := (Θ.ent x).2
  Y x := Θ.Y (Θ.ent x)
  Sg x := Θ.Sg (Θ.ent x)
  built x := Θ.built _
  l x := GroupPlan.lg (Θ.ent x).1.J
  T x := GroupPlan.plan x.1.2 _ (Θ.ord _) Θ.p Θ.ι Θ.em
  hD _ := le_rfl
  bd x := GroupPlan.bits (Θ.ord x.1.1) 5
  hb x c := GroupPlan.bits_eq x.1.2 _ c 5
  loc x := Ent.loc (ents_hold _ (Θ.ent x).2).shape ⟨Nat.ofBits, fun a b e => funext fun i => by
    rw [← Nat.testBit_ofBits_lt a _ i.2, e, Nat.testBit_ofBits_lt]⟩ Θ.sb Θ.jb (Θ.κ _)
  e := Θ.e
  es := Θ.es
  dual := Θ.dual
  cards := Θ.cards
  has x y := ∃ z, Θ.At x y z
  dec x w y := if h : ∃ z, Θ.At x y z then Θ.dec _ (Θ.key y) fun m => Θ.p.In 3 (w (GroupPlan.site _ (Θ.ord _) h.choose.1 h.choose.2 m)) else d0
  eq x w y r h := by
    rw [dif_pos h]
    exact Θ.eq _ _ _ h.choose_spec.2.1 (h.choose_spec.2.2 ▸ (GroupPlan.plan_rows _ _ _ _ _ _ _).1 r _ _ h.choose_spec.1)
end Types
end LoggedLedger
