import TowerProofs.NodeLanes
/-! The accumulating lane and the node, with their soundness at IOP level. -/
open Finset Classical
set_option linter.unusedSectionVars false
namespace TowerProofs
open IP
variable {K E Msg Cell S : Type} [Field K] [Fintype K] [CharP K 2] [Field E] [Fintype E] [CharP E 2]
/-- Claims c < 2^kv: <Tb c, tensor of 8 vectors> = value. Group i has gb i index bits; the vector of group i is factor fa c i, or e_0.
Entry t of factor m is the d-form of slot sl m t; the value is the d-form of slot vs c. -/
structure Clms (K : Type) where
  (kv nf gbe : ℕ)
  gb : ℕ → ℕ
  Tb : T2 K
  (fa sl : ℕ → ℕ → Option ℕ)
  grp : ℕ → ℕ
  vs : ℕ → Option ℕ
def rd1 (n : ℕ) (d : ℕ → K) (p : Option ℕ) : K := rd n (fun J _ => d J) p 0
theorem ip_push' {ι : Type} (I : Finset ι) (co : ι → K) (pl n d) : ip n (push I co pl) d = ∑ x ∈ I, co x * rd1 n d (pl x) := Sf_push I co _ n (fun J _ => d J) 0
namespace Clms
variable (A : Clms K)
def off (g : ℕ) : ℕ := ∑ i ∈ range g, A.gb i
def chunk (pt : List K) (i : ℕ) : List K := (pt.drop (A.off i)).take (A.gb i)
def tens (x : T2 K) : ℕ → ℕ → K
  | 0, _ => 1
  | g + 1, y => tens x g (y % 2 ^ A.off g) * x g (y / 2 ^ A.off g)
def vec (n : ℕ) (d : ℕ → K) (c i : ℕ) : ℕ → K := (A.fa c i).elim (eqT []) fun m t => rd1 n d (A.sl m t)
/-- all claims hold on the d-values -/
def Holds (n : ℕ) (d : ℕ → K) : Prop := ∀ c < 2 ^ A.kv, rd1 n d (A.vs c) = ip (A.off 8) (A.Tb c) (A.tens (A.vec n d c) 8)
theorem mle_tens (pt : List K) (x) : ∀ g, A.off g ≤ pt.length → mle (pt.take (A.off g)) (A.tens x g) = ∏ i ∈ range g, mle (A.chunk pt i) (x i)
  | 0, _ => by simp [off, tens, mle]
  | g + 1, h => by
    have e : A.off (g + 1) = A.off g + A.gb g := sum_range_succ _ _
    have l : (pt.take (A.off g)).length = A.off g := by simp; omega
    have := folds_flat (pt.take (A.off g)) (A.chunk pt g) (fun a b => A.tens x g a * x g b) 0
    rw [prod_range_succ, ← mle_tens pt x g (by omega), e, List.take_add, mle_eq (pt.take (A.off g))]
    rw [l] at this ⊢
    refine this.trans ?_
    have := mle_lin (A.chunk pt g) (x g) 0 (ip (A.off g) (eqT (pt.take (A.off g))) (A.tens x g)) 0
    simp only [zero_mul, add_zero] at this
    rw [← this, mle]; congr; funext b; simp only [ip, sum_mul, mul_assoc]
noncomputable def kt (η pt : List K) (m : ℕ) : ℕ → K :=
  if m < A.nf then push (range (2 ^ (A.chunk pt (A.grp m)).length)) (eqT (A.chunk pt (A.grp m))) (A.sl m) else push (range (2 ^ A.kv)) (eqT η) A.vs
def Q (η pt : List K) (κ : K) (f : ℕ → K) : K :=
  ∑ c ∈ range (2 ^ A.kv), eqT η c * (mle pt (A.Tb c) * ∏ i ∈ range 8, (A.fa c i).elim (mle (A.chunk pt i) (eqT [])) f) + κ * f A.nf + κ ^ 2 * f (A.nf + 1)
def OK : Prop := A.gbe ≤ 8 ∧ A.nf + 1 ≤ 2 ^ A.gbe ∧ ∀ c i m, A.fa c i = some m → m < A.nf ∧ A.grp m = i
end Clms
namespace Slot
variable (dK : Msg → ℕ → K) (P : Slot K) (s : Src K Cell) (x : T3 K) (nJ : ℕ) (W : T2 K) (A : Clms K)
noncomputable def klane (c0 : Cell → Option ((Fin A.kv → K) × (Fin P.ln → K))) (c1 : Cell → Option ((Fin P.n → K) × K)) : IP Msg Cell (Cl2 K) :=
  chal c0 fun c => send 16 fun V => (qrounds dK (s.ch 1) (A.off 8) (dK V 0)).bind fun a => chal c1 fun k =>
  (rounds (s.ch 3) 128 (fun rs v m x => v + (List.ofFn c.2).getD rs.length 0 * ∑ j ∈ range 8, dK m j + ∑ j ∈ range 8, dK m j * x ^ (j + 1)) P.ln []
    (a.2 + k.2 * dK V 0)).bind fun r => send (16 * (A.nf + 2)) fun f => check (r.2 = A.Q (List.ofFn c.1) a.1 k.2 (dK f)) <| chal (s.ch A.gbe) fun be =>
  P.tail dK s x (List.ofFn k.1) r.1 (fun p => ∑ m ∈ range (A.nf + 1), be ^ (m + 1) * A.kt (List.ofFn c.1) a.1 m p)
    (∑ m ∈ range (A.nf + 1), be ^ (m + 1) * dK f m + dK f (A.nf + 1))
/-- the rows of every client -/
def Rows : Prop := ∀ j < 2 ^ P.ln, ∀ q < 2 ^ P.n, P.err (P.val (P.env x nJ W j)) q = 0
variable [Fintype Cell] {ε : ℝ} {s}
/-- soundness of the accumulating lane -/
theorem klane_safe (hs : s.OK ε) (hA : A.OK) {c0 c1} (h0 : Draw ε ((A.kv + P.ln) / Fintype.card K) c0) (h1 : Draw ε ((P.n + 2) / Fintype.card K) c1)
    (h : ¬ (P.Rows x nJ W ∧ ∀ j < 2 ^ P.ln, A.Holds P.n (P.val (P.env x nJ W j) 3))) : Safe ε (Cl2.False nJ W) (P.klane dK s x A c0 c1) := by
  set g := fun j => P.val (P.env x nJ W j)
  let Er := fun (r : List K) q => ∑ j ∈ range (2 ^ P.ln), eqT r j * P.err (g j) q
  let U := fun (r : List K) c y => ∑ j ∈ range (2 ^ P.ln), eqT r j * A.tens (A.vec P.n (g j 3) c) 8 y
  let V := fun (η r : List K) => ∑ j ∈ range (2 ^ P.ln), eqT r j * ∑ c ∈ range (2 ^ A.kv), eqT η c * rd1 P.n (g j 3) (A.vs c)
  have q0 : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  refine safe_chal h0 (fun c => ¬ ((∃ q < 2 ^ P.n, Er (List.ofFn c.2) q ≠ 0) ∨ V (List.ofFn c.1) (List.ofFn c.2) ≠
    ∑ k ∈ range (2 ^ A.kv), eqT (List.ofFn c.1) k * ip (A.off 8) (A.Tb k) (U (List.ofFn c.2) k))) ?_ fun c z V0 => ?_
  · rw [add_div]
    rcases not_and_or.mp h with h | h
    · simp only [Rows, not_forall] at h
      obtain ⟨j, hj, q, hq, h⟩ := h
      refine (pr_prod (by positivity) fun η => (pr_mono fun r e => ?_).trans (eq_nz (f := fun j => P.err (g j) q) ⟨j, hj, h⟩)).trans (le_add_of_nonneg_left (by positivity))
      by_contra n; exact e (.inl ⟨q, hq, n⟩)
    · simp only [Clms.Holds, not_forall] at h
      obtain ⟨j, hj, k, hk, h⟩ := h
      refine (pr_prod2 (by positivity) fun η n => ?_).trans (add_le_add (eq_nz (f := fun k => rd1 P.n (g j 3) (A.vs k) -
        ip (A.off 8) (A.Tb k) (A.tens (A.vec P.n (g j 3) k) 8)) ⟨k, hk, sub_ne_zero.mpr h⟩) le_rfl)
      refine (pr_mono fun r e => ?_).trans (eq_nz (f := fun j => ∑ k ∈ range (2 ^ A.kv), eqT (List.ofFn η) k * (rd1 P.n (g j 3) (A.vs k) -
        ip (A.off 8) (A.Tb k) (A.tens (A.vec P.n (g j 3) k) 8))) ⟨j, hj, n⟩)
      simp only [mul_sub, sum_sub_distrib, sub_eq_zero]
      refine (not_not.mp (not_or.mp e).2).trans ?_
      simp only [U, ip, mul_sum]; symm
      rw [sum_comm]; refine sum_congr rfl fun _ _ => ?_
      rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  set η := List.ofFn c.1
  set r0 := List.ofFn c.2
  refine Safe.bind (φ := fun a => a.1.length = A.off 8 ∧ ((∃ q < 2 ^ P.n, Er r0 q ≠ 0) ∨ a.2 ≠ ∑ k ∈ range (2 ^ A.kv), eqT η k * (mle a.1 (A.Tb k) * mle a.1 (U r0 k)) ∨
    dK V0 0 ≠ V η r0)) ?_ fun a y => ?_
  · by_cases e : (∃ q < 2 ^ P.n, Er r0 q ≠ 0) ∨ dK V0 0 ≠ V η r0
    · exact (safe_rounds0 hs.1 _ _ _).mono fun a y => ⟨by simpa using y, e.imp_right .inr⟩
    · rw [not_or, not_not] at e
      refine (qrounds_safe dK (hs.d 1) (fun n rs => ∑ k ∈ range (2 ^ A.kv), eqT η k * ip n (folds rs (A.Tb k)) (folds rs (U r0 k)))
        (fun n rs => Deg.sum _ fun k _ => Deg.cmul _ (by simpa using ip_deg _ _ _)) (fun n rs => by simp only [folds_snoc, ip_succ n, mul_add, sum_add_distrib])
        (e.2 ▸ (not_not.mp z).resolve_left e.1)).mono fun a y => ⟨y.2, .inr (.inl (by simpa only [ip, mle, pow_zero, sum_range_one] using y.1))⟩
  refine safe_chal h1 (fun k => ∑ i ∈ range 3, k.2 ^ i * [a.2, dK V0 0, 0].getD i 0 = ∑ i ∈ range 3, k.2 ^ i * [∑ k ∈ range (2 ^ A.kv), eqT η k *
    (mle a.1 (A.Tb k) * mle a.1 (U r0 k)), V η r0, ∑ q ∈ range (2 ^ P.n), eqT (List.ofFn k.1) q * Er r0 q].getD i 0) ?_ fun k z => ?_
  · rw [add_div]
    rcases y.2 with y | y
    · refine (pr_prod2 (by positivity) fun ν n => ?_).trans (add_le_add (eq_nz y) le_rfl)
      dsimp only; exact pow_ne ⟨2, by norm_num, Ne.symm n⟩ (by norm_num)
    · refine (pr_prod (by positivity) fun ν => ?_).trans (le_add_of_nonneg_left (by positivity))
      dsimp only; exact pow_ne (y.elim (fun y => ⟨0, by norm_num, y⟩) fun y => ⟨1, by norm_num, y⟩) (by norm_num)
  set ν := List.ofFn k.1
  let tf := fun (G : ℕ → ℕ → K) m => if m < A.nf + 1 then ip P.n (A.kt η a.1 m) (G 3) else P.R ν G
  refine (safe_rounds (hs.d 3 (a := (8 : ℕ))) (fun n rs v => n + rs.length = P.ln ∧ v ≠ eqv r0 (fun G : ℕ × ℕ → K => A.Q η a.1 k.2 (tf fun k p => G (k, p)))
    (fun m j => g j m.1 m.2) n rs) (fun n rs v m i => ?_) P.ln [] _ ⟨rfl, fun e => z ?_⟩).bind fun r w f => safe_check fun c2 => ?_
  · refine le_trans (pr_mono fun x e => ?_) (eq_step (d := 8) (h := fun x => v + r0.getD rs.length 0 * ∑ j ∈ range 8, dK m j +
      ∑ j ∈ range 8, dK m j * x ^ (j + 1)) (fun f hf => ?_) (by simp [r0]; omega) ?_ ?_ i.2)
    · by_contra n; exact e ⟨by simp; omega, n⟩
    · have d1 : ∀ m < A.nf + 1, Deg 1 fun x => tf (fun k p => f (k, p) x) m := fun m hm => by
        simp only [tf, if_pos hm]; exact Deg.sum _ fun p _ => Deg.cmul _ (hf _)
      have d2 : Deg 8 fun x => tf (fun k p => f (k, p) x) (A.nf + 1) := by simp only [tf, lt_irrefl, if_false]; exact (P.R_deg ν f hf).le (by norm_num)
      unfold Clms.Q
      refine ((Deg.sum _ fun c _ => Deg.cmul _ (Deg.cmul _ ((Deg.prod (range 8) fun i _ => ?_).le (by simp)))).add
        (Deg.cmul _ ((d1 A.nf (by omega)).le (by norm_num)))).add (Deg.cmul _ d2)
      cases e : A.fa c i with
      | none => exact Deg.const _
      | some m => exact d1 m (by have := (hA.2.2 _ _ _ e).1; omega)
    · exact (Deg.const _).add (Deg.sum _ fun j hj => Deg.cmul _ ((Deg.pow _).le (by have := mem_range.mp hj; omega)))
    · simp only [zero_pow (Nat.succ_ne_zero _), mul_zero, sum_const_zero, one_pow, mul_one]
      linear_combination (r0.getD rs.length 0 * ∑ j ∈ range 8, dK m j) * two0 (K := K)
  · simp only [sum_range_succ _ 2, sum_range_succ _ 1, sum_range_one, List.getD_cons_succ, List.getD_cons_zero, pow_zero, pow_one, one_mul, mul_zero, add_zero]
    rw [e]
    simp only [eqv, List.length_nil, List.drop_zero, folds_nil, Clms.Q, U, V, Er, mle, folds_sum, mul_sum (range (2 ^ P.ln))]
    rw [sum_comm (s := range (2 ^ A.kv)), sum_comm (s := range (2 ^ P.n)), mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    simp only [tf, lt_irrefl, Nat.lt_succ_self, if_true, if_false, R_eq, Clms.kt, ip_push', mul_add, mul_sum]
    congr 1; congr 1
    · refine sum_congr rfl fun c _ => ?_
      have := A.mle_tens a.1 (A.vec P.n (g j 3) c) 8 y.1.ge
      rw [← y.1, List.take_length, mle] at this
      rw [this, prod_congr rfl (g := fun i => mle (A.chunk a.1 i) (A.vec P.n (g j 3) c i)) fun i _ => ?_]; · ring
      rw [Clms.vec]
      cases e : A.fa c i with
      | none => rfl
      | some m =>
        obtain ⟨l, rfl⟩ := hA.2.2 _ _ _ e
        simp only [Option.elim, if_pos l, if_pos (Nat.lt_succ_of_lt l), ip_push', mle_eq]; rfl
    · exact sum_congr rfl fun _ _ => by ring
    · exact sum_congr rfl fun _ _ => by ring
  have w1 := w.1.2
  rw [eqv_end _ _ (by simpa [r0] using w.2), c2] at w1
  simp only [g, val_mle] at w1
  generalize hρ : P.val (P.fenv x nJ W r.1) = G at w1
  have : ∃ m < A.nf + 2, (if m = 0 then dK f (A.nf + 1) else dK f (m - 1)) ≠ if m = 0 then tf G (A.nf + 1) else tf G (m - 1) := by
    by_contra n; push Not at n
    have n1 : ∀ m < A.nf + 1, dK f m = tf G m := fun m hm => by simpa using n (m + 1) (by omega)
    refine w1 ?_
    rw [Clms.Q, Clms.Q, n1 _ (by omega), show dK f (A.nf + 1) = tf G (A.nf + 1) by simpa using n 0 (by omega)]; congr 2
    refine sum_congr rfl fun c _ => congrArg _ (congrArg _ (prod_congr rfl fun i _ => ?_))
    cases e : A.fa c i with
    | none => rfl
    | some m => exact n1 m (by have := (hA.2.2 _ _ _ e).1; omega)
  refine safe_chal (hs.d A.gbe hA.1 le_rfl) _ (pow_ne this (by exact_mod_cast Nat.succ_le_succ hA.2.1)) fun be n =>
    P.tail_safe dK x nJ W hs (by simpa using w.2) fun e => n ?_
  rw [sum_range_succ', sum_range_succ' _ (A.nf + 1)]
  simp only [Nat.succ_ne_zero, if_false, if_true, Nat.add_sub_cancel, pow_zero, one_mul]
  rw [e, hρ, add_comm]; congr 1
  · simp only [ip, sum_mul]; rw [sum_comm]
    exact sum_congr rfl fun m hm => by simp only [tf, if_pos (mem_range.mp hm), ip, mul_sum, mul_assoc]
  · simp [tf]
end Slot
/-- the part common to all ranks -/
structure Core (K Msg Cell S : Type) [Field K] where
  dK : Msg → ℕ → K
  s : Src K Cell
  C : LC K
  sp : Split K
  TF : ℕ → K
  cd : K → ℕ → K
  Y : Sys K
  top : Cell → Option (Sys.Top K Y.ne)
  (dp nl nJ : ℕ)
  L0 : Lv K Cell S
  Ls : List (Lv K Cell S)
namespace Core
variable (N : Core K Msg Cell S) (mid : S → IP Msg Cell (ℕ → Cl2 K))
def pair (g : ℕ → Cl2 K) (c : ℕ → Claim K) (k : ℕ) : Pair K := if k < N.nl then ⟨k, (g k).U, (g k).w, (g k).pb⟩ else ⟨k, (c (k - N.nl)).U, (c (k - N.nl)).w, 0⟩
/-- root and pins; layers; the statement x, as table 1 with one position; the lanes; the end batching; S; levels. Output: x, the fold coins, the clear vector. -/
noncomputable def V : IOP Msg Cell S (S × List (List K) × (ℕ → K)) :=
  N.L0.com N.dK fun P => (N.Y.run N.dK N.s N.C N.top N.dp).andThen fun c => .commit 1 <| .read 1 0 fun x => ((mid x).bind fun g =>
    batch N.dK N.s N.sp N.TF (N.nl + (N.dp + 1)) (N.nl + (N.dp + 1)) (fun k => if k < N.nl then (g k).v else (c (k - N.nl)).v) (N.pair g c)).andThen fun b =>
    (opn N.dK (N.s.ch 1) N.Ls N.L0 0 2 P b.1 b.2).bind fun o => .ret (x, o)
def bits (f : ℕ → K) (J u : ℕ) : K := N.cd (f (N.sp.ug u + 64 * J)) (N.sp.uc u)
/-- the extractor -/
noncomputable def X (T : List (Tab S)) (o : S × List (List K) × (ℕ → K)) : T2 K := N.bits (ext T o.2.2 N.Ls N.L0 0 2 o.2.1)
variable [Fintype Cell]
structure OK (ε : ℝ) : Prop where
  s : N.s.OK ε
  C : N.C.OK
  Y : N.Y.Bits
  top : Draw ε ((142 + N.Y.ne) / Fintype.card K) N.top
  np : N.nl + (N.dp + 1) ≤ 9
  TF : Indep N.TF
  cd : ∀ a c, Bit (N.cd a c)
  span : ∀ a, a ^ 2 ^ 32 = a → a = ∑ c ∈ range 32, N.TF c * N.cd a c
  gen : ∀ x I, N.L0.c.gen x I ^ 2 ^ 32 = N.L0.c.gen x I
  dec : ∀ t ρ, N.L0.dec t ρ ^ 2 ^ 32 = N.L0.dec t ρ
  nv : N.L0.R + N.L0.nv = 6 + N.nJ
  L0 : ∃ θ, N.L0.OK ε θ
  Ls : Chain ε N.L0 N.Ls
variable {N mid} {ε : ℝ} (h : N.OK ε)
include h
theorem sub {T f} (s : Sup (2 ^ N.L0.R * N.L0.c.k) f) (a : N.L0.c.k ≤ #(N.L0.c.ag N.L0.R (N.L0.orc T 0) f)) (i) : f i ^ 2 ^ 32 = f i := by
  obtain ⟨θ, o⟩ := h.L0
  by_contra n
  refine absurd (Code.ag_inter (u := N.L0.orc T 0) o.dist s (g := fun i => f i ^ 2 ^ 32) (fun i hi => by simp only [s i hi]; exact zero_pow (by positivity))
    fun e => n (congrFun e i).symm) (not_lt.mpr (a.trans (card_le_card fun x m => mem_inter.mpr ⟨m, ?_⟩)))
  obtain ⟨t, e, b⟩ := N.L0.c.mem_ag.mp m
  refine N.L0.c.mem_ag.mpr ⟨t, e, fun ρ r => ?_⟩
  obtain ⟨t, -, rfl⟩ := Option.map_eq_some_iff.mp e
  rw [← h.dec, ← b ρ r]
  simp only [Code.col, Code.enc, fr_sum, mul_pow, h.gen]
theorem sound {R : S → T2 K → Prop} (hm : ∀ W, (∀ J u, Bit (W J u)) → ∀ x, ¬ R x W → Safe ε (fun g => ∃ l < N.nl, (g l).False N.nJ W) (mid x)) :
    IOP.Safe ε (fun T o => (T[1]?.bind fun t => t 0) = some o.1 ∧ N.Y.Rows N.nJ (N.X T o) N.dp ∧ R o.1 (N.X T o)) (N.V mid) [] := by
  obtain ⟨θ, o⟩ := h.L0
  refine Lv.com_safe _ o fun u P f hp => ?_
  have op := fun t => opn_safe N.dK h.s.1 (h.s.d 1) N.Ls N.L0 o h.Ls (T := [] ++ [u] ++ [t]) (l := 0) (n := 2) ⟨rfl, two_pos⟩ hp
  by_cases hf : ∀ i, f i ^ 2 ^ 32 = f i
  swap
  · exact (safe_true h.s.1 _ fun _ => trivial).andThen fun _ _ t m _ => (safe_true h.s.1 _ fun _ => trivial).andThen fun b _ => (IOP.safe_bind _ _ _).mpr
      (IOP.Safe.mono le_rfl (fun T a _ y => absurd (sub h (hp.sup o) y.2.2) hf) (op _ _ _))
  have hW : ∀ J u, Bit (N.bits f J u) := fun _ _ => h.cd _ _
  refine Safe.andThen (φ := fun c => ¬ N.Y.Rows N.nJ (N.bits f) N.dp → ∃ j ≤ N.dp, (c j).False N.nJ (N.bits f)) ?_ fun c x t m em =>
    Safe.andThen (φ := fun b => ¬ (N.Y.Rows N.nJ (N.bits f) N.dp ∧ R m (N.bits f)) → b.2 ≠ ip (6 + N.nJ) b.1 f)
      (Safe.bind (φ := fun g => ¬ R m (N.bits f) → ∃ l < N.nl, (g l).False N.nJ (N.bits f)) ?_ fun g y => ?_)
      fun b x => (IOP.safe_bind _ _ _).mpr (IOP.Safe.mono le_rfl (fun T a p y => ?_) (op _ _ _))
  · by_cases a : N.Y.Rows N.nJ (N.bits f) N.dp
    · exact safe_true h.s.1 _ fun _ x => absurd a x
    · exact (Sys.run_safe _ h.Y hW h.C h.s h.top a).mono fun _ x _ => x
  · by_cases a : R m (N.bits f)
    · exact safe_true h.s.1 _ fun _ x => absurd a x
    · exact (hm _ hW m a).mono fun _ x _ => x
  swap
  · obtain ⟨_, rfl⟩ := p
    refine ⟨em, ?_⟩
    show N.Y.Rows _ (N.bits (ext _ a.2 N.Ls N.L0 0 2 a.1)) _ ∧ R _ (N.bits (ext _ a.2 N.Ls N.L0 0 2 a.1))
    rw [y.2.1]; by_contra n; exact x n (h.nv ▸ y.1.symm)
  by_cases r : N.Y.Rows N.nJ (N.bits f) N.dp ∧ R m (N.bits f)
  · exact safe_true h.s.1 _ fun _ x => absurd r x
  have pc : ∀ k, (N.pair g c k).c = k := fun k => by unfold pair; split_ifs <;> rfl
  refine (batch_safe _ _ _ h.s h.TF h.np h.np (fun k hk => by rwa [pc]) (B := fun J g c => N.cd (f (g + 64 * J)) c)
    (fun _ _ _ => h.cd _ _) (fun i => by rw [Nat.mod_add_div]; exact h.span _ (hf i)) ?_).mono fun _ z _ => z
  simp only [pc, filter_eq']
  rcases not_and_or.mp r with a | a
  · obtain ⟨j, hj, e⟩ := x a
    refine ⟨N.nl + j, by omega, ?_⟩
    simp [pair, hj]; exact e
  · obtain ⟨l, hl, e⟩ := y a
    refine ⟨l, by omega, ?_⟩
    simp [pair, hl, show l < N.nl + (N.dp + 1) by omega]; exact e
/-- The node, ranks above 1: calls, rows and claims of every client -/
theorem merge (hl : 0 < N.nl) (P : Slot K) (A : Clms K) (hA : A.OK) (dX : S → T3 K) {c0 c1} (h0 : Draw ε ((A.kv + P.ln) / Fintype.card K) c0)
    (h1 : Draw ε ((P.n + 2) / Fintype.card K) c1) :
    IOP.Safe ε (fun T o => (T[1]?.bind fun t => t 0) = some o.1 ∧ N.Y.Rows N.nJ (N.X T o) N.dp ∧ P.Rows (dX o.1) N.nJ (N.X T o) ∧ ∀ j < 2 ^ P.ln, A.Holds P.n (P.val (P.env (dX o.1) N.nJ (N.X T o) j) 3))
      (N.V fun x => (P.klane N.dK N.s (dX x) A c0 c1).bind fun g => .ret fun _ => g) [] :=
  sound h (R := fun x W => P.Rows (dX x) N.nJ W ∧ ∀ j < 2 ^ P.ln, A.Holds P.n (P.val (P.env (dX x) N.nJ W j) 3))
    fun W _ x n => (P.klane_safe _ _ _ _ _ h.s hA h0 h1 n).bind fun _ a => ⟨0, hl, a⟩
/-- The node, a lane without claims -/
theorem plain (hl : 0 < N.nl) (P : Slot K) (dX : S → T3 K) {cg} (hg : Draw ε ((P.n + P.ln) / Fintype.card K) cg) :
    IOP.Safe ε (fun T o => (T[1]?.bind fun t => t 0) = some o.1 ∧ N.Y.Rows N.nJ (N.X T o) N.dp ∧ P.Rows (dX o.1) N.nJ (N.X T o)) (N.V fun x => (P.plain N.dK N.s (dX x) cg).bind fun g => .ret fun _ => g) [] :=
  sound h (R := fun x W => P.Rows (dX x) N.nJ W) fun W _ x n => (P.plain_safe _ _ _ _ h.s hg (by simpa [Slot.Rows] using n)).bind fun _ a => ⟨0, hl, a⟩
end Core
/-- the leaf lanes of rank 1 -/
structure Leafs (K E Msg Cell S : Type) [Field K] [Field E] where
  dE : Msg → ℕ → E
  dX : S → ℕ → T3 K
  se : ESrc E Cell
  B : Bridge K E
  P : ℕ → Slot K
  A : ℕ → Acc E
  (xs pe : ℕ → ℕ → ℕ → ℕ)
  cg : (l : ℕ) → Cell → Option ((Fin (P l).n → K) × (Fin (P l).ln → K))
  cb : Cell → Option (K × K)
  nb : ℕ
  TE : T2 K
  /-- the matrix, the exports of a client as elements of E, its claim tables -/
  M : ℕ → ℕ → E
  xv : ℕ → T2 K → ℕ → E
  ut : ℕ → T2 K → ℕ → ℕ → E
namespace Leafs
variable (F : Leafs K E Msg Cell S) (N : Core K Msg Cell S)
noncomputable def lanes (x : S) : ℕ → IP Msg Cell (ℕ → Cl2 K × List E × E)
  | 0 => .ret fun _ => (⟨0, 0, 0, 0⟩, [], 0)
  | l + 1 => (lanes x l).bind fun g => ((F.P l).leaf N.dK F.dE N.s (F.dX x l) F.se F.B (F.A l) (F.xs l) (F.cg l)).bind fun o => .ret fun j => if j = l then o else g j
noncomputable def mid (x : S) : IP Msg Cell (ℕ → Cl2 K) :=
  (F.lanes N x N.nl).bind fun g => (bridge N.dK N.s F.B F.cb N.nl F.nb F.TE F.pe fun l => (g l).2).bind fun _ => .ret fun l => (g l).1
/-- rows and matrix claims of every client of lane l -/
def Rel (l : ℕ) (x : S) (W : T2 K) : Prop := (F.P l).Rows (F.dX x l) N.nJ W ∧ ∀ j < 2 ^ (F.P l).ln, let ρ := (F.P l).env (F.dX x l) N.nJ W j
  ∀ p < (F.A l).np, F.xv l ρ ((F.A l).vi p) = ip (F.A l).nr (F.M l) (F.ut l ρ p)
variable [Fintype Cell]
structure OK (ε : ℝ) (l : ℕ) : Prop where
  A : (F.A l).OK
  ln : (F.P l).ln ≤ 32
  cv : Draw ε (64 / Fintype.card E) (F.se.cv (F.P l).ln)
  cg : Draw ε (((F.P l).n + (F.P l).ln) / Fintype.card K) (F.cg l)
  xs : ∀ i < (F.A l).nx, ∀ k < 3, F.xs l i k < 2 ^ (F.P l).n
  pe : ∀ y < 2 ^ (F.A l).nr, ∀ j < 3, F.pe l y j < 2 ^ F.nb ∧ F.TE l (F.pe l y j) = F.B.co j (F.M l y)
  /-- given the rows, the exports are elements of E and each product is the extension of a table -/
  sem : ∀ W, (∀ J u, Bit (W J u)) → ∀ x, (F.P l).Rows (F.dX x l) N.nJ W → ∀ j < 2 ^ (F.P l).ln, let ρ := (F.P l).env (F.dX x l) N.nJ W j
    (∀ i < (F.A l).nx, ∀ k < 3, F.B.co k (F.xv l ρ i) = (F.P l).val ρ 3 (F.xs l i k)) ∧ (F.A l).Tens 1 (F.xv l ρ) (F.ut l ρ)
variable {F N} {ε : ℝ}
theorem Safe.and {α} {φ ψ : α → Prop} {p : IP Msg Cell α} (a : Safe ε φ p) (b : Safe 0 ψ p) : Safe ε (fun x => φ x ∧ ψ x) p := by
  induction p with
  | ret => exact ⟨a, b⟩
  | rej => trivial
  | send _ k ih => exact fun m => ih m (a m) (b m)
  | coin _ k ih =>
    refine le_trans (Nat.cast_le.mpr (card_le_card fun c hc => ?_)) a
    simp only [mem_filter, mem_univ, true_and] at hc ⊢
    have : ∀ ⦃x⦄, Safe 0 ψ (k x) := by simpa [Safe] using b
    exact fun x => hc (ih c x (@this c))
theorem leaf_len (l x) : Safe 0 (fun g => g.2.1.length = (F.A l).nr) ((F.P l).leaf N.dK F.dE N.s (F.dX x l) F.se F.B (F.A l) (F.xs l) (F.cg l)) :=
  Safe.bind (φ := fun o : AccOut E => o.a.length = (F.A l).nr) (safe_chal0 le_rfl fun _ _ => (safe_rounds0 le_rfl _ _ _).bind fun a y _ => safe_chal0 le_rfl fun _ =>
    (safe_true le_rfl _ fun _ => trivial).bind fun _ _ _ => safe_chal0 le_rfl fun _ => safe_check fun _ => by simpa [Safe] using y) fun _ y =>
    safe_chal0 le_rfl fun _ => safe_chal0 le_rfl fun _ => (safe_true le_rfl _ fun _ => trivial).bind fun _ _ _ => safe_check fun _ => safe_chal0 le_rfl fun _ =>
    (safe_true le_rfl _ fun _ => trivial).bind fun _ _ => y
/-- The node, rank 1 -/
theorem sound (h : N.OK ε) (hn : N.nl ≤ 3) (h1 : Draw ε (64 / Fintype.card E) F.se.c1) (hb : Draw ε (4 / Fintype.card K) F.cb) (hl : ∀ l < N.nl, F.OK N ε l) :
    IOP.Safe ε (fun T o => (T[1]?.bind fun t => t 0) = some o.1 ∧ N.Y.Rows N.nJ (N.X T o) N.dp ∧ ∀ l < N.nl, F.Rel N l o.1 (N.X T o)) (N.V (F.mid N)) [] := by
  refine Core.sound h (R := fun x W => ∀ l < N.nl, F.Rel N l x W) fun W hW x n => ?_
  have : ∀ n ≤ N.nl, Safe ε (fun g => ∀ l < n, (¬ F.Rel N l x W → (g l).2.2 = mle (g l).2.1 (F.M l) → (g l).1.False N.nJ W) ∧ (g l).2.1.length = (F.A l).nr)
      (F.lanes N x n) := by
    intro n; induction n with
    | zero => exact fun _ _ x => absurd x (Nat.not_lt_zero _)
    | succ n ih =>
      refine fun hn => (ih (by omega)).bind fun g a => (Safe.and (φ := fun o => ¬ F.Rel N n x W → o.2.2 = mle o.2.1 (F.M n) → o.1.False N.nJ W) ?_
        (leaf_len n x)).bind fun o y l hl => ?_
      · have o := hl n hn
        by_cases r : (F.P n).Rows (F.dX x n) N.nJ W
        swap
        · exact ((F.P n).leaf_row _ _ _ _ _ h.s o.xs o.cg (by simpa [Slot.Rows] using r)).mono fun _ z _ _ => z
        by_cases b : F.Rel N n x W
        · exact safe_true h.s.1 _ fun _ z => absurd b z
        exact ((F.P n).leaf_acc _ _ _ _ W h.s o.xs o.A h1 o.ln o.cv (fun j hj => (o.sem W hW x r j hj).1) (fun j hj => (o.sem W hW x r j hj).2)
          (by simpa [Rel, r] using b)).mono fun _ z _ => z
      · by_cases e : l = n
        · subst e; simpa using y
        · simpa [e] using a l (by omega)
  refine (this _ le_rfl).bind fun g a => (bridge_safe _ h.s F.B hb hn (M := F.M) fun l k => ?_).bind fun _ b => ?_
  · rw [(a l k).2]; exact (hl l k).pe
  · push Not at n
    obtain ⟨l, k, n⟩ := n
    exact ⟨l, k, (a l k).1 n (b l k)⟩
end Leafs
#print axioms Leafs.sound
#print axioms Core.merge
#print axioms Core.plain
end TowerProofs
