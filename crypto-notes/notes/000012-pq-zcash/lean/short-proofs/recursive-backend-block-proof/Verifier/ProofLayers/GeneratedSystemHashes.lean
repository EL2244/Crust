import Verifier.ProofLayers.FieldCodeCorrectness
import Verifier.ProofLayers.UniformCoinDecoding
import Verifier.KeccakLayerSystem
/-! The generated system is linear in its coins; packed equations give bit equations; these say that jobs hash to their digests. -/
set_option linter.deprecated false
namespace TerminalVerifier.KeccakLayerWeights
open Finset SampledLists.BuiltInstances TerminalVerifier.FieldLiftQuotients
variable {f : GF} [Fact (f.ok = true)] {ex : Extra} {n : ℕ}
abbrev En := (List ℕ × Bool) × ℕ × F
theorem put_ok {α} (g : α → (List ℕ × Bool) × F) (x) : ∀ (l : List α) (s : Array F × F), let o := l.foldl (fun a e => put a (g e)) s
    f.i (rd o.1 x) = f.i (rd s.1 x) + (if x < s.1.size then (l.map fun e => (g e).1.1.count x * f.i (g e).2).sum else 0) ∧ f.i o.2 = f.i s.2 + (l.map fun e => (g e).1.2.toNat * f.i (g e).2).sum
  | [], _ => by simp
  | e :: l, s => by
    have : ∀ (p : List ℕ) (A : Array F), let o := p.foldl (fun A x => A.modify x (· + (g e).2)) A
        o.size = A.size ∧ f.i (rd o x) = f.i (rd A x) + if x < A.size then p.count x * f.i (g e).2 else 0 := fun p => by
      induction p with
      | nil => simp
      | cons y p ih =>
        refine fun A => ⟨(ih _).1.trans Array.size_modify, (ih _).2.trans ?_⟩
        by_cases a : x < A.size <;> by_cases b : y = x <;> simp [rd, a, b, Array.getElem_modify, List.count_cons]; ring
    obtain ⟨a, b⟩ := put_ok g x l (put s (g e))
    refine ⟨a.trans ?_, b.trans ?_⟩ <;> simp only [put, this, List.map_cons, List.sum_cons] <;> split_ifs <;> simp [*, add_assoc]
def Ok (ex : Extra) (n : ℕ) (e : En) : Prop := e.2.1 < ex.nf + 2 ∨ e.2.1 < ex.nf + 2 + n ∧ e.2.2 = 1
theorem ents_ok (jobs E) : ∀ e ∈ ents jobs ex E, Ok ex E.length e := by
  simp only [ents, List.mem_append, List.mem_cons, List.mem_map, List.mem_flatMap]
  rintro _ (⟨e, m, rfl⟩ | rfl | ⟨_, _, _, _, rfl⟩)
  exacts [.inr ⟨by simpa using List.snd_lt_of_mem_zipIdx m, rfl⟩, .inl (by simp), .inl (by dsimp only; omega)]
theorem slot_lt {s m b} (h : ex.L ≤ s) (s0 : 0 < s) (u : m < ex.nf + 2 + n) (v : b < len ex m) : (slot ex s n m b).1 < ncoin ex s n ∧ (slot ex s n m b).2 < s := by
  have a : ∀ i ≤ n + 2 * ex.kap, i / s ≤ (n + 2 * ex.kap) / s := fun _ => Nat.div_le_div_right
  have c : (n + s - 1) / s ≤ n / s + 1 := Nat.add_div_right n s0 ▸ Nat.div_le_div_right (by omega)
  have := a n (by omega); unfold slot ncoin; unfold len at v; dsimp only
  by_cases x : m < ex.nf; · simp only [x, ite_true] at v ⊢; omega
  refine ⟨?_, by rw [if_neg x]; exact Nat.mod_lt _ s0⟩
  have := a (if m < ex.nf + 2 then n + (m - ex.nf) * ex.kap + b else m - (ex.nf + 2)) (by
    split_ifs at v ⊢; exacts [by have := Nat.mul_le_mul_right ex.kap (show m - ex.nf ≤ 1 by omega); omega, by omega])
  rw [if_neg x]; dsimp only; generalize (if m < ex.nf + 2 then _ else _ : ℕ) / s = y at *; split <;> omega
theorem slot_inj {s m b m' b'} (u : m < ex.nf + 2 + n) (v : b < len ex m) (u' : m' < ex.nf + 2 + n) (v' : b' < len ex m') (h : slot ex s n m b = slot ex s n m' b') : m = m' ∧ b = b' := by
  unfold slot at h; unfold len at v v'; dsimp only at h
  generalize e : (if m < ex.nf + 2 then _ else _ : ℕ) = i at h; generalize e' : (if m' < ex.nf + 2 then _ else _ : ℕ) = i' at h
  have k : i / s = i' / s → i % s = i' % s → i = i' := fun a b => by rw [← Nat.div_add_mod i s, a, b, Nat.div_add_mod]
  have z : ∀ m < ex.nf + 2, ¬ m < ex.nf → m = ex.nf ∧ (m - ex.nf) * ex.kap = 0 ∨ m = ex.nf + 1 ∧ (m - ex.nf) * ex.kap = ex.kap := fun m _ _ => by
    obtain rfl | rfl : m = ex.nf ∨ m = ex.nf + 1 := by omega
    all_goals simp
  have := z m; have := z m'; generalize i / s = a1, i' / s = a2, i % s = a3, i' % s = a4, (n + s - 1) / s = a5 at *
  split_ifs at h v v' e e' <;> simp only [Prod.mk.injEq] at h <;> omega
variable (f ex n) in
noncomputable def co (c : ℕ) (e : En) : f.K := ∑ b ∈ range (len ex e.2.1), if (slot ex f.s n e.2.1 b).1 = c ∧ e.2.2.bit b then f.x ^ (slot ex f.s n e.2.1 b).2 else 0
variable (f ex) (jobs : Array Job) (N ht : ℕ)
abbrev MM := ncoin ex f.s (eqs jobs ht).length
noncomputable def wA (c : Fin (MM f ex jobs ht)) (n j : ℕ) : f.K :=
  if n < N then ((ents jobs ex (eqs jobs ht)).map fun e => e.1.1.count (3200 * n + j) * co f ex (eqs jobs ht).length c e).sum else 0
noncomputable def wK (c : Fin (MM f ex jobs ht)) : f.K := ((ents jobs ex (eqs jobs ht)).map fun e => e.1.2.toNat * co f ex (eqs jobs ht).length c e).sum
variable {f ex} (hL : ex.L ≤ 32)
theorem sum_swap {α β R} [AddCommMonoid R] (s : Finset β) (g : α → β → R) (l : List α) : (l.map fun e => ∑ c ∈ s, g e c).sum = ∑ c ∈ s, (l.map (g · c)).sum := by
  induction l <;> simp [*, sum_add_distrib]
include hL
/-- the generated system is Lin -/
theorem system_lin (x) : let τ := fun e : Fin (MM f ex jobs ht) => f.i (X.many (MM f ex jobs ht) f.rnd x).1[e.1]!; let o := system jobs ex N ht ⟨f, x⟩
    (∀ n, ∀ j < 3200, f.i (rd o.1 (3200 * n + j)) = ∑ e, τ e * wA f ex jobs N ht e n j) ∧ f.i o.2 = ∑ e, τ e * wK f ex jobs ht e := by
  intro τ o; have z := GF.sz (f := f)
  obtain ⟨t, ht'⟩ : ∃ t : ℕ → ℕ → F, t = fun m b => let k := slot ex f.s (eqs jobs ht).length m b; (((X.many (MM f ex jobs ht) f.rnd x).1.map (f.tpow · f.s))[k.1]!)[k.2]! := ⟨_, rfl⟩
  have w : ∀ r : En → f.K, ((ents jobs ex (eqs jobs ht)).map fun e => r e * f.i (if e.2.1 < ex.nf + 2 then ((Array.range (ex.nf + 2)).map fun m =>
      Map.build ((Array.range (len ex m)).map (t m)))[e.2.1]! e.2.2 else t e.2.1 0)).sum = ∑ c, τ c * ((ents jobs ex (eqs jobs ht)).map fun e => r e * co f ex (eqs jobs ht).length c e).sum := fun r => by
    simp only [← List.sum_map_mul_left, ← sum_swap, mul_left_comm (τ _), ← mul_sum]
    refine congrArg _ (List.map_congr_left fun e m => congrArg _ (.trans (b := ∑ b ∈ range (len ex e.2.1), if e.2.2.bit b then f.i (t e.2.1 b) else 0) ?_ ?_))
    · split
      · rw [getElem!_pos _ _ (by simpa), Array.getElem_map, Array.getElem_range, GF.i_map, Array.size_map, Array.size_range]
        exact sum_congr rfl fun b y => by simp [mem_range.1 y]
      · rw [((ents_ok _ _ e m).resolve_left ‹_›).2, len, if_neg (by omega), if_neg ‹_›, sum_range_one, if_pos (by decide)]
    simp only [co, mul_sum]; rw [sum_comm]; refine sum_congr rfl fun b y => ?_
    have := slot_lt (s := f.s) (by omega) (by omega) ((ents_ok _ _ e m).elim (by omega) (·.1)) (mem_range.1 y)
    rw [sum_eq_single ⟨_, this.1⟩ (fun c _ u => by rw [if_neg fun v => u (Fin.ext v.1.symm), mul_zero]) (by simp), ht']
    simp [τ, many_size, this.1, GF.i_tpow _ this.2, mul_comm]
  subst ht'
  refine ⟨fun n j l => (put_ok _ _ _ _).1.trans ?_, (put_ok _ 0 _ _).2.trans (by rw [GF.i_zero, zero_add]; exact w _)⟩
  rw [show rd _ _ = 0 by simp [rd, Array.getD], GF.i_zero, zero_add, Array.size_replicate]; unfold wA
  by_cases u : n < N
  · simp only [u, ite_true]; exact (if_pos (by omega)).trans (w _)
  · simp [u, show ¬ 3200 * n + j < 3200 * N by omega]
omit hL in
/-- every equation holds, and every bit of every group of ex -/
def Sat (ex : Extra) (v : ℕ → Z2) : Prop := ∀ m < ex.nf + 2 + (eqs jobs ht).length, ∀ b < len ex m,
  ((ents jobs ex (eqs jobs ht)).map fun e => if e.2.1 = m ∧ e.2.2.bit b then (e.1.1.map v).sum + (e.1.2.toNat : Z2) else 0).sum = 0
theorem packs {v : ℕ → Z2} (h : ∀ e, ∑ n ∈ range N, ∑ j ∈ range 3200, wA f ex jobs N ht e n j * algebraMap Z2 f.K (v (3200 * n + j)) = wK f ex jobs ht e) :
    Sat jobs ht ex fun x => if x < 3200 * N then v x else 0 := fun m u b w => by
  have z := GF.sz (f := f); have l := slot_lt (s := f.s) (by omega) (by omega) u w
  have k : ∀ p : List ℕ, ∑ n ∈ range N, ∑ j ∈ range 3200, (p.count (3200 * n + j) : Z2) * v (3200 * n + j) = (p.map fun x => if x < 3200 * N then v x else 0).sum := fun p => by
    induction p with
    | nil => simp
    | cons x p ih =>
      simp only [List.count_cons, Nat.cast_add, add_mul, sum_add_distrib, ih, List.map_cons, List.sum_cons]; rw [add_comm]; refine congrArg (· + _) ?_
      have : ∀ n, ∀ j ∈ range 3200, ((if x == 3200 * n + j then 1 else 0 : ℕ) : Z2) * v (3200 * n + j) = if x % 3200 = j then if x / 3200 = n then v x else 0 else 0 := by
        intro n j a; replace a := mem_range.1 a
        by_cases e : x = 3200 * n + j
        exacts [by rw [if_pos (beq_iff_eq.2 e), if_pos (by omega), if_pos (by omega), e, Nat.cast_one, one_mul],
          by rw [if_neg (mt beq_iff_eq.1 e), Nat.cast_zero, zero_mul, ← ite_and, if_neg (by omega)]]
      rw [sum_congr rfl fun n _ => sum_congr rfl (this n)]; simp [Nat.mod_lt, Nat.div_lt_iff_lt_mul, mul_comm N]
  have := h ⟨_, l.1⟩
  rw [sum_congr rfl fun n a => sum_congr rfl fun j _ => by rw [wA, if_pos (mem_range.1 a), ← List.sum_map_mul_right], ← CharTwo.add_eq_zero, wK] at this
  simp only [← sum_swap, ← List.sum_map_add] at this
  refine .trans (.trans ?_ (congrArg ((bas _ _).coord ⟨_, l.2⟩) this)) (map_zero _)
  rw [map_list_sum, List.map_map]; refine congrArg _ (List.map_congr_left fun e y => ?_)
  have y := (ents_ok _ _ e y).elim (show _ → _ < ex.nf + 2 + _ by omega) (·.1)
  rw [Function.comp, show _ + _ = ((e.1.1.map fun x => if x < 3200 * N then v x else 0).sum + (e.1.2.toNat : Z2)) • co f ex (eqs jobs ht).length (slot ex f.s (eqs jobs ht).length m b).1 e by
    simp [← k, Algebra.smul_def, add_mul, sum_mul, mul_right_comm], map_smul, smul_eq_mul, co, map_sum, ← mul_boole]
  congr 1; symm
  refine .trans (sum_congr (g := fun b' => if b = b' then if e.2.1 = m ∧ e.2.2.bit b then 1 else 0 else 0) rfl fun b' a => ?_) (by by_cases a : e.2.1 = m <;> simp [a, w])
  have a := mem_range.1 a; have i := slot_inj (s := f.s) y a u w
  rw [← bas_eq ⟨_, (slot_lt (by omega) (by omega) y a).2⟩, apply_ite ((bas _ _).coord _), map_zero, Module.Basis.coord_apply, Module.Basis.repr_self_apply]
  by_cases c : e.2.1 = m ∧ b' = b
  · simp [c.1, c.2]
  · rw [← ite_and, ← ite_and, if_neg fun d => c (i (Prod.ext d.1.1 (congrArg Fin.val d.2))), if_neg fun d => c ⟨d.2.1, d.1.symm⟩]
omit hL
variable {jobs ht} {v : ℕ → Z2}
theorem Sat.eq (h : Sat jobs ht ex v) : ∀ e ∈ eqs jobs ht, (e.1.map v).sum = e.2.toNat := fun e m => by
  obtain ⟨i, l, rfl⟩ := List.getElem_of_mem m
  have := h (ex.nf + 2 + i) (by omega) 0 (by unfold len; split_ifs <;> omega)
  rw [ents, List.map_append, List.sum_append, List.sum_eq_zero (l := List.map _ (_ :: _)), add_zero, List.map_map, ← List.ofFn_getElem_eq_map, List.sum_ofFn,
    sum_eq_single ⟨i, by simpa⟩ (fun j _ y => by exact if_neg fun z => y (Fin.ext (by simpa using z.1))) (by simp)] at this
  · simpa [show F.bit 1 0 = true by decide, CharTwo.add_eq_zero] using this
  simp only [List.forall_mem_map, List.forall_mem_cons, List.forall_mem_flatMap]
  exact ⟨if_neg (by omega), fun _ _ _ _ => if_neg (by omega)⟩
/-- data bit p of job n -/
def data (jobs : Array Job) (v : ℕ → Z2) (n p : ℕ) : Z2 := ((dat jobs[n]! (firsts jobs)[n]! p).map v).sum
/-- the groups of ex, on the data of the jobs -/
theorem Sat.grp (h : Sat jobs ht ex v) {m b} (u : m < ex.nf + 2) (w : b < len ex m) : (ex.tm.toList.map fun x => if min x.m (ex.nf + 1) = m then
    (x.u.toList.zipIdx.map fun y => if y.1.bit b then data jobs v x.job (x.off + y.2) else 0).sum else 0).sum = if ex.nf + 1 = m ∧ ex.c.bit b then 1 else 0 := by
  have := h m (by omega) b w
  rw [ents, List.map_append, List.sum_append, List.sum_eq_zero (by simp only [List.forall_mem_map]; exact fun _ _ => if_neg (by omega)), zero_add, List.map_cons, List.sum_cons, add_comm, CharTwo.add_eq_zero] at this
  refine .trans ?_ (this.trans (by simp))
  rw [List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map]
  refine congrArg _ (List.map_congr_left fun x _ => ?_); split <;> simp [*, data, Function.comp_def]
/-- job j of j.nb blocks, first call c: padding, tags and zero capacity, chain, digest (d = where it must stand) -/
structure Hashes (v : ℕ → Z2) (j : Job) (c : ℕ) (d : ℕ → Z2) : Prop where
  pad : ∀ i, j.bits + i + j.pn < j.cap → ((dat j c (j.bits + i)).map v).sum = 0
  tag : ∀ b < j.nb, let o := if b + 1 = j.nb then j.fz else 0; ∀ i < 320 - o,
    v (3200 * (c + b) + 1280 + o + i) = (((j.tg >>> j.fz.toUInt64 <<< j.fz.toUInt64 + (b <<< 40).toUInt64) >>> o.toUInt64).toNat.testBit i).toNat
  iv : ∀ s ∈ j.iv, ∀ i < 256, v (3200 * c + i) = (bit s i).toNat
  link : ∀ b, b + 1 < j.nb → ∀ i < 256, v (3200 * (c + b + 1) + i) = v (3200 * (c + b) + 1600 + i)
  out : ∀ i < j.ob, v (3200 * (c + j.nb) - 1600 + i) = d i
theorem Sat.hashes (h : Sat jobs 0 ex v) {n} (l : n < jobs.size) (s : jobs[n].sp = false) : Hashes v jobs[n] (firsts jobs)[n]! fun i =>
    jobs[n].par.elim (bit jobs[n].dig i).toNat fun p => data jobs v p (8 * jobs[n].off + i) := by
  have k := fun e (m : e ∈ _) => h.eq e (List.mem_flatMap.2 ⟨(jobs[n], n), List.mem_zipIdx_iff_getElem?.2 (Array.getElem?_toList.trans (Array.getElem?_eq_getElem l)), m⟩)
  dsimp only at k; generalize jobs[n] = j, (firsts jobs)[n]! = c at k s ⊢
  simp only [List.mem_append, or_imp, forall_and, List.forall_mem_map, List.forall_mem_flatMap, List.mem_range, s, Bool.false_eq_true, false_and, ite_false] at k
  obtain ⟨⟨k1, k2, k3⟩, k4⟩ := k
  have p : 0 < j.nb := by simp [Job.nb, s, nblk]
  refine ⟨fun i a => by simpa using k1 i (Nat.lt_sub_of_add_lt (Nat.lt_sub_of_add_lt (by linarith))), fun b a i e => by simpa using k2 b a i (by simpa using e), fun y a i e => ?_, fun b a i e => ?_, fun i a => ?_⟩
  · have := k3 0 p _ (by rw [if_pos rfl, a]; exact List.mem_map_of_mem (List.mem_range.2 e))
    rwa [List.map_singleton, List.sum_singleton] at this
  · have := k3 _ a _ (by rw [if_neg (by omega)]; exact List.mem_map_of_mem (List.mem_range.2 e))
    rw [show 3200 * (c + (b + 1)) - 1600 = 3200 * (c + b) + 1600 by omega] at this; simpa [CharTwo.add_eq_zero, add_assoc] using this
  · have := k4 i a; revert this; cases j.par <;> simp [data, CharTwo.add_eq_zero]
end TerminalVerifier.KeccakLayerWeights
#print axioms TerminalVerifier.KeccakLayerWeights.system_lin
#print axioms TerminalVerifier.KeccakLayerWeights.packs
#print axioms TerminalVerifier.KeccakLayerWeights.Sat.hashes
