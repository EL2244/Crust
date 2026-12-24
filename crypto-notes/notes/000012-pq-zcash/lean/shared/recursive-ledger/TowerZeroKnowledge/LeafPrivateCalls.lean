import TowerZeroKnowledge.ClassicalCompileStep
/-! The leaf's private calls as a scheme: seed chain, mask calls, one chain a column. A point is (tag, first four lanes, data lanes); an answer is (digest lanes, rest). -/
open Finset Classical HashProofs HashProofs.CompileCore
set_option linter.unusedSectionVars false
namespace TowerProofs.CosetLeafHiding
variable {D R V J IM Dat M K W Ω Θ Rq St : Type} {n c b : ℕ}
def hd (s : D) (y : Fin (n + 1) → D × R) : Fin (n + 1) → D := Fin.cases s fun j => (y j.castSucc).1
def chn (s : D) (F : Fin (n + 1) → D → D × R) : Fin (n + 1) → D × R := Fin.induction (F 0 s) fun j y => F j.succ y.1
theorem chn_iff {s : D} {F} {y : Fin (n + 1) → D × R} : chn s F = y ↔ ∀ j, F j (hd s y j) = y j :=
  ⟨by rintro rfl; exact Fin.cases rfl fun j => rfl, fun h => funext (Fin.induction (h 0) fun j e => by rw [← h, hd, Fin.cases_succ, ← e]; rfl)⟩
variable [Fintype D] [Nonempty D] [Fintype R] [Nonempty R] [Fintype V] [Nonempty V] [Fintype J] [Fintype IM] [Fintype Dat] [AddCommGroup M] [Fintype K] [Nonempty K] [Fintype Ω] [Nonempty Ω] [Fintype Θ] [Nonempty Θ]
theorem unif_hom {A B : Type} [Fintype A] [Fintype B] [AddCommGroup A] [AddCommGroup B] (φ : A →+ B) (s : Function.Surjective φ) : Unif φ := fun u => fiber_card φ φ.map_add s u
noncomputable def ind (p : Prop) (x : ℝ) : ℝ := if p then x else 0
theorem av_pt (z : D) (x : ℝ) : (av fun y => ind (y = z) x) = (Fintype.card D : ℝ)⁻¹ * x := by simp [ind, av, div_eq_inv_mul]
theorem coord [i : DecidableEq J] (g : J) (z : D) (H : (J → D × R) → ℝ) (e : ∀ u y, H (Function.update u g y) = H u) : (av fun u => ind ((u g).1 = z) (H u)) = (Fintype.card D : ℝ)⁻¹ * av H := by
  obtain rfl : i = fun a b => propDecidable (a = b) := Subsingleton.elim _ _
  rw [av_upd g, ← av_mul]
  refine congrArg av (funext fun u => ?_)
  simp only [Function.update_self, e, av_prod, av_const, av_pt]
abbrev Nm (c : ℕ) (IM J : Type) (b : ℕ) := Fin (c + 1) ⊕ IM ⊕ J × Fin (b + 1)
structure Lf (D R V J IM Dat M K W Ω Θ Rq St : Type) (c b : ℕ) where
  T : K → D × V → M
  sp : Rq → Fin (c + 1) → D → D × Dat
  mp : Rq → D → D → D × Dat
  dat : Fin (b + 1) → M × D × V → Dat
  dec : Rq → (IM → D × R) → K × Ω × (J → D × V)
  stm : Rq → St
  leaf : Rq → Ω → J → M
  vw : Rq → K → (J → D) → Ω → W
  sv : St → K → (J → D) → Θ → W
  op : St → K → (J → D) → W → J → Bool
  an : W → J → M
namespace Lf
variable (L : Lf D R V J IM Dat M K W Ω Θ Rq St c b)
def dg (gc : J × Fin (b + 1) → D × R) (x : J) : D := (gc (x, .last b)).1
def cp (k : K) (m : M) (s : D × V) (y : Fin (b + 1) → D × R) (j : Fin (b + 1)) : D × Dat := (hd s.1 y j, L.dat j (m + L.T k s, s))
def pts (r : Rq) (sd : D) (g6 : Fin (c + 1) → D × R) (u : K × Ω × (J → D × V)) (gc : J × Fin (b + 1) → D × R) : Nm c IM J b → D × Dat
  | .inl j => L.sp r j (hd sd g6 j)
  | .inr (.inl _) => L.mp r sd (g6 (.last c)).1
  | .inr (.inr x) => L.cp u.1 (L.leaf r u.2.1 x.1) (u.2.2 x.1) (fun j => gc (x.1, j)) x.2
/-- the prover: a chain that starts from the hidden word, mask calls on that word and the chain's digest, column chains -/
def ans (r : Rq) (sd : D) (f : Nm c IM J b × D × Dat → D × R) : Nm c IM J b → D × R :=
  let g6 := chn sd fun j y => f (.inl j, L.sp r j y); let gm := fun i => f (.inr (.inl i), L.mp r sd (g6 (.last c)).1); let u := L.dec r gm
  Sum.elim g6 (Sum.elim gm fun x => chn (u.2.2 x.1).1 (fun j y => f (.inr (.inr (x.1, j)), y, L.dat j (L.leaf r u.2.1 x.1 + L.T u.1 (u.2.2 x.1), u.2.2 x.1))) x.2)
/-- release and planted entries from statement, key, view, salts and answers -/
noncomputable def fin (t : St) (k : K) (v : W) (s : J → D × V) (gc : J × Fin (b + 1) → D × R) : Out J (D × V) K D W × (Nm c IM J b × D × Dat → Option (D × R)) :=
  ((k, dg gc, v, mask (L.op t k (dg gc) v) s), fun z => match z.1 with
    | .inr (.inr x) => if L.cp k (L.an v x.1) (s x.1) (fun j => gc (x.1, j)) x.2 = z.2 ∧ L.op t k (dg gc) v x.1 then some (gc x) else none
    | _ => none)
noncomputable def sch : Sch (Nm c IM J b × D × Dat) (D × R) Rq (Out J (D × V) K D W) (Nm c IM J b) D (K × (J × Fin (b + 1) → D × R) × (J → D × V) × Θ) where
  nm := Prod.fst
  P r sd g i := (i, L.pts r sd (fun j => g (.inl j)) (L.dec r fun i => g (.inr (.inl i))) (fun x => g (.inr (.inr x))) i)
  a := L.ans
  rel r g := let u := L.dec r fun i => g (.inr (.inl i)); let gc := fun x => g (.inr (.inr x)); (L.fin (L.stm r) u.1 (L.vw r u.1 (dg gc) u.2.1) u.2.2 gc).1
  op r g i := let u := L.dec r fun i => g (.inr (.inl i)); let gc := fun x => g (.inr (.inr x)); ∃ x, i = .inr (.inr x) ∧ L.op (L.stm r) u.1 (dg gc) (L.vw r u.1 (dg gc) u.2.1) x.1
  sim r θ := L.fin (L.stm r) θ.1 (L.sv (L.stm r) θ.1 (dg θ.2.1) θ.2.2.2) θ.2.2.1 θ.2.1
/-- each private point shows the hidden word or a chain value -/
def Inj : Prop := ∀ r, (∀ j, Function.Injective (L.sp r j)) ∧ ((∀ s, Function.Injective (L.mp r s)) ∨ ∀ y, Function.Injective (L.mp r · y))
variable {L} (ud : ∀ r, Unif (L.dec r))
include ud
theorem split (r) (H : _ → _ → _ → ℝ) : (@av _ (@Pi.instFintype _ _ (fun a b => propDecidable (a = b)) _ _) fun g : Nm c IM J b → D × R => H (fun j => g (.inl j)) (L.dec r fun i => g (.inr (.inl i))) fun x => g (.inr (.inr x))) =
    av fun g6 => av fun u => av fun gc => H g6 u gc := by
  rw [← @av_equiv _ _ _ (_) ((Equiv.sumArrowEquivProdArrow _ _ _).trans ((Equiv.refl _).prodCongr (Equiv.sumArrowEquivProdArrow _ _ _))).symm, av_prod]
  exact congrArg av (funext fun g6 => (av_prod _).trans (av_unif (ud r) fun u => av (H g6 u)))
omit ud in
theorem key (inj : L.Inj) (r) (z : Nm c IM J b × D × Dat) (G : K × Ω × (J → D × V) → (J × Fin (b + 1) → D × R) → ℝ) (G0 : ∀ u gc, 0 ≤ G u gc)
    (e : ∀ x j, z.1 = .inr (.inr (x, j)) → ∀ k ω s gc, (∀ y, G (k, ω, Function.update s x y) gc = G (k, ω, s) gc) ∧ ∀ i : Fin b, ∀ y, G (k, ω, s) (Function.update gc (x, i.castSucc) y) = G (k, ω, s) gc) :
    (av fun sd => av fun g6 => av fun u => av fun gc => if L.pts r sd g6 u gc z.1 = z.2 then G u gc else 0) ≤ (Fintype.card D : ℝ)⁻¹ * av fun u => av (G u) := by
  have le : ∀ p : _ → _ → _ → _ → Prop, (∀ sd g6 u gc, L.pts r sd g6 u gc z.1 = z.2 → p sd g6 u gc) → (av fun sd => av fun g6 => av fun u => av fun gc => if L.pts r sd g6 u gc z.1 = z.2 then G u gc else 0) ≤
      av fun sd => av fun g6 => av fun u => av fun gc => ind (p sd g6 u gc) (G u gc) := fun p y => av_le fun sd => av_le fun g6 => av_le fun u => av_le fun gc => by
    unfold ind; split_ifs with a d; exacts [le_rfl, (d (y _ _ _ _ a)).elim, G0 _ _, le_rfl]
  have iv : ∀ {f : D → D × Dat}, Function.Injective f → ∀ {a y}, f a = y → a = Function.invFun f y := fun i _ _ e => e ▸ (Function.leftInverse_invFun i _).symm
  have it : ∀ p : Prop, (av fun u => av fun gc => ind p (G u gc)) = ind p (av fun u => av (G u)) := fun p => by unfold ind; split_ifs <;> simp [av_const]
  have c6 : ∀ i a x, (av fun g6 : Fin (c + 1) → D × R => ind ((g6 i).1 = a) x) = (Fintype.card D : ℝ)⁻¹ * x := fun i a x =>
    (coord (R := R) i a (fun _ => x) fun _ _ => rfl).trans (by rw [av_const])
  obtain ⟨j | i | ⟨x, j⟩, y⟩ := z
  · refine (le (fun sd g6 _ _ => hd sd g6 j = Function.invFun (L.sp r j) y) fun _ _ _ _ a => iv ((inj r).1 j) a).trans (le_of_eq ?_)
    simp only [it]; refine Fin.cases ?_ (fun j => ?_) j <;> simp only [hd, Fin.cases_zero, Fin.cases_succ, c6, av_const, av_pt]
  · rcases (inj r).2 with a | a
    · exact (le (fun sd g6 _ _ => (g6 (.last c)).1 = Function.invFun (L.mp r sd) y) fun _ _ _ _ d => iv (a _) d).trans (le_of_eq (by simp only [it, c6, av_const]))
    · refine (le (fun sd g6 _ _ => sd = Function.invFun (L.mp r · (g6 (.last c)).1) y) fun _ _ _ _ d => iv (a _) d).trans (le_of_eq ?_)
      rw [av_comm]; simp only [it, av_pt, av_const]
  replace e := e x j rfl
  refine (le (fun _ _ u gc => hd (u.2.2 x).1 (fun j => gc (x, j)) j = y.1) fun _ _ _ _ a => congrArg Prod.fst a).trans (le_of_eq ?_)
  simp only [av_const, av_prod, ← av_mul]
  refine congrArg av (funext fun k => congrArg av (funext fun ω => ?_))
  refine Fin.cases ?_ (fun j => ?_) j <;> simp only [hd, Fin.cases_zero, Fin.cases_succ]
  · rw [av_comm, av_comm fun s gc => _ * G (k, ω, s) gc]
    exact congrArg av (funext fun gc => (coord x _ _ fun s => (e k ω s gc).1).trans (av_mul _ _).symm)
  · refine congrArg av (funext fun s => ?_)
    rw [av_mul]; exact coord (x, j.castSucc) y.1 (G (k, ω, s)) fun gc y => (e k ω s gc).2 j y
theorem ok (inj : L.Inj) (o : W) (law : ∀ r k d, ∀ v ≠ o, pr (L.vw r k d · = v) = pr (L.sv (L.stm r) k d · = v)) (ha : ∀ r k d ω x, L.op (L.stm r) k d (L.vw r k d ω) x → L.an (L.vw r k d ω) x = L.leaf r ω x) :
    L.sch.OK (Fintype.card D : ℝ)⁻¹ := by
  let fn := fun r (u : K × Ω × (J → D × V)) gc => L.fin (L.stm r) u.1 (L.vw r u.1 (dg gc) u.2.1) u.2.2 gc
  have eo : ∀ r s g, L.sch.out r s g = fn r (L.dec r fun i => g (.inr (.inl i))) fun x => g (.inr (.inr x)) := fun r s g => Prod.ext rfl (funext fun ⟨i, y⟩ => by
    obtain j | i | x := i <;> simp only [Sch.out, sch, tb, fn, fin, pts, reduceCtorEq, Sum.inr.injEq, false_and, exists_false, and_false, if_false, exists_eq_left', Prod.mk.injEq, true_and]
    refine if_congr (and_congr_left fun a => by rw [ha _ _ _ _ _ a]) rfl rfl)
  have pe : ∀ (z : Nm c IM J b × D × Dat) y, (z.1, y) = z ↔ y = z.2 := fun z y => by simp [Prod.ext_iff]
  have cc : ∀ (f : Nm c IM J b × D × Dat → D × R) x s0 (m : M × D × V) y, (chn s0 fun j y => f (.inr (.inr (x, j)), y, L.dat j m)) = y ↔ ∀ j, f (.inr (.inr (x, j)), hd s0 y j, L.dat j m) = y j := fun _ _ _ _ _ => chn_iff
  refine ⟨fun _ _ _ _ => rfl, fun r s f g => ⟨?_, fun h => ?_⟩, fun r z => ?_, fun r z F F0 => ?_, fun r F => ?_⟩
  · rintro rfl (j | i | x)
    exacts [chn_iff (F := fun j y => f (.inl j, L.sp r j y)).mp rfl j, rfl, by
      simp only [sch, ans, pts, cp, Sum.elim_inl, Sum.elim_inr]; exact (cc f x.1 _ _ _).mp rfl x.2]
  · have a : (chn s fun j y => f (.inl j, L.sp r j y)) = fun j => g (.inl j) := chn_iff.mpr fun j => h (.inl j)
    have m : (fun i => f (.inr (.inl i), L.mp r s (g (.inl (.last c))).1)) = fun i => g (.inr (.inl i)) := funext fun i => h (.inr (.inl i))
    simp only [sch, ans, a, m]
    funext i; obtain j | i | x := i; exacts [rfl, rfl, by
      refine congrFun ((cc f x.1 _ _ fun j => g (.inr (.inr (x.1, j)))).mpr fun j => ?_) x.2; exact h (.inr (.inr (x.1, j)))]
  · have := key inj r z (fun _ _ => 1) (fun _ _ => zero_le_one) fun _ _ _ _ _ _ _ => ⟨fun _ => rfl, fun _ _ => rfl⟩
    simp only [av_const, mul_one, ← split ud r] at this
    simp only [sch, pe]; convert this
  · let G := fun (u : K × Ω × (J → D × V)) gc => if ∃ x, z.1 = .inr (.inr x) ∧ L.op (L.stm r) u.1 (dg gc) (L.vw r u.1 (dg gc) u.2.1) x.1 then 0 else F (fn r u gc)
    have := key inj r z G (fun _ _ => by simp only [G]; split_ifs; exacts [le_rfl, F0 _]) fun x j e k ω s gc => ?_
    · simp only [eo, split ud r fun _ u gc => F (fn r u gc), av_const]
      refine le_trans (le_of_eq ?_) (this.trans (mul_le_mul_of_nonneg_left (av_le fun _ => av_le fun _ => by simp only [G]; split_ifs; exacts [F0 _, le_rfl]) (by positivity)))
      simp only [← split ud r, sch, pe, G, ite_and, ite_not]
    have d : ∀ (i : Fin b) y, dg (Function.update gc (x, i.castSucc) y) = dg gc := fun i y => funext fun x' => by rw [dg, Function.update_of_ne fun q => (Fin.castSucc_lt_last i).ne' (congrArg Prod.snd q)]; rfl
    have w : ∀ s' gc', dg gc' = dg gc → (∀ x' ≠ x, s' x' = s x' ∧ ∀ j, gc' (x', j) = gc (x', j)) → G (k, ω, s') gc' = G (k, ω, s) gc := fun s' gc' q t => by
      simp only [G, e, q, Sum.inr.injEq, exists_eq_left']
      split_ifs with a; rfl
      have t' : ∀ x', L.op (L.stm r) k (dg gc) (L.vw r k (dg gc) ω) x' → s' x' = s x' ∧ ∀ j, gc' (x', j) = gc (x', j) := fun x' m => t x' fun y => a (y ▸ m)
      simp only [fn, fin, q]; congr 2
      · congr 3; funext x'; simp only [mask]; split_ifs with m; exacts [by rw [(t' x' m).1], rfl]
      · funext ⟨i, y⟩; obtain _ | _ | ⟨x', j'⟩ := i; exacts [rfl, rfl, by by_cases m : L.op (L.stm r) k (dg gc) (L.vw r k (dg gc) ω) x' <;> simp [m, t']]
    exact ⟨fun y => w _ _ rfl fun x' q => ⟨Function.update_of_ne q _ _, fun _ => rfl⟩, fun i y => w _ _ (d i y) fun x' q => ⟨rfl, fun _ => Function.update_of_ne (fun y => q (congrArg Prod.fst y)) _ _⟩⟩
  · simp only [eo, split ud r fun _ u gc => F (fn r u gc), av_const, av_prod]
    refine congrArg av (funext fun k => ?_)
    rw [congrArg av (funext fun ω => av_comm _), av_comm]
    exact congrArg av (funext fun gc => (av_comm _).trans (congrArg av (funext fun s => av_law o (law r k _) fun v => F (L.fin (L.stm r) k v s gc))))
omit ud
variable (L) in
/-- the advantage of A between the prover on a uniform function and the simulator that plants -/
noncomputable def adv (A : Adv (Nm c IM J b × D × Dat) (D × R) Rq (Out J (D × V) K D W)) : ℝ := |(av fun f => L.sch.VR f A) - av (L.sch.VS A)|
theorem zk [AddCommGroup D] [AddCommGroup R] [AddCommGroup V] [AddCommGroup K] [AddCommGroup Ω] (φ : (IM → D × R) →+ K × Ω × (J → D × V)) (off : Rq → K × Ω × (J → D × V)) (e : ∀ r g, L.dec r g = φ g + off r)
    (s : Function.Surjective φ) (inj : L.Inj) (o : W)
    (law : ∀ r k d, ∀ v ≠ o, pr (L.vw r k d · = v) = pr (L.sv (L.stm r) k d · = v)) (ha : ∀ r k d ω x, L.op (L.stm r) k d (L.vw r k d ω) x → L.an (L.vw r k d ω) x = L.leaf r ω x) {A q n} (bd : Bd A q n) :
    L.adv A ≤ n * (2 * q + n * (c + 1 + (Fintype.card IM + Fintype.card J * (b + 1)))) / Fintype.card D := by
  have := Sch.zk (ok (fun r u => by simp only [e, ← eq_sub_iff_add_eq]; convert unif_hom φ s (u - off r)) inj o law ha) (by positivity) bd
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at this
  push_cast at this
  rw [div_eq_mul_inv]; unfold adv; convert this using 1; congr!
end Lf
#print axioms Lf.zk
end TowerProofs.CosetLeafHiding
