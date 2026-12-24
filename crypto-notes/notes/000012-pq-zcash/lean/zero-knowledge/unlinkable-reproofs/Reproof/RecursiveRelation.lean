import Reproof.RecursiveCircuit
/-! The last block of the recursive circuit, and R* against the matrix M. -/
open Finset Classical Polynomial Module
set_option synthInstance.maxSize 4096
noncomputable section
namespace Reproofs
open Law
variable {F : Type} [Field F]

theorem MultiAffine.tensor {a b : ℕ} {f : (Fin a → F) → F} {g : (Fin b → F) → F}
    (hf : MultiAffine f) (hg : MultiAffine g) :
    MultiAffine fun ρ : Fin (a + b) → F => f (fun i => ρ (i.castAdd b)) * g fun i => ρ (i.natAdd a) := by
  intro ρ i t
  have ne : ∀ (i : Fin a) (j : Fin b), i.castAdd b ≠ j.natAdd a := fun i j e => by
    have := congrArg Fin.val e; simp at this; omega
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · have e : ∀ s, (fun j : Fin a => Function.update ρ (i.castAdd b) s (j.castAdd b))
        = Function.update (fun j => ρ (j.castAdd b)) i s := fun s =>
      Function.update_comp_eq_of_injective' ρ (Fin.castAdd_injective a b) i s
    simp only [e, Function.update_of_ne (ne _ _).symm]
    rw [hf]; ring
  · have e : ∀ s, (fun j : Fin b => Function.update ρ (i.natAdd a) s (j.natAdd a))
        = Function.update (fun j => ρ (j.natAdd a)) i s := fun s =>
      Function.update_comp_eq_of_injective' ρ (Fin.natAdd_injective b a) i s
    simp only [e, Function.update_of_ne (ne _ _)]
    rw [hg]; ring

theorem MultiAffine.prod {n : ℕ} (c : F) (f : Fin n → F → F)
    (h : ∀ i t, f i t = (1 - t) * f i 0 + t * f i 1) : MultiAffine fun ρ => c * ∏ i, f i (ρ i) := by
  intro ρ i t
  have e : ∀ s : F, ∏ j, f j (Function.update ρ i s j) = f i s * ∏ j ∈ univ.erase i, f j (ρ j) :=
    fun s => by
      rw [← mul_prod_erase _ _ (mem_univ i), Function.update_self]
      congr 1
      exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
  simp only [e]; rw [h]; ring

theorem Par.E_aff (P : Par F) : ∀ d, MultiAffine (P.E d)
  | .inl D => (MultiAffine.prod D.1 (fun i t => 1 + t * (D.2.1 i - 1)) fun _ _ => by ring).tensor
      ((mle_aff _).tensor (mle_aff _))
  | .inr ρ' => by
    have := MultiAffine.prod 1 (fun i t => ρ' i * t + (1 - ρ' i) * (1 - t)) fun _ _ => by ring
    simp only [one_mul] at this; exact this

theorem getD_ofFn_append {k : ℕ} (f : Fin k → F) (l : List F) :
    (∀ i : Fin k, (List.ofFn f ++ l).getD i 0 = f i) ∧
      ∀ i, (List.ofFn f ++ l).getD (k + i) 0 = l.getD i 0 :=
  ⟨fun i => by simp [List.getElem?_append_left], fun i => by simp [List.getElem?_append_right]⟩

theorem Gates.wiresOf_toList {U : Type} [AddCommGroup U] [Module F U] [FiniteDimensional F U] (u : U) :
    ∀ {k : ℕ} (gs : Gates F U k), wiresOf (List.ofFn (coord F U u)) gs.toList
      = List.ofFn (gs.run u) ++ List.ofFn (coord F U u)
  | _, nil => by simp [toList, wiresOf]
  | _, snoc gs a b => by
    simp only [toList, wiresOf, gs.wiresOf_toList u, (getD_ofFn_append _ _).1,
      (getD_ofFn_append _ _).2, run, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.cons_append]
    simp

theorem columns_keyOf {A : Type} [AddCommGroup A] [Module F A] {e : ℕ} (θ : Fin e → A) :
    columns (keyOf (F := F) θ) = θ := funext fun i => by
  simp [columns, keyOf, Pi.single_apply]
/-- over a prime field additive maps are linear -/
theorem keyOf_columns (hF : Function.Surjective (Nat.cast : ℕ → F)) {A : Type} [AddCommGroup A]
    [Module F A] {e : ℕ} (T : (Fin e → F) →+ A) : keyOf (columns T) = T := by
  refine AddMonoidHom.ext fun s => ?_
  refine .trans ?_ (congrArg T (univ_sum_single s))
  rw [map_sum]
  show ∑ i, s i • columns T i = _
  refine sum_congr rfl fun i _ => ?_
  obtain ⟨m, hm⟩ := hF (s i)
  rw [← hm, Nat.cast_smul_eq_nsmul, columns, ← map_nsmul, ← Pi.single_smul, nsmul_one]

theorem keyOf_universal {A : Type} [AddCommGroup A] [Module F A] [Finite A] {e : ℕ} :
    Universal ((unif (Fin e → A)).map (keyOf (F := F))) := by
  intro s hs
  rw [map_map]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hs
  refine map_unif_surj _ (fun θ θ' => by simp [keyOf, sum_add_distrib]) fun y =>
    ⟨Pi.single i ((s i)⁻¹ • y), ?_⟩
  simp [keyOf, Pi.single_apply, smul_smul, mul_inv_cancel₀ hi]

namespace Build
variable [Finite F] {P : Par F} {H : Hashes P} (B : Build H)

/-- the accumulation block: product gates on its listed wires -/
def last : B.circuit.LastBlock where
  inp st a := List.ofFn (coord F _ (B.accIn st a))
  gs := B.acc.toList
  wG i := B.wG i
  wU := B.wU
  wΓ := B.wΓ
  computes st a := by
    have := B.acc_run (B.accIn st a)
    simp only [Gates.wiresOf_toList, (getD_ofFn_append _ _).1]
    simp only [Hashes.accFun, accIn, coins, keyOf_columns B.ok.prime, Prod.mk.injEq] at this
    exact ⟨congrFun this.1, this.2⟩
  degree := P.E_aff

theorem compiles : B.sys.Compiles B.pos (P.inst B.M) := ⟨B.inj, B.mem, B.fit, rfl⟩

omit [Finite F] in
theorem child_out {w : B.CW} (h : B.child.gates.Rows w) : B.child.out w = H.childFun w.1 := by
  rw [← B.child_eval, Prog.eval, ← (Gates.rows_iff _ _).mp h]

theorem sat_of_rstar {st W} (h : B.circuit.Rstar B.last st W) :
    B.sys.Sat (P.pub st) (B.flat st W) ∧ B.unflat (B.flat st W) = W := by
  obtain ⟨a, ws⟩ := W
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have h0 : ∀ l, (a.ch l).2.1.1 = wiresOfTrip (a.ch l).1 := fun l => (h1 l).1
  have hw : ws = _ := ((rows_iff _ _ _).mp h3).trans (Gates.wiresOf_toList _ _)
  have c : ∀ l, B.inChild l (B.flat st (a, ws)) = (a.ch l).2 := fun l => rfl
  have p : B.inApp (B.flat st (a, ws))
      = ((st.1, fun l => (Par.bit (a.ch l).1.1, (a.ch l).1.2.1), a.w.1), a.w.2) := by
    simp only [inApp, flat, h0]; rfl
  have q : B.inAcc (B.flat st (a, ws)) = (B.accIn st a, B.acc.run (B.accIn st a)) :=
    Prod.ext rfl (funext fun i => by rw [hw]; exact (getD_ofFn_append _ _).1 i)
  have g : ∀ i : Fin B.k, ws.getD i 0 = B.acc.run (B.accIn st a) i := fun i => congrFun (congrArg Prod.snd q) i
  refine ⟨⟨rfl, ?_, ?_⟩, ?_⟩
  · rintro (⟨l, i⟩ | i | _ | i)
    · exact (h1 l).2.1 i
    · simp only [sys, p]; exact h2.1 i
    · rfl
    · simp only [sys, q]
      exact (g i).trans (((Gates.rows_iff _ (_, _)).mpr rfl) i)
  · simp only [sys, p, c]
    exact Prod.ext (funext fun l => (h1 l).2.2) (Prod.ext h2.2
      (Prod.ext (funext fun i => sub_eq_zero.mpr (h4 i)) (sub_eq_zero.mpr h5)))
  · simp only [unflat, q, p, c]
    refine Prod.ext ?_ hw.symm
    obtain ⟨ch, w, η, k, s, T, ms⟩ := a
    simp only [flat, coins, keyOf_columns B.ok.prime, Advice.mk.injEq, and_true]
    funext l
    refine Prod.ext ?_ rfl
    refine (congrArg tripOfWires (h0 l)).trans (Prod.ext ?_ rfl)
    by_cases e : (ch l).1.1 = true <;> simp [wiresOfTrip, tripOfWires, Par.bit, e]

theorem rstar_of_sat {st v} (h : B.sys.Sat (P.pub st) v) :
    B.circuit.Rstar B.last st (B.unflat v) ∧ B.flat st (B.unflat v) = v := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain rfl : v.1.1 = st := by
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) ?_)
    · simpa [sys, Par.pub] using congrFun h1 (i.castAdd _)
    · simpa [sys, Par.pub] using congrFun h1 ((i.castAdd _).natAdd _)
    · simpa [sys, Par.pub] using congrFun h1 (((0 : Fin 1).natAdd _).natAdd _)
  simp only [sys, Prod.mk_eq_zero, funext_iff, Pi.zero_apply, sub_eq_zero] at h3
  obtain ⟨a1, a2, a3, a4⟩ := h3
  have rc : ∀ l, B.child.gates.Rows (B.inChild l v) := fun l i => h2 (.inl (l, i))
  have bt : ∀ l, Par.bit ((v.1.2.1 l).1.1 = 1) = (v.1.2.1 l).1.1 := fun l => by
    have := congrArg Prod.fst (a1 l)
    rw [B.child_out (rc l)] at this
    rcases mul_eq_zero.mp this with e | e
    · replace e : (v.1.2.1 l).1.1 = 0 := e
      simp [Par.bit, e]
    · replace e : (v.1.2.1 l).1.1 = 1 := sub_eq_zero.mp e
      simp [Par.bit, e]
  have q : B.accIn v.1.1 (B.unflat v).1 = (B.inAcc v).1 := by
    simp only [accIn, unflat, coins, columns_keyOf]; rfl
  have g : ∀ i : Fin B.k, (B.unflat v).2.getD i 0 = (B.inAcc v).2 i := (getD_ofFn_append _ _).1
  have yU : v.2 (.inr (.inr none)) = v.1.1.2.2 * (B.inAcc v).2 B.wU := h2 _
  refine ⟨⟨fun l => ⟨Prod.ext (bt l).symm rfl, rc l, a1 l⟩, ?_, ?_, fun i => ?_, ?_⟩, ?_⟩
  · simp only [circuit, unflat, tripOfWires, bt]
    exact ⟨fun i => h2 (.inr (.inl i)), funext a2⟩
  · refine (rows_iff _ _ _).mpr (.trans ?_ (Gates.wiresOf_toList _ _).symm)
    rw [q, ← (Gates.rows_iff _ _).mp fun i => h2 (.inr (.inr (some i)))]; rfl
  · exact (a3 i).trans (by rw [← g]; rfl)
  · exact (congrArg _ (g _)).trans (yU.symm.trans (a4.trans (g _).symm))
  · refine Prod.ext ?_ (funext ?_)
    · simp only [flat, unflat, coins, columns_keyOf]; rfl
    · rintro (⟨l, i⟩ | i | _ | i)
      exacts [rfl, rfl, (congrArg _ (g _)).trans yU.symm, g i]

/-- the witness of the Section 6 IOP for a witness of R*, and back -/
def enc (st : P.St) (W : B.Adv × List F) := B.sys.lay B.pos (B.flat st W)
def dec (w : Fin 2 × Fin P.κ → F → F) : B.Adv × List F := B.unflat (Sys.wires B.pos w)

theorem rel_of_rstar {st W} (h : B.circuit.Rstar B.last st W) :
    (P.inst B.M).Rel (P.xhat st) (B.enc st W) ∧ B.dec (B.enc st W) = W := by
  have a := B.sat_of_rstar h
  have b := Sys.rel_of_sat B.compiles a.1
  exact ⟨b.1, by rw [dec, enc, b.2, a.2]⟩

/-- the Section 6 IOP for M, on x̂ and the layout of the wires -/
def iop := (P.inst B.M).iop.pull (B.circuit.Rstar B.last) P.xhat B.enc fun _ _ h => (B.rel_of_rstar h).1
end Build
end Reproofs
