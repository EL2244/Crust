import BlockCiphers.ShortWitnesses.Summation.EncapsulationAtPublicPoint

/-! Proves that encapsulation at a public point is perfectly secure for constant polynomials (`Pub.secure_zero`).
Builds the simulator for the next level (`Pub.succSim`), which simulates the calls with a true claim and takes the
remaining ones uniform. -/

open scoped Classical

noncomputable section

namespace Pke.Kdm

open Finset

variable {lam s h d : ℕ} {δ ε : ℝ} {K : BinField h} {σ : Type} [Finite σ] {A : Str} {φ : K →+ F2}

namespace Pub

theorem secure_zero : (Pub.zero lam φ σ A).Secure φ 1 s 0 := fun Φ hΦ y _ => by
  refine ⟨⟨fun _ => 0, fun _ _ => 0, fun _ => 0, fun _ => .const _, fun _ _ => Prod.ext rfl (funext nofun)⟩,
    fun e Y => ⟨fun g => .of_eq ?_, fun g => .of_law_eq (law_bijective ?_)⟩⟩ <;> rw [hΦ.eq_of_one y 0] at g
  · simp only [zero, ite_eq_left g]
    exact (law_const _).trans (law_const (Ω := Unit) _).symm
  · simp only [zero, ite_eq_right g]
    exact ⟨fun _ _ e => congrArg Prod.snd e, fun p => ⟨p.2, Prod.ext (Subsingleton.elim _ _) rfl⟩⟩

variable {P : Pub lam K σ (.of (Key lam))} {κ : F2 → K → K} (pad : Key lam → (Call lam → P.T × Key lam) × A)
  {Φ : (σ → K) → K} {y : σ → K} {w : (Call lam → σ → K) × (Call lam → P.W)}

theorem isShift_wrap (r s : Call lam → F2) : IsShift (P.wrap pad r s) := by
  unfold wrap; fun_prop

/-- Given the calls, the key is uniform, provided each row contains a call that does not depend on its side. -/
theorem pseudorandom_wrap (hpad : Pseudorandom s ε pad) {C : Type} [Finite C] [Nonempty C]
    (c : Call lam → F2 → C → P.T × Key lam) (τ : Fin lam → Fin lam) (hτ : ∀ j a b, c (j, τ j) a = c (j, τ j) b) :
    Pseudorandom s ε fun p : (Call lam → F2) × C => (fun t => c t (p.1 t) p.2, 0) + pad (key p.1) := by
  let emb (k : Key lam) : Call lam → F2 := fun t => if t.2 = τ t.1 then k t.1 else 0
  have resample : (law fun q : ((Call lam → F2) × C) × Key lam => (q.1.1 + emb q.2, q.1.2)) = unif _ :=
    law_fst_of_bijective (e := fun q : ((Call lam → F2) × C) × Key lam => ((q.1.1 + emb q.2, q.1.2), q.2))
      (Function.Involutive.bijective fun q => by simp only [add_assoc, LinearBits.add_self, add_zero])
  have := Pseudorandom.mix fun p : (Call lam → F2) × C =>
    (hpad.comp_key (law_add_left (key p.1))).const_add (fun t => c t (p.1 t) p.2, 0)
  rw [Pseudorandom, ← law_comp resample]
  refine (Indist.of_eq (law_congr fun q => ?_)).trans this |>.mono le_rfl (zero_add _).le
  congr 1
  · refine Prod.ext (funext fun ⟨j, j'⟩ => ?_) rfl
    by_cases e : j' = τ j
    · subst e; exact congrFun (hτ _ _ _) _
    · simp [emb, e]
  · congr 1
    funext j
    simp [key, emb, sum_add_distrib]

theorem sel_call (Y : Option P.X.X → F2 → Key lam) (x : P.X.X → F2) :
    (Coord.oneSided (Option P.X.X)).sel Y (fun o => o.elim 1 x) =
      fun o => o.elim (Y none 1) (P.X.sel (fun a => Y (some a)) x) := by
  funext o
  cases o <;> simp [Coord.sel, P.one]

/-- The opening of a single call of the simulator. -/
theorem openCall_sim {s : F2} {v : K × Option (F2 × P.Q) → K} (S : P.Sim fun _ q => ∑ θ, κ s θ * v (θ, some (s, q)))
    (good : Prop) [Decidable good] (Y : Option P.X.X → F2 → Key lam) (c : P.Ξ × P.T × Key lam) :
    let x (o : Option P.X.X) : F2 := if good then o.elim 1 (S.wit c.1) else 0
    let G := (Coord.oneSided (Option P.X.X)).sel Y x
    P.openCall κ (s, if good then (S.sim c.1 fun a => G (some a), S.mask c.1 + G none) else c.2, x, v) = G := by
  by_cases g : good
  · simp only [ite_eq_left g, sel_call, openCall, Option.elim_none, Option.elim_some, ite_true, S.opens]
    rw [LinearBits.add_add_cancel_middle]
  · funext o
    simp [g, openCall, Coord.sel]

variable (S : ∀ t s, P.Sim fun _ q =>
  half κ s Φ (base s (w.1 t) y) (P.pts (y + base s (w.1 t) y, w.2 t) q))

/-- The string and the mask once every call has been replaced; good indicates the true claims. -/
noncomputable def ideal (good : Call lam → F2 → F2 → Prop) [∀ t r s, Decidable (good t r s)]
    (Y : Call lam × Option P.X.X → F2 → Key lam)
    (ξ : (Call lam → F2) × (Call lam → F2) × (Call lam → P.Ξ × P.T × Key lam)) :
    ((Call lam → F2) × (Call lam → P.T × Key lam)) × A :=
  P.wrap pad ξ.1 ξ.2.1 fun t => (S t (ξ.2.1 t)).pick (good t (ξ.1 t) (ξ.2.1 t)) (fun a => Y (t, some a))
    (Y (t, none) 1) (ξ.2.2 t)

variable (φ) in
/-- The simulator: it simulates the calls with a true claim and takes the remaining ones uniform. -/
noncomputable def succSim : (P.succ φ κ pad).Sim fun _ q => Φ ((P.succ φ κ pad).pts (y, w) q) where
  wit ξ a := if side κ φ Φ y (w.1 a.1) (ξ.1 a.1) = ξ.2.1 a.1 then
    a.2.elim 1 ((S a.1 (ξ.2.1 a.1)).wit (ξ.2.2 a.1).1) else 0
  sim ξ G := (P.wrap pad ξ.1 ξ.2.1 fun t => if side κ φ Φ y (w.1 t) (ξ.1 t) = ξ.2.1 t then
    ((S t (ξ.2.1 t)).sim (ξ.2.2 t).1 fun a => G (t, some a), (S t (ξ.2.1 t)).mask (ξ.2.2 t).1 + G (t, none))
    else (ξ.2.2 t).2).1
  mask ξ := (pad (key ξ.2.1)).2
  shift ξ := .fst <| (isShift_wrap pad _ _).comp <| .pi fun t =>
    .ite _ (.prodMk (((S t _).shift _).comp (by fun_prop)) (by fun_prop)) (.const _)
  opens := by
    rintro ⟨r, s, c⟩ Y
    have found : P.sides φ κ (r, fun a => if side κ φ Φ y (w.1 a.1) (r a.1) = s a.1 then
        a.2.elim 1 ((S a.1 (s a.1)).wit (c a.1).1) else 0, fun q => Φ ((P.succ φ κ pad).pts (y, w) q)) = s := by
      funext t
      change side κ φ Φ y (w.1 t) (r t) + (if side κ φ Φ y (w.1 t) (r t) = s t then 1 else 0) + 1 = s t
      generalize side κ φ Φ y (w.1 t) (r t) = a; generalize s t = b; decide +revert
    refine Prod.ext (congrArg (fun s => (pad (key s)).2) found) (funext fun a => ?_)
    refine Eq.trans ?_ (congrFun (openCall_sim (v := fun q => Φ ((P.succ φ κ pad).pts (y, w) (a.1, q)))
      (S a.1 (s a.1)) (side κ φ Φ y (w.1 a.1) (r a.1) = s a.1) (fun o => Y (a.1, o)) (c a.1)) a.2)
    simp only [succ, wrap] at found ⊢
    simp only [found, add_assoc, LinearBits.add_self, add_zero]
    rfl

theorem run_succSim (Y : (P.succ φ κ pad).X.Mat lam) :
    (succSim φ pad S).run Y = ideal pad S (fun t r s => side κ φ Φ y (w.1 t) r = s) Y := by
  funext ⟨r, s, c⟩
  refine Prod.ext (congrArg (fun c => (P.wrap pad r s c).1) (funext fun t => ?_)) rfl
  by_cases e : side κ φ Φ y (w.1 t) (r t) = s t
  · have wit : (fun o => (succSim φ pad S).wit (r, s, c) (t, o)) = fun o => o.elim 1 ((S t (s t)).wit (c t).1) :=
      funext fun _ => ite_eq_left e
    have entry (o) : (P.succ φ κ pad).X.sel Y ((succSim φ pad S).wit (r, s, c)) (t, o) = _ :=
      congrFun ((congrArg ((Coord.oneSided _).sel fun o => Y (t, o)) wit).trans (sel_call _ _)) o
    simp only [Kem.Sim.pick, Kem.Sim.run, entry, ite_eq_left e, Option.elim, Prod.mk_add_mk, add_zero]
  · simp only [Kem.Sim.pick, ite_eq_right e]

theorem pseudorandom_ideal (hpad : Pseudorandom s ε pad) (small : (lam : ℝ) / 2 ^ lam ≤ ε)
    (Y : Call lam × Option P.X.X → F2 → Key lam) :
    Pseudorandom s (2 * ε) (ideal pad S (fun t r _ => side κ φ Φ y (w.1 t) r = 0) Y) := by
  let o (r : Call lam → F2) (j : Fin lam) : Fin lam → F2 := fun j' => side κ φ Φ y (w.1 (j, j')) (r (j, j'))
  have rare : ((unif _).pr fun r => ∃ j, o r j = 0) ≤ ε := by
    have row (j : Fin lam) : (law fun r => o r j) = unif _ :=
      (law_comp (law_restrict (Prod.mk_right_injective j)) _).trans (law_pi_unif fun j' => law_add_right _)
    exact (Law.pr_exists_le_card_mul_const _ fun j => (pr_eq_of_unif (row j) 0).le).trans
      (by simpa [div_eq_mul_inv] using small)
  rw [Pseudorandom, ← law_bijective (Equiv.prodAssoc _ _ _).symm.bijective]
  refine two_mul ε ▸ Indist.law_prod_bad hpad.nonneg rare fun r hr => ?_
  choose τ hτ using fun j => Function.ne_iff.1 (not_exists.1 hr j)
  have := pseudorandom_wrap pad hpad (fun t s (c : Call lam → P.Ξ × P.T × Key lam) =>
    (S t s).pick (side κ φ Φ y (w.1 t) (r t) = 0) (fun a => Y (t, some a)) (Y (t, none) 1) (c t)) τ
    fun j a b => funext fun c => (ite_eq_right (hτ j)).trans (ite_eq_right (hτ j)).symm
  convert Indist.map_shift this (f := fun p => ((r, p.1), p.2)) (by fun_prop) using 1
  exacts [law_congr fun p => Prod.ext rfl (zero_add _).symm, rfl]

theorem Secure.succ {pad : Key lam → (Call lam → P.T × Key lam) × A} (hP : P.Secure φ d s δ) (hκ : IsSplit κ d)
    (hpad : Pseudorandom s ε pad) (small : (lam : ℝ) / 2 ^ lam ≤ ε) :
    (P.succ φ κ pad).Secure φ (2 * d) s (lam ^ 2 * δ + 2 * ε) := fun Φ hΦ y w => by
  choose S hS using fun t s => hP _ ((hκ σ Φ hΦ).1 s (base s (w.1 t) y)) (y + base s (w.1 t) y) (w.2 t)
  refine ⟨succSim φ pad S, fun e Y => ?_⟩
  have replace (good : Call lam → F2 → F2 → Prop) [∀ t r s, Decidable (good t r s)]
      (iff : ∀ t r s, side κ φ Φ y (w.1 t) r = s * (1 + e + φ (Φ y)) ↔ good t r s) :
      (law fun ω => (P.succ φ κ pad).make ω ((P.succ φ κ pad).bOf ω y w) Φ e Y) ≈[s, lam ^ 2 * δ]
        law (ideal pad S good Y) := by
    refine Indist.law_prod fun r => Indist.law_prod fun s => ?_
    have := (Indist.pi fun t => (propext ((hκ.claim_iff φ hΦ y (w.1 t) (r t) e (s t)).trans (iff ..)) ▸
      hS t (s t) (r t + s t * (e + 1)) fun a => Y (t, some a)).pick (Y (t, none) 1)).map_shift (isShift_wrap pad r s)
    exact this.mono le_rfl (by simp [sq])
  refine ⟨fun g => ?_, fun g => ?_⟩
  · have : 1 + e + φ (Φ y) = 1 := by rw [g, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    exact run_succSim pad S Y ▸ (replace _ fun t r s => by rw [this, mul_one]).mono le_rfl (by linarith [hpad.nonneg])
  · have : 1 + e + φ (Φ y) = 0 := by rw [← F2.add_one_eq_of_ne g]; generalize φ _ = a; decide +revert
    exact (replace _ fun t r s => by rw [this, mul_zero]).trans (pseudorandom_ideal pad S hpad small Y)

end Pub

end Pke.Kdm
