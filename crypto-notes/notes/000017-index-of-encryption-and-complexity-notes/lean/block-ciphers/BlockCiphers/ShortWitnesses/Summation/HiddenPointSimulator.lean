import BlockCiphers.ShortWitnesses.Summation.EncapsulationAtHiddenPoint

/-! Builds the simulator for the next level of encapsulation at a partly hidden point (`Hid.succSim`), which samples
a side and a vector for each instance. Its output is the string and mask in which the calls on the sampled sides are
simulated and the others are uniform (`Hid.run_succSim`). -/

open scoped Classical

noncomputable section

namespace Pke.Kdm

open Finset

variable {lam r s h d D : ℕ} {δ ε : ℝ} {K : BinField h} {σ ρ J : Type} [Finite σ] [Finite ρ] [Fintype J] {A : Str}
  {φ : K →+ F2}

/-- The pair of the side and its vector is uniformly distributed. -/
theorem law_base_side (κ : F2 → K → K) (Φ : (ρ → K) → K) (u : ρ → K) :
    (law fun v : (ρ → K) × F2 => (base (side κ φ Φ u v.1 v.2) v.1 u, side κ φ Φ u v.1 v.2)) = unif _ := by
  refine law_bijective (Finite.injective_iff_bijective.1 fun ⟨w, a⟩ ⟨w', a'⟩ e => ?_)
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
  obtain rfl : w = w' := by rw [← base_base _ w u, e₁, e₂, base_base]
  exact congrArg _ (add_right_cancel e₂)

namespace Hid

variable {H : Hid lam K σ ρ (J × K) (Word lam)} {κ : F2 → K → K}
  (pad : Key lam → (Fin r × F2 → H.T × Word lam) × A)

omit [Fintype J] in
/-- When the two strings of some instance are both uniform, all the rest is hidden by the pad of the key
of that instance. -/
theorem pseudorandom_pads (hpad : Pseudorandom s ε pad)
    (z : Fin r × F2 → Key lam → H.Ξ × H.T × Word lam → H.T × Word lam) (t₀ : Fin r)
    (hz : ∀ b k c, z (t₀, b) k c = c.2) :
    Pseudorandom s ε fun q : (Fin r → Key lam) × (Fin r × F2 → H.Ξ × H.T × Word lam) =>
      (fun p => z p (q.1 p.1) (q.2 p), 0) + H.pads pad q.1 := by
  let own (k : Key lam) (p : Fin r × F2) : H.T × Word lam := if p.1 = t₀ then (pad k).1 p else 0
  let move (q : ((Fin r → Key lam) × (Fin r × F2 → H.Ξ × H.T × Word lam)) × Key lam) :=
    ((q.1.1, fun p => ((q.1.2 p).1, (q.1.2 p).2 + own q.2 p)), q.2)
  have inv : Function.Involutive move := fun q => by simp only [move, add_assoc, LinearBits.add_self, add_zero]
  let rest (k : Fin r → Key lam) : (Fin r × F2 → H.T × Word lam) × A :=
    ∑ t ∈ univ.erase t₀, (fun p => if p.1 = t then 0 else (pad (k t)).1 p, (pad (k t)).2)
  have := Pseudorandom.mix fun q : (Fin r → Key lam) × (Fin r × F2 → H.Ξ × H.T × Word lam) =>
    hpad.const_add ((fun p => z p (q.1 p.1) (q.2 p), 0) + rest q.1)
  rw [Pseudorandom, ← law_comp (isPart_update t₀).fst.law_set, ← law_comp (law_bijective inv.bijective)]
  refine (Indist.of_eq (law_congr fun ⟨⟨k, c⟩, k₀⟩ => ?_)).trans this |>.mono le_rfl (zero_add _).le
  have split : H.pads pad (Function.update k t₀ k₀) =
      rest k + (fun p => if p.1 = t₀ then 0 else (pad k₀).1 p, (pad k₀).2) := by
    rw [pads, ← sum_erase_add _ _ (mem_univ t₀), Function.update_self]
    exact congrArg (· + _) (sum_congr rfl fun t ht => by rw [Function.update_of_ne (ne_of_mem_erase ht)])
  simp only [move, split, add_assoc]
  rw [add_left_comm, add_left_comm _ (rest k)]
  refine congrArg _ (Prod.ext (funext fun ⟨t, b⟩ => ?_) rfl)
  by_cases e : t = t₀
  · subst e; simp [hz, own]
  · simp [e, own]

variable {P : (σ ⊕ ρ → K) → K} {F : Comb K ρ J}

omit [Fintype J] in
/-- Opening a single instance of the simulator. -/
theorem openCall_sim (s : F2) {val : (H.X.X → F2) → H.Q → K} (S : H.Sim val) (ξ : H.Ξ) (k : Key lam)
    (Y : Option (Fin lam) ⊕ H.X.X → F2 → Key lam) {c : F2 → H.T × Word lam} {v : K × H.Q → K} :
    let x := Sum.elim (fun o => o.elim s k) (S.wit ξ)
    let G := ((Coord.two _).sum H.X).sel Y x
    c s = (S.sim ξ fun a => G (.inr a), S.mask ξ + fun o => G (.inl o)) →
    (val (S.wit ξ) = fun q => ∑ θ, κ s θ * v (θ, q)) → H.openCall κ (c, x, v) = G := by
  intro x G hc hv
  have opens := S.opens ξ fun a => Y (.inr a)
  rw [hv] at opens
  change Sum.elim ((c s).2 + (H.op ((c s).1, _, _)).1) (H.op ((c s).1, _, _)).2 = G
  rw [hc]
  refine (congrArg (fun m : Word lam × _ => Sum.elim (_ + m.1) m.2) opens).trans ?_
  rw [LinearBits.add_add_cancel_middle]
  exact Sum.elim_comp_inl_inr G

variable (S : ∀ s b, H.Sim fun x q => ∑ j, (F.half κ s b).coef j * P (H.point x q j))

/-- String and mask once every call has been replaced. Here good marks the true claims and b gives the
vectors. -/
noncomputable def ideal (good : Fin r × F2 → Prop) [DecidablePred good] (b : Fin r × F2 → ρ → K)
    (Y : Fin r × (Option (Fin lam) ⊕ H.X.X) → F2 → Key lam)
    (q : (Fin r → Key lam) × (Fin r × F2 → H.Ξ × H.T × Word lam)) : (Fin r × F2 → H.T × Word lam) × A :=
  (fun p => (S p.2 (b p)).pick (good p) (fun a => Y (p.1, .inr a))
    (fun o => Y (p.1, .inl o) (o.elim p.2 (q.1 p.1))) (q.2 p), 0) + H.pads pad q.1

/-- The simulator, which samples a side and a vector for each instance. -/
noncomputable def succSim : (H.succ κ pad).Sim fun x q => ∑ j, F.coef j * P ((H.succ κ pad).point x q j) where
  wit ξ a := Sum.elim (fun o => o.elim (ξ.1 a.1).2 (ξ.2.1 a.1))
    ((S (ξ.1 a.1).2 (ξ.1 a.1).1).wit (ξ.2.2 (a.1, (ξ.1 a.1).2)).1) a.2
  sim ξ G := (fun p => if (ξ.1 p.1).2 = p.2 then ((S p.2 (ξ.1 p.1).1).sim (ξ.2.2 p).1 fun a => G (p.1, .inr a),
    (S p.2 (ξ.1 p.1).1).mask (ξ.2.2 p).1 + fun o => G (p.1, .inl o)) else (ξ.2.2 p).2) + (H.pads pad ξ.2.1).1
  mask ξ := (H.pads pad ξ.2.1).2
  shift ξ := .add_const (.pi fun p =>
    .ite _ (.prodMk (((S _ _).shift _).comp (by fun_prop)) (by fun_prop)) (.const _)) _
  opens := by
    rintro ⟨v, k, c⟩ Y
    refine Prod.ext rfl (funext fun ⟨t, o⟩ => ?_)
    change H.openCall κ (_, _, _) o = _
    refine congrFun
      (openCall_sim (v t).2 (S (v t).2 (v t).1) (c (t, (v t).2)).1 (k t) (fun o => Y (t, o)) ?_ (funext fun q => ?_)) o
    · exact (congrFun (LinearBits.add_add_cancel_right ..) _).trans (ite_eq_left rfl)
    · simp only [Comb.half, Fintype.sum_prod_type_right, mul_sum, mul_assoc]
      rfl

theorem run_succSim (Y : (H.succ κ pad).X.Mat lam) (v : Fin r → (ρ → K) × F2) (b : Fin r × F2 → ρ → K)
    (hb : ∀ t, b (t, (v t).2) = (v t).1) (q) :
    (succSim pad S).run Y (v, q) = ideal pad S (fun p => (v p.1).2 = p.2) b Y q := by
  refine Prod.ext (congrArg (· + (H.pads pad q.1).1) (funext fun ⟨t, s⟩ => ?_)) (zero_add _).symm
  by_cases e : (v t).2 = s
  · subst e
    simp only [Kem.Sim.pick, Kem.Sim.run, ite_true, Prod.mk_add_mk, add_zero]
    rw [hb t]
    exact Prod.ext rfl (congrArg (_ + ·) (funext fun o => ite_eq_right fun h => h.1))
  · simp only [Kem.Sim.pick, ite_eq_right e]

/-- The side and its vector play the role of the simulator's coins. -/
theorem law_run_succSim (Y : (H.succ κ pad).X.Mat lam) (Φ : (ρ → K) → K) (u : ρ → K) :
    law ((succSim pad S).run Y) = law fun ξ : (Fin r → (ρ → K) × F2) × _ =>
      ideal pad S (fun p => side κ φ Φ u (ξ.1 p.1).1 (ξ.1 p.1).2 = p.2) (fun p => base p.2 (ξ.1 p.1).1 u) Y ξ.2 :=
  (law_comp (law_pair_unif (law_pi_unif fun _ => law_base_side (φ := φ) κ Φ u) fun _ => law_id) _).symm.trans
    (law_congr fun ξ => run_succSim pad S Y _ (fun p => base p.2 (ξ.1 p.1).1 u) (fun _ => rfl) ξ.2)

theorem Secure.succ {pad : Key lam → (Fin r × F2 → H.T × Word lam) × A} (hH : H.Secure φ D d s δ)
    (hκ : IsSplit κ d) (hpad : Pseudorandom s ε pad) (small : 1 / 2 ^ r ≤ ε) :
    (H.succ κ pad).Secure φ D (2 * d) s (2 * r * δ + 2 * ε) := fun P hP F y hF => by
  choose S hS using fun s b => hH P hP (F.half κ s b) y (F.eval_half κ s b P y ▸ (hκ ρ _ hF).1 s b)
  refine ⟨succSim pad S, fun u e Y => ?_⟩
  let o (v : (ρ → K) × F2) : F2 := side κ φ (F.eval P y) u v.1 v.2
  have replace (good : F2 → F2 → Prop) [∀ a s, Decidable (good a s)]
      (iff : ∀ a s, a = s * (1 + e + φ (F.eval P y u)) ↔ good a s) :
      (law fun ω => (H.succ κ pad).make ω P F u e Y y) ≈[s, 2 * r * δ]
        law fun ξ : (Fin r → (ρ → K) × F2) × _ =>
          ideal pad S (fun p => good (o (ξ.1 p.1)) p.2) (fun p => base p.2 (ξ.1 p.1).1 u) Y ξ.2 := by
    refine Indist.law_prod fun v => Indist.law_prod fun k => ?_
    have call (p : Fin r × F2) := hS p.2 (base p.2 (v p.1).1 u) (u + base p.2 (v p.1).1 u)
      ((v p.1).2 + p.2 * (e + 1)) fun a => Y (p.1, .inr a)
    simp only [Comb.eval_half, hκ.claim_iff φ hF, iff] at call
    have := (Indist.pi fun p => (call p).pick fun o => Y (p.1, .inl o) (o.elim p.2 (k p.1))).map_shift
      (f := fun c => (c, 0) + H.pads pad k) (by fun_prop)
    exact this.mono le_rfl (by simp [mul_comm])
  refine ⟨fun g => ?_, fun g => ?_⟩
  · have : 1 + e + φ (F.eval P y u) = 1 := by rw [g, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    exact law_run_succSim (φ := φ) pad S Y (F.eval P y) u ▸
      (replace (· = ·) fun a s => by rw [this, mul_one]).mono le_rfl (by linarith [hpad.nonneg])
  · have : 1 + e + φ (F.eval P y u) = 0 := by rw [← F2.add_one_eq_of_ne g]; generalize φ _ = a; decide +revert
    refine (replace (fun a _ => a = 0) fun a s => by rw [this, mul_zero]).trans ?_
    have sides : (law fun (v : Fin r → (ρ → K) × F2) t => o (v t)) = unif _ := law_pi_unif fun _ =>
      (law_comp (law_base_side κ (F.eval P y) u) Prod.snd).trans (law_snd fun a => a)
    have rare : ((unif _).pr fun v : Fin r → (ρ → K) × F2 => (fun t => o (v t)) = 0) ≤ ε :=
      (pr_eq_of_unif sides 0).trans_le (by simpa using small)
    rw [← law_id, ← law_snd (Ξ := Fin r → (ρ → K) × F2)]
    refine two_mul ε ▸ Indist.law_prod_bad hpad.nonneg rare fun v hv => ?_
    obtain ⟨t₀, ht⟩ := Function.ne_iff.1 hv
    exact pseudorandom_pads pad hpad (fun p k c => (S p.2 (base p.2 (v p.1).1 u)).pick (o (v p.1) = 0)
      (fun a => Y (p.1, .inr a)) (fun o => Y (p.1, .inl o) (o.elim p.2 k)) c) t₀ fun b k c => ite_eq_right ht

end Hid

end Pke.Kdm
