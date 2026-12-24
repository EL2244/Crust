import Vrf.Lattice.Witness.Broken
import Vrf.Lattice.Proof.Lifts.Main
import Vrf.Lattice.Proof.Bytes.Main
/-! # The lattice terms of Theorem 4 are needed, and vanish for some attackers -/
noncomputable section
namespace Vrf.Lattice.Witness
open Classical Common Quantum Vrf.Core Claims Qrom

/-- Says whether t_7 has ternary k and e_7. This search makes one call of the hash. -/
def searcher (P : Params) : Player P Prop := fun pk =>
  (fun σ => let K7 := Binding.read P σ (pk 0); ∃ k e, Ternary k ∧ (∀ a, Ternary (e a)) ∧ K7 = Layer.make P.q K7.A 0 e k) <$>
    call (R := Reply P) (.inl (xofIn P 2 ((pk 0).take (P.offset 6))))
/-- The search tells the prover from the simulator, so the bound fails without the lattice terms. -/
def Needed (P : Params) : Prop := ∀ [NeZero P.q] rule, (∀ pk, Law.Calls Sum.isLeft (searcher P pk) 1) ∧ Sends Sum.isLeft (searcher P) 0 ∧
  1 - 1 / 2 ^ 256 ≤ (simulator P rule).delta (rom P) (fun _ => unif Output) (searcher P)
/-- For an attacker that always says yes, whatever it asks, the six terms of the key are 0. If it makes no request, so are all seven. -/
def Vanish : Prop := ∀ (S : Step6) [NeZero S.P.q] (A : Player S.P Prop), (∀ pk, Leaves id (A pk)) →
  keyTerms S.P A = 0 ∧ (Sends Sum.isLeft A 0 → S.lattices A = 0)
def TermsClaim : Prop := Sets Needed ∧ Vanish

section
variable {Q α σ : Type} {R : Q → Type}
theorem lawWith_yields (h : (x : Q) → σ → PMF (R x × σ)) {p : Prog Q R Prop} (u : Yields p id) (s : σ) :
    (lawWith h p s).map Prod.fst = .pure True := by
  induction p generalizing s with
  | ret a => exact (PMF.pure_map ..).trans (congrArg _ (eq_true u))
  | draw q k ih => exact (PMF.map_bind ..).trans ((bind_congr_support q fun b hb => ih b (u b hb) s).trans (PMF.bind_const ..))
  | ask x k ih => exact (PMF.map_bind ..).trans ((congrArg (h x s).bind (funext fun r => ih r.1 (u.2 r.1) r.2)).trans (PMF.bind_const ..))
theorem shown_zero {A T : Type} [CommRing A] [Fintype A] {k m : ℕ} (E : Env Q R) (χ ψ) (π : (Fin m → A) → T)
    {D : Matrix (Fin m) (Fin k) A × T → Prog Q R Prop} (u : ∀ z, Yields (D z) id) : mlweShown E χ ψ π D = 0 := by
  have one (p : PMF _) : E.Pr (sample p >>= D) = 1 := by
    simp only [Env.Pr, Env.law, lawWith_yields E.answer (p := sample p >>= D) fun b _ => u b]
    simp
  simp only [mlweShown, Common.tell, one, sub_self]
theorem yields_served {G τ : Type} {RG : G → Type} {p : Prog Q R α} {F : α → Prop} (u : Yields p F)
    (h : (x : Q) → τ → Prog G RG (R x × τ)) (s : τ) : Yields (p.serve h s) (F ·.1) := by
  induction p generalizing s with
  | ret a => exact u
  | draw q k ih => exact fun b hb => ih b (u b hb) s
  | ask x k ih => exact yields_bind.2 (yields_all _ fun r => ih r.1 (u.2 r.1) r.2)
end
theorem yields_sim {P : Params} {G D J : Type} {RG : G → Type} {first : J → Prog G RG (Public P × D)} {H secret} {A : Player P Prop}
    (u : ∀ pk, Leaves id (A pk)) (j : J) : Yields ((simCode first H secret).run A j) id :=
  yields_of_leaves (Hop.leaves_bind (Hop.leaves_true _) fun _ _ => Hop.leaves_bind (Live.serve (u _) _ _) fun _ h => h)
theorem yields_quiet (T : Rerand.Setting) {Q : Type} {R : Q → Type} (v : Prop) {p : Prog (Q ⊕ Rerand.Ask T.X) (Two R T.Reply) Prop}
    (u : Yields p id) (c : Law.Calls Rerand.isRequest p 0) (t) :
    Yields (p.serve (T.reduction R (some v)).host (t, False)) fun r => r.1 ∧ ¬ r.2.2 := by
  induction p with
  | ret a => exact ⟨u, id⟩
  | draw q k ih => exact fun b hb => ih b (u b hb) (c b hb)
  | ask x k ih =>
    rcases x with y | x | x
    exacts [⟨le_rfl, fun r => ih r (u.2 r) (c.2 r)⟩, ⟨le_rfl, fun r => ih _ (u.2 _) (c.2 _)⟩, absurd c.1 (by simp [Rerand.isRequest])]
theorem vanish : Vanish := by
  intro S _ A u
  have key {J : Type} (i patch put) (z : J) : Yields ((hybrid S.P i patch put).run A z) id := by
    unfold hybrid; exact yields_sim u z
  have six : keyTerms S.P A = 0 := by
    simp only [keyTerms, red1, red2, red3, red4, red5, red6, keyReduction, shown_zero _ _ _ _ (key _ _ _), abs_zero, add_zero]
  refine ⟨six, fun hN => ?_⟩
  have quiet (z) : Law.Calls Rerand.isRequest (S.around.run A z) 0 := by
    unfold Step6.around
    refine Lifts.simCode_requests (n := 0) (fun j => ?_) (fun _ _ => ?_) (fun _ _ => ?_) hN z
    · exact Hop.calls_add (n := 0) (m := 0) (Lifts.left_free (fun _ => rfl) _) fun _ _ _ => ⟨le_rfl, fun _ _ _ => trivial⟩
    · refine ⟨le_rfl, fun σ => ?_⟩
      dsimp only [Prog.bind]
      split
      exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
    · exact Hop.calls_one _
  have yes (z) : Yields (S.around.run A z) id := by
    unfold Step6.around; exact yields_sim u z
  have last (v) : S.term v A = 0 := shown_zero _ _ _ _ fun z => by
    refine yields_map.2 (yields_served (F := id) (yields_bind.2 ((yields_quiet S.rerand v (yes _) (quiet _) _).imp fun r h => ?_)) _ _)
    exact (if_neg h.2).mpr h.1
  simp only [Step6.lattices, six, last, abs_zero, add_zero, max_self]

theorem ideal_run (P : Params) [NeZero P.q] (rule) (g) : fixed g ((codeOf ((simulator P rule).game fun _ => unif Output)).run (searcher P) ()) =
    (uniformHead P (sharedAt fun p => g (.inl p))).bind fun K => (uniformT P.q 1 P.bind).map fun t =>
      ∃ k e, Ternary k ∧ (∀ a, Ternary (e a)) ∧ t = (Layer.make P.q (.draw _ _ P.n6 P.q (g (.inl (xofIn P 2 K.bytes)))) 0 e k).t := by
  refine congrArg (PMF.bind _) (funext fun K => bind_congr_support _ fun t ht => ?_)
  refine (congrArg (PMF.bind _) (funext fun l => ?_)).trans (PMF.bind_const (repeatsLaw P) _)
  let k : Public P := ⟨K, ⟨t, .draw _ _ _ P.q (g (.inl (xofIn P 2 K.bytes)))⟩, l⟩
  have e : k.pk.take (P.offset 6) = K.bytes := take_keyBytes ..
  have i (d) : inputOf P k.pk 2 d (xofIn P 2 K.bytes) = none := dif_neg fun ⟨_, h⟩ => xofIn_ne_hashIn (by decide) h
  have r : t.Reduced P.q := by
    obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 ht
    exact fun a i j => ⟨Int.natCast_nonneg _, Int.ofNat_lt.2 (ZMod.val_lt _)⟩
  have h : fixed g (((simulator P rule).game fun _ => unif Output).host (.inl (xofIn P 2 K.bytes)) ((k, [], []), [])) =
      pure (g (.inl (xofIn P 2 K.bytes)), ((k, [], []), [])) := by
    simp only [System.Sim.game, simulator, lookup, List.find?_nil, Option.elim, i]
    rfl
  show fixed g ((searcher P fun _ => k.pk).serve ((simulator P rule).game fun _ => unif Output).host ((k, [], []), []) >>= fun r => pure r.1) = _
  rw [searcher, e]
  refine (Hop.fixed_bind ..).trans ((congrArg (PMF.bind · _) ((Hop.fixed_bind ..).trans ((congrArg (PMF.bind · _) h).trans
    (PMF.pure_bind ..)))).trans ((PMF.pure_bind ..).trans (congrArg PMF.pure ?_)))
  dsimp only
  rw [show Binding.read P (g (.inl (xofIn P 2 K.bytes))) k.pk = k.K7 from Binding.read_t (K7 := k.K7) r K _]
  exact propext (exists₂_congr fun _ _ => and_congr_right' (and_congr_right' ⟨congrArg Layer.t, congrArg (Layer.mk · _)⟩))
theorem ideal_le (P : Params) [NeZero P.q] (few : 2 * 3 ^ (P.n6 + P.bind) ≤ P.q ^ P.bind) (A : Mat 1 P.bind P.n6) :
    (uniformT P.q 1 P.bind).map (fun t => ∃ k e, Ternary k ∧ (∀ a, Ternary (e a)) ∧ t = (Layer.make P.q A 0 e k).t) True ≤ (2 ^ 256)⁻¹ := by
  let up {n : ℕ} (v : Fin n → Fin 256 → Fin 3) : Vec n := fun i => .of fun u => (v i u).val - 1
  have on {n : ℕ} {v : Vec n} (h : Ternary v) : ∃ v', up v' = v :=
    ⟨fun i u => ⟨(v i u + 1).toNat, by have := abs_le.1 (h i u); omega⟩, funext fun i => funext fun u => by
      have := abs_le.1 (h i u); show ((v i u + 1).toNat : ℤ) - 1 = v i u; omega⟩
  let f (v : (Fin P.n6 → Fin 256 → Fin 3) × (Fin P.bind → Fin 256 → Fin 3)) : Fin 1 → Fin P.bind → Ring P.q :=
    fun a => modq P.q ((Layer.make P.q A 0 (fun _ => up v.2) (up v.1)).t a)
  rw [uniformT, PMF.map_comp, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  refine le_trans (MeasureTheory.measure_mono (t := ↑(Finset.univ.image f)) fun u hu => ?_) ?_
  · obtain ⟨k, e, hk, he, h⟩ := of_eq_true hu
    obtain ⟨k, rfl⟩ := on hk; obtain ⟨e', h'⟩ := on (he 0)
    refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨(k, e'), Finset.mem_univ _, ?_⟩)
    have : e = fun _ => up e' := funext fun a => by rw [Subsingleton.elim a 0, h']
    simp only [f, ← this, ← h]
    funext a i j
    exact ZMod.natCast_zmod_val (u a i j) ▸ Int.cast_natCast _
  · rw [PMF.toOuterMeasure_uniformOfFintype_apply, Fintype.card_congr (β := Fin 1 → Fin P.bind → Fin 256 → ZMod P.q) (α := Fin 1 → Fin P.bind → Ring P.q) (.refl _)]
    have c : Fintype.card ↑(↑(Finset.univ.image f) : Set (Fin 1 → Fin P.bind → Ring P.q)) ≤ (3 ^ (P.n6 + P.bind)) ^ 256 := by
      refine (Fintype.card_of_subtype _ fun _ => Finset.mem_coe.symm).le.trans (Finset.card_image_le.trans (le_of_eq ?_))
      rw [Finset.card_univ, Fintype.card_prod, pow_add, mul_pow]
      simp only [Fintype.card_fun, Fintype.card_fin, ← pow_mul, mul_comm]
    have := Nat.pow_le_pow_left few 256
    rw [ENNReal.div_le_iff (by simp [NeZero.ne]) (by simp), ← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (by simp) (by simp)]
    have d : Fintype.card (Fin 1 → Fin P.bind → Fin 256 → ZMod P.q) = (P.q ^ P.bind) ^ 256 := by simp [← pow_mul, mul_comm]
    rw [d]
    exact_mod_cast (Nat.mul_le_mul_right _ c).trans (by rwa [mul_pow, mul_comm] at this)
theorem layer_le {I Q G α : Type} {R : Q → Type} {RG : G → Type} (ν) (L : Common.Layer I R α Unit RG Prop) (A) {b : ℝ}
    (h : ∀ g, (Env.fixed g).Pr ((codeOf L).run A ()) ≤ b) : (Env.random ν).Pr (L.run A ()) ≤ b := by
  have := Proof.linear {()} (fun _ => 1) (fun _ => (codeOf L).run A ()) b
    (Proof.whole_tabled (Proof.whole_beside (Proof.whole_random ν) (Proof.whole_random L.ν)) _) fun g => by simpa using h g
  rw [Finset.sum_singleton, one_mul] at this
  rw [Common.Layer.run, Env.Pr, Proof.law_aside]
  exact this
theorem needed (P : Params) (few : 2 * 3 ^ (P.n6 + P.bind) ≤ P.q ^ P.bind) : Needed P := by
  intro _ rule
  have hq : 0 < P.q := Nat.pos_of_ne_zero (NeZero.ne _)
  have tab : Tabled (rom P) fun _ => true := Proof.whole_tabled (Proof.whole_random _) _
  have real : (user P rule).real (rom P) (searcher P) = 1 := pr_one tab fun g => by
    refine (congrArg (PMF.bind _) (funext fun seed => ?_)).trans (PMF.bind_const ..)
    let k := keyAt g seed
    show PMF.pure (let K7 := Binding.read P (g (xofIn P 2 (k.pk.take (P.offset 6)))) k.pk; ∃ s e, _ ∧ _ ∧ K7 = Layer.make P.q K7.A 0 e s) = _
    obtain ⟨-, e, -, e'⟩ := keyOf_ok hq seed (g (xofIn P 1 (List.ofFn seed))) (sharedAt g) (g (xofIn P 2 k.K.bytes))
    have s := Secrets.draw_small P (g (xofIn P 1 (List.ofFn seed)))
    rw [show k.pk.take _ = k.K.bytes from e, show Binding.read P (g (xofIn P 2 k.K.bytes)) k.pk = k.K7 from e']
    exact congrArg _ (eq_true ⟨_, _, s.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.2.2.2.2, rfl⟩)
  have ideal : (rom P).Pr (((simulator P rule).game fun _ => unif Output).run (searcher P) ()) ≤ 1 / 2 ^ 256 := by
    refine layer_le _ _ _ fun g => ?_
    · rw [Env.Pr, Env.law_fixed, ideal_run, PMF.bind_apply]
      refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((ENNReal.tsum_le_tsum fun K => mul_le_mul_right (ideal_le P few _) _).trans ?_)
      rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow two_pos.le,
        ENNReal.ofReal_ofNat]
  refine ⟨fun _ => ⟨le_rfl, fun _ => trivial⟩, fun _ => ⟨le_rfl, fun _ => trivial⟩, le_trans ?_ (le_abs_self _)⟩
  linarith
theorem termsClaim : TermsClaim := ⟨⟨needed _ (by decide +kernel), needed _ (by decide +kernel), needed _ (by decide +kernel),
  needed _ (by decide +kernel)⟩, vanish⟩
end Vrf.Lattice.Witness
