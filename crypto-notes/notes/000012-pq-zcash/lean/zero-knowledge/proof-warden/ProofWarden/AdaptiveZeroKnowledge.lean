import ProofWarden.PerfectZeroKnowledge

/-! Perfect zero knowledge of the warden's IOP against an adaptive verifier. -/
set_option linter.deprecated false
set_option linter.unusedSectionVars false
open Finset
namespace WardenIop
open Classical
noncomputable section
variable {F : Type} [Field F] [Fintype F] [CharP F 2] [Algebra (ZMod 2) F]
variable {X : Type} [Fintype X] {n a b ng t : ℕ} (K : Circ F X a ng) (deg : Ix X n a b → ℕ)
local notation "W" => Ix X n a b → F
local notation "Vw" => View F X n a b t

/-- the honest prover's answers to (c,J); unused message slots are 0 -/
def Circ.hon (c : Ch F) (J : Fin t → F) (f m : W) : Vw :=
  ⟨⟨fun s => if s < n then K.H c.r c.zs (wires f) s + padL f s else 0,
    K.H4 c.zs (wires f) (f .al) (f .be) + pad4L f, K.aa c.zs c.zl f, K.bb c.zs c.zl f,
    fun s => if s < a then raw f frob (K.w0 c.r c.zs c.zl c.η) piL piL' c.es s + piL s f else 0,
    K.Om c m⟩, m + c.lam • f, fun j => ev deg (J j) f, fun j => ev deg (J j) m⟩
def Norm (v : Vw) : Prop := (∀ s, ¬ s < n → v.μ.g s = 0) ∧ ∀ s, ¬ s < a → v.μ.y s = 0

lemma hon_iff (c : Ch F) (J : Fin t → F) (f m : W) (v : Vw) :
    K.hon deg c J f m = v ↔ Norm v ∧ K.Prod deg c J v f m := by
  constructor
  · rintro rfl
    exact ⟨⟨fun s h => if_neg h, fun s h => if_neg h⟩,
      ⟨⟨fun s h => if_pos h, rfl, rfl, rfl, fun s h => if_pos h⟩, rfl⟩, rfl, fun j => ⟨rfl, rfl⟩⟩
  · obtain ⟨⟨g, g4, A, B, y, σ⟩, q, o1, o2⟩ := v
    rintro ⟨⟨n1, n2⟩, ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩, h7, h8⟩
    simp only [Circ.hon, View.mk.injEq, Msg.mk.injEq]
    refine ⟨⟨funext fun s => ?_, h2.symm, h3.symm, h4.symm, funext fun s => ?_, h6.symm⟩, h7.symm,
      funext fun j => (h8 j).1.symm, funext fun j => (h8 j).2.symm⟩
    · split_ifs with h; exacts [(h1 s h).symm, (n1 s h).symm]
    · split_ifs with h; exacts [(h5 s h).symm, (n2 s h).symm]

/-- the first s prover moves agree -/
def Agree (s : ℕ) (v v' : Vw) : Prop :=
  (∀ i < n, i < s → v.μ.g i = v'.μ.g i) ∧ (n < s → v.μ.g4 = v'.μ.g4) ∧
  (n+1 < s → v.μ.A = v'.μ.A ∧ v.μ.B = v'.μ.B) ∧ (∀ i < a, n+2+i < s → v.μ.y i = v'.μ.y i) ∧
  (n+2+a < s → v.μ.σ = v'.μ.σ) ∧ (n+3+a < s → v.q = v'.q)
/-- deterministic verifier; each challenge is any function of the earlier prover moves -/
structure Ver (F X : Type) (n a b t : ℕ) where
  c : View F X n a b t → Ch F
  J : View F X n a b t → Fin t → F
  len : ∀ v, (c v).Len n a
  causal : ∀ s v v', Agree s v v' → (c v).r = (c v').r ∧ (c v).zs.take s = (c v').zs.take s ∧
    (n < s → (c v).zl = (c v').zl) ∧ (n+1 < s → (c v).η = (c v').η) ∧
    (c v).es.take (s - (n+2)) = (c v').es.take (s - (n+2)) ∧
    (n+2+a < s → (c v).lam = (c v').lam) ∧ (n+3+a < s → J v = J v')

lemma take_le {l l' : List F} {i s : ℕ} (h : l.take s = l'.take s) (hi : i ≤ s) :
    l.take i = l'.take i := by
  have := congrArg (List.take i) h
  simpa [List.take_take, hi] using this
lemma take_all {l l' : List F} {k s : ℕ} (h : l.take s = l'.take s) (h1 : l.length = k)
    (h2 : l'.length = k) (hi : k ≤ s) : l = l' := by
  rwa [List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at h

variable (Vf : Ver F X n a b t)
lemma contract (f m : W) {s : ℕ} {v v' : Vw} (h : Agree s v v') :
    Agree (s+1) (K.hon deg (Vf.c v) (Vf.J v) f m) (K.hon deg (Vf.c v') (Vf.J v') f m) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, _⟩ := Vf.causal s v v' h
  obtain ⟨_, l2, l3⟩ := Vf.len v
  obtain ⟨_, l2', l3'⟩ := Vf.len v'
  have hz := take_all h2 l2 l2'
  have he := take_all h5 l3 l3'
  refine ⟨fun i hi hs => ?_, fun hs => ?_, fun hs => ?_, fun i hi hs => ?_, fun hs => ?_,
    fun hs => ?_⟩ <;> simp only [Circ.hon, Circ.Om, Circ.H]
  · rw [h1, hraw_causal i _ _ _ _ _ _ (l2.trans l2'.symm) (take_le h2 (by omega))]
  · rw [hz (by omega)]
  · rw [hz (by omega), h3 (by omega)]; exact ⟨rfl, rfl⟩
  · rw [h1, hz (by omega), h3 (by omega), h4 (by omega),
      raw_causal f i _ _ _ _ _ _ (l3.trans l3'.symm) (take_le h5 (by omega))]
  · rw [h1, hz (by omega), h3 (by omega), h4 (by omega), he (by omega)]
  · rw [h6 (by omega)]

lemma agree_end (f m : W) {v v' : Vw} (h : Agree (n+4+a) v v') :
    K.hon deg (Vf.c v) (Vf.J v) f m = K.hon deg (Vf.c v') (Vf.J v') f m := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := Vf.causal _ v v' h
  have hz := take_all h2 (Vf.len v).2.1 (Vf.len v').2.1 (by omega)
  have he := take_all h5 (Vf.len v).2.2 (Vf.len v').2.2 (by omega)
  simp only [Circ.hon, Circ.Om]
  rw [h1, hz, he, h3 (by omega), h4 (by omega), h6 (by omega), h7 (by omega)]

/-- the interaction of the honest prover with Vf has exactly one outcome -/
theorem run_unique (f m : W) : ∃! v : Vw, K.hon deg (Vf.c v) (Vf.J v) f m = v := by
  set Φ : Vw → Vw := fun v => K.hon deg (Vf.c v) (Vf.J v) f m with hΦ
  have h1 : ∀ s v v', Agree s (Φ^[s] v) (Φ^[s] v') := by
    intro s v v'
    induction s with
    | zero => simp [Agree]
    | succ s ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
                   exact contract K deg Vf f m ih
  have h2 : ∀ v v', Φ^[n+4+a+1] v = Φ^[n+4+a+1] v' := by
    intro v v'
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact agree_end K deg Vf f m (h1 _ v v')
  let v0 : Vw := ⟨⟨0, 0, 0, 0, 0, 0⟩, 0, 0, 0⟩
  refine ⟨Φ^[n+4+a+1] v0, ?_, fun v hv => ?_⟩
  · exact ((Function.iterate_succ_apply' Φ _ v0).symm.trans
      (Function.iterate_succ_apply Φ _ v0)).trans (h2 _ _)
  · exact (Function.iterate_fixed (f := Φ) hv _).symm.trans (h2 _ _)

def run (f m : W) : Vw := (run_unique K deg Vf f m).choose

lemma run_eq (f m : W) (v : Vw) : run K deg Vf f m = v ↔ K.hon deg (Vf.c v) (Vf.J v) f m = v :=
  have := (run_unique K deg Vf f m).choose_spec
  ⟨fun e => e ▸ this.1, fun e => (this.2 v e).symm⟩
lemma run_iff (f m : W) (v : Vw) :
    run K deg Vf f m = v ↔ Norm v ∧ K.Prod deg (Vf.c v) (Vf.J v) v f m := by
  rw [← hon_iff, run_eq]

/-- Zero knowledge, adaptive: at every view whose challenges are good, the number of coin pairs giving
that view is the same for every valid c0: |F|^(b-t) on normal accepting views, 0 otherwise. -/
theorem zk_adaptive {k : ℕ} (hdeg : ∀ i, deg (.top i) = k + i.val) (htb : t ≤ b) (v : Vw)
    (g0 : (Vf.c v).zl ≠ 0) (g1 : (Vf.c v).zl ≠ 1) (hJ : Function.Injective (Vf.J v))
    (hJ0 : ∀ j, Vf.J v j ≠ 0) {c0 : W} (hv : K.Valid c0) :
    Nat.card {p : W × W // (∃ g, Coin g ∧ p.1 = c0 + g) ∧ run K deg Vf p.1 p.2 = v}
      = if Norm v ∧ K.Accept deg (Vf.c v) (Vf.J v) v then Fintype.card F ^ (b - t) else 0 := by
  simp only [run_iff]
  by_cases hn : Norm v
  · simp only [hn, true_and]
    exact pzk K deg hdeg (Vf.len v) g0 g1 htb hJ hJ0 hv v
  · simp [hn]

/-- What the verifier sees. If zl is 0 or 1 the prover stops, having sent only the zerocheck messages. -/
def seen (v : Vw) : Vw :=
  if (Vf.c v).zl ≠ 0 ∧ (Vf.c v).zl ≠ 1 then v else ⟨⟨v.μ.g, v.μ.g4, 0, 0, 0, 0⟩, 0, 0, 0⟩

/-- the verifier that sends z0 where Vf would send 0 or 1 -/
def Ver.mend (z0 : F) : Ver F X n a b t where
  c v := { Vf.c v with zl := if (Vf.c v).zl ≠ 0 ∧ (Vf.c v).zl ≠ 1 then (Vf.c v).zl else z0 }
  J := Vf.J
  len := Vf.len
  causal s v v' h := by
    obtain ⟨h1, h2, h3, h4⟩ := Vf.causal s v v' h
    exact ⟨h1, h2, fun hs => by simp only [h3 hs], h4⟩

lemma seen_mend (z0 : F) (f m : W) :
    seen Vf (run K deg (Vf.mend z0) f m) = seen Vf (run K deg Vf f m) := by
  set v := run K deg Vf f m with hv
  set v' := run K deg (Vf.mend z0) f m with hv'
  have e := (run_eq K deg Vf f m v).1 rfl
  have e' := (run_eq K deg (Vf.mend z0) f m v').1 rfl
  have ag : ∀ s ≤ n + 1, Agree s v v' := by
    intro s hs
    induction s with
    | zero => simp [Agree]
    | succ s ih =>
      have := contract K deg Vf f m (ih (by omega))
      rw [e] at this
      refine ⟨fun i hi h => (this.1 i hi h).trans ?_, fun h => (this.2.1 h).trans ?_, fun h => by omega,
        fun i _ h => by omega, fun h => by omega, fun h => by omega⟩
      · conv_rhs => rw [← e']
        rfl
      · conv_rhs => rw [← e']
        rfl
  have a1 := ag _ le_rfl
  have hz := (Vf.causal _ v v' a1).2.2.1 (by omega)
  by_cases hg : (Vf.c v).zl ≠ 0 ∧ (Vf.c v).zl ≠ 1
  · have : (Vf.mend z0).c v = Vf.c v := by simp only [Ver.mend, if_pos hg]
    rw [hv', (run_eq K deg (Vf.mend z0) f m v).2 (by rw [this]; exact e)]
  · have g : v'.μ.g = v.μ.g := funext fun s => by
      by_cases hs : s < n
      · exact (a1.1 s hs (by omega)).symm
      · rw [← e, ← e']; simp only [Circ.hon, if_neg hs]
    simp only [seen, ← hz, if_neg hg, g, a1.2.1 (by omega)]

/-- Lemmas 3 and 4 at all challenges. Against any verifier that opens t ≤ b nonzero points, repeated or not,
each view comes from as many coin pairs under one valid word as under another. -/
theorem wi_all {k : ℕ} (hdeg : ∀ i, deg (.top i) = k + i.val) (htb : t ≤ b) (hJ0 : ∀ v j, Vf.J v j ≠ 0)
    (hF : 2 < Fintype.card F) {c0 c1 : W} (h0 : K.Valid c0) (h1 : K.Valid c1) (w : Vw) :
    Nat.card {p : W × W // (∃ g, Coin g ∧ p.1 = c0 + g) ∧ seen Vf (run K deg Vf p.1 p.2) = w}
      = Nat.card {p : W × W // (∃ g, Coin g ∧ p.1 = c1 + g) ∧ seen Vf (run K deg Vf p.1 p.2) = w} := by
  obtain ⟨z0, z1⟩ : ∃ z : F, z ≠ 0 ∧ z ≠ 1 := by
    by_contra h
    push Not at h
    have : (univ : Finset F) ⊆ {0, 1} := fun x _ => by by_cases hx : x = 0 <;> simp [hx, h x]
    have := (card_le_card this).trans card_le_two
    rw [card_univ] at this; omega
  have good : ∀ v, ((Vf.mend z0).c v).zl ≠ 0 ∧ ((Vf.mend z0).c v).zl ≠ 1 := fun v => by
    simp only [Ver.mend]; split_ifs with h; exacts [h, z1]
  have fib : ∀ v : Vw,
      Nat.card {p : W × W // (∃ g, Coin g ∧ p.1 = c0 + g) ∧ run K deg (Vf.mend z0) p.1 p.2 = v}
      = Nat.card {p : W × W // (∃ g, Coin g ∧ p.1 = c1 + g) ∧ run K deg (Vf.mend z0) p.1 p.2 = v} := fun v => by
    simp only [run_iff]
    by_cases hn : Norm v
    · simp only [hn, true_and]
      exact pwi K deg hdeg ((Vf.mend z0).len v) (good v).1 (good v).2 htb (hJ0 v) h0 h1 v
    · simp [hn]
  let R : (c : W) → {p : W × W // ∃ g, Coin g ∧ p.1 = c + g} → Vw := fun c p =>
    run K deg (Vf.mend z0) p.1.1 p.1.2
  have eqv : ∀ v, Nonempty ({p // R c0 p = v} ≃ {p // R c1 p = v}) := fun v => Finite.card_eq.1 (by
    rw [Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter _ fun p : W × W =>
        run K deg (Vf.mend z0) p.1 p.2 = v),
      Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter _ fun p : W × W =>
        run K deg (Vf.mend z0) p.1 p.2 = v)]
    exact fib v)
  let e := Equiv.ofFiberEquiv fun v => (eqv v).some
  have he : ∀ p, R c1 (e p) = R c0 p := Equiv.ofFiberEquiv_map _
  simp only [← seen_mend K deg Vf z0]
  rw [← Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter _ fun p : W × W =>
      seen Vf (run K deg (Vf.mend z0) p.1 p.2) = w),
    ← Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter _ fun p : W × W =>
      seen Vf (run K deg (Vf.mend z0) p.1 p.2) = w)]
  exact Nat.card_congr (e.subtypeEquiv fun p => by
    change seen Vf (R c0 p) = w ↔ seen Vf (R c1 (e p)) = w
    rw [he])

/-- At good challenges the verifier sees a whole accepting view. -/
theorem seen_accepts {f : W} (m : W) (hf : K.Valid f) (v : Vw) (hv : v = run K deg Vf f m)
    (g : (Vf.c v).zl ≠ 0 ∧ (Vf.c v).zl ≠ 1) : seen Vf v = v ∧ K.Accept deg (Vf.c v) (Vf.J v) v :=
  ⟨if_pos g, complete K deg (Vf.len v) hf ((run_iff K deg Vf f m v).1 hv.symm).2⟩

/-- Why the prover stops: at zl = 0 or 1 the next message is an unmasked value of the gate table. -/
theorem bad_challenge_leaks (c : Ch F) (J : Fin t → F) (f m : W) (h : c.zl = 0 ∨ c.zl = 1) :
    (K.hon deg c J f m).μ.A = ez c.zs c.zl (K.tab 0 (wires f)) := by
  rcases h with h | h <;> simp [Circ.hon, Circ.aa, h, CharTwo.add_self_eq_zero]
end
end WardenIop
#print axioms WardenIop.run_unique
#print axioms WardenIop.zk_adaptive
#print axioms WardenIop.wi_all
#print axioms WardenIop.seen_accepts
#print axioms WardenIop.bad_challenge_leaks
