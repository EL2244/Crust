import Verifier.ProofLayers.LastLayerRounds
/-! The final stage after its commitment follows Back.tree and Back.treeS. -/
open Polynomial Finset Module
set_option linter.deprecated false
namespace TerminalVerifier
open SampledLists SampledLists.Pt SampledLists.BuiltInstances SampledLists.TerminalLayers Fold PinProtocolCounts PinRoundKnowledge FieldLiftQuotients
open UniformProbability (Pr Pr_mono Pr_false)
variable {B : Lg'}
theorem rdp_d (n L) : Mute B (rdp n L) fun _ => True := (getS_d n L).bind fun _ _ => Mute.pure trivial
theorem zrows_d (f k n pt y) : Does B (zrows f k n pt y) fun l b => l = [.abs b] ∧ ztest f k n pt y b = true :=
  (rdp_d _ _).bind fun _ _ => Mute.need.bind fun _ a _ _ _ _ r => by
    obtain ⟨_, _, _, rfl, rfl, u⟩ := (absorb_d _).step r; obtain ⟨rfl, rfl, rfl⟩ := u.pure; exact ⟨rfl, rfl, a⟩
theorem hrow_d (E v) : Does B (hrow E v) fun l h => ∃ b, l = [.abs b] ∧ (E.k / E.D).fold (fun j _ s => s + E.evK h (E.zt j)) 0 = v ∧ h = unpS b (2 * E.k - 1) E.f.L :=
  (rdp_d _ _).bind fun _ _ => (rdp_d _ _).bind fun _ _ => Mute.need.bind fun _ a _ _ _ _ r => by
    obtain ⟨_, _, _, rfl, rfl, u⟩ := (absorb_d _).step r
    obtain ⟨rfl, rfl, rfl⟩ := u.pure
    exact ⟨rfl, _, rfl, of_decide_eq_true a, rfl⟩
theorem snd {I} {H : I → Prop} {c : Ch} (n) (B : Lg' × D4) (i l b c') (x : H i) (r : Run B.1 (send n) (c.at B) l b c') :
    c' = c.at B ∧ ∃ m, (l = [.abs m] ∨ m = .empty ∧ l = []) ∧ H i ∧ b = m := (send_d _ _ _ _ _ r).imp_right fun u => ⟨b, .inl u.1, x, rfl⟩
theorem zeta_ok {E : Ext} [Fact (E.ok = true)] : ∀ n x, ∀ z ∈ (zeta E n x).1, E.K.i z ∈ Xi E.f.K E.K.K E.D
  | 0, _, _, e => nomatch e
  | n + 1, x, z, e => by
    change z ∈ ((if E.deg (E.K.rnd x).1 then pure (some (E.K.rnd x).1) else zeta E n : X _) (E.K.rnd x).2).1 at e
    split at e
    · cases e; exact (Ext.deg_iff (GF.wf_coin _)).1 ‹_›
    · exact zeta_ok n _ z e
section
variable (E : Ext) [Fact (E.ok = true)] (fo : Forest) (q : ℕ)
/-- the point of leaf i; ζ and the positions of a draw -/
noncomputable def xs (i : Fin fo.n) : E.f.K := E.f.i i.1.toUInt32
noncomputable def dZ (y : Co) : Option (Xi E.f.K E.K.K E.D) := (zeta E 64 y.xof).1.pmap (fun z h => ⟨E.K.i z, h⟩) (zeta_ok _ _)
open Classical in
noncomputable def dQ (y : Co) : Option (powersetCard q (univ.image (xs E fo))) := let S := (X.draw fo.n q y.xof).1.toList.toFinset.image fun n => E.f.i n.toUInt32
  if h : S ∈ powersetCard q (univ.image (xs E fo)) then some ⟨S, h⟩ else none
/-- coins of the back end are uniform -/
structure Bal : Prop where
  s : ∀ a b, a * b ≤ 2 ^ 22 → ∀ p, Pr (fun y : Co => p fun (i : Fin a) (j : Fin b) => E.f.i ((E.f.tab a b y.xof)[i.1]!)[j.1]!) ≤ Pr p
  z : ∀ p, Pr (fun y => ∃ c, dZ E y = some c ∧ p c) ≤ Pr p
  q : ∀ p, Pr (fun y => ∃ c, dQ E fo q y = some c ∧ p c) ≤ Pr p
variable (t m : ℕ) {b : ℕ} (hb : 1 ≤ b) (ζ : E.K.K)
abbrev AA := ((Unit → K0 E.f t m) × Rt (E.ts b hb).T ζ) × Unit
noncomputable def bU : Basis (Fin t) E.f.K (Unit → K0 E.f t m) := (b0K E.f t m).map (LinearEquiv.funUnique Unit _ _).symm
noncomputable def bA : Basis (Fin t ⊕ Fin E.D × Fin b) E.f.K (AA E t m hb ζ) := ((bU E t m).prod (E.bK.smulTower
  ((AdjoinRoot.powerBasis' ((E.ts b hb).hT.mon' ζ)).basis.reindex (finCongr ((E.ts b hb).hT.deg' ζ))))).map LinearEquiv.prodUnique.symm
noncomputable def gam (n : ℕ) : (Fin n → Fin (t + b * E.D) → E.f.K) ≃ (AA E t m hb ζ →ₗ[E.f.K] (Fin n → E.f.K)) := (Equiv.piComm _).trans
  ((Equiv.arrowCongr (((Equiv.refl _).sumCongr ((Equiv.prodComm ..).trans finProdFinEquiv)).trans finSumFinEquiv).symm (.refl _)).trans ((bA E t m hb ζ).constr E.f.K).toEquiv)
variable {E t m ζ}
theorem kv_bU (a) : (fun _ => kv E.f t m a) = ∑ j : Fin t, E.f.i a[j.1]! • bU E t m j := funext fun _ => by simp [bU, kv, b0K_eq, Finset.sum_range]
theorem gam_ev {n} (g : Array Poly) (Q0 Q1 : Poly) (h : Fin n) : gam E t m hb ζ n (fun h j => E.f.i (g[h.1]!)[j.1]!) ((fun _ => kv E.f t m Q0, E.rv b ζ Q1), ()) h =
    E.f.i (E.f.dot g[h.1]! 0 Q0 0 t ^^^ E.f.dot g[h.1]! t Q1 0 (b * E.D)) := by
  have : (((fun _ => kv E.f t m Q0, E.rv b ζ Q1), ()) : AA E t m hb ζ) =
      ∑ s, Sum.elim (fun j => E.f.i Q0[j.1]!) (fun p => E.f.i Q1[p.1.1 + E.D * p.2.1]!) s • bA E t m hb ζ s := by
    refine Prod.ext (Prod.ext ?_ ?_) rfl <;> simp only [Prod.fst_sum, Prod.snd_sum, Fintype.sum_sum_type, bA, Prod.fst_add, Prod.snd_add]
    · simp [kv_bU]
    · rw [Fintype.sum_prod_type_right]
      simp [Ext.rv, Ext.i_el, Finset.sum_range, sum_smul, Ext.bK_eq, mul_comm, add_comm]; rfl
  rw [this, map_sum, Fintype.sum_sum_type, Sm.i_add, Sm.i_dot, Sm.i_dot, Finset.sum_range, Finset.sum_range, ← ((Equiv.prodComm ..).trans finProdFinEquiv).sum_comp]
  simp [gam, mul_comm, Equiv.piComm, Function.swap]
theorem ztest_ok {f : Sm} [Fact (f.ok = true)] {k n pt y b} (h : ztest f k n pt y b = true) {u} (e : u < pt.size) (j : Fin n) :
    ∑ a : Fin k, f.i pt[u]! ^ a.1 * f.i (unpS b (n * k) f.L)[j * k + a]! = f.i (y j u) := by
  simp only [ztest, nall, decide_eq_true_eq] at h
  rw [← h u e j j.2, Sm.i_dot, Finset.sum_range]
  exact sum_congr rfl fun a _ => by rw [Nat.zero_add, Sm.i_pows _ a.2]
end
abbrev Gd (e0 ε : ℚ) (thr : ℕ) : Prop := ε * (if thr = 0 then 2 ^ 64 else thr : ℕ) / 2 ^ 64 ≤ e0
variable {e0 εζ εg εQ : ℚ} {c : Ch} {E : Ext} [Fact (E.ok = true)] {C : Circ} {fs : GF} {fo : Forest} {p : LP} {r : ℕ} (hb : 1 ≤ p.i "k2")
  [Fact (Irreducible (m0 E.f (p.i "t") (tapN (0 :: p.v "m0").toArray)))] {St : Type} (mid : St → Pt (Out (Fin r × Fin (p.i "k2") × Fin (E.k / E.D)) E.K.K))
local notation "K0'" => K0 E.f (p.i "t") (tapN (List.toArray (0 :: p.v "m0")))
local notation "κ" => p.i "k2" * E.k - 1
open Classical in
variable (fo) in
noncomputable abbrev bk (η) := back K0' (K0' × (Fin r → K0')) (E.ts _ hb) 0 (fun Q : powersetCard (p.i "q") (univ.image (xs E fo)) => Q.1) mid η κ
variable (E fo p r) in
/-- opened columns are those of the table -/
def Opd (T : ℕ → Option (ℕ × Poly)) (i : Array ℕ × Array Poly) : Prop := i.1.toList.Nodup ∧ ∀ u < i.1.size, i.1[u]! < fo.n ∧ ∃ j : Fin fo.n, T j = some (i.1[u]!, i.2[u]!)
variable (E fo r) in
noncomputable def vs (T : ℕ → Option (ℕ × Poly)) (i : Fin fo.n) (j : Fin r) : E.f.K := E.f.i ((T i).getD (0, #[])).2[j.1]!
variable (E fo) in
noncomputable def xt (T : ℕ → Option (ℕ × Poly)) (i : Fin fo.n) : E.f.K := E.f.i ((T i).getD (0, #[])).1.toUInt32
theorem zq {I T} {H : I → Prop} {g : I → _} {k n q thr gx tn s s'} {pt : I → _} {y : I → _} {o : I → ByteArray → FO} (z4 : fo.n ≤ 2 ^ E.f.L) (h0 : ∀ i, H i → Opd fo T (g i)) (B : Lg' × D4) (i l b c') (x : H i)
    (r : Run B.1 (zrows E.f k n (pt i) (y i) >>= fun z => query s fo q thr gx tn >>= fun u => need (u.1 = (g i).1) s' >>= fun _ => pure (o i z)) (c.at B) l b c') : ∃ m z l', One m z l l' ∧ pass thr z ∧
      dQ E fo q z.co ≠ none ∧ (H i ∧ ztest E.f k n (pt i) (y i) m = true ∧ (X.draw fo.n q z.co.xof).1 = (g i).1) ∧ Run B.1 (pure (o i m)) (c.at B) l' b c' := by
  obtain ⟨_, _, m, rfl, ⟨rfl, u⟩, r1⟩ := (zrows_d _ _ _ _ _).step r
  obtain ⟨_, _, _, rfl, ⟨y, rfl, v, rfl, w⟩, r2⟩ := (query_d _ _ _ _ _ _).step r1
  obtain ⟨a, r3⟩ := r2.need
  have a := of_decide_eq_true a
  obtain ⟨d, o⟩ := h0 _ x
  refine ⟨m, y, _, .inl rfl, .inr v, ?_, And.intro x (And.intro u a), r3⟩
  have k : ∀ n ∈ (g i).1.toList.toFinset, n < fo.n := fun n e => by
    obtain ⟨u, l, rfl⟩ := Array.getElem_of_mem (Array.mem_toList_iff.1 (List.mem_toFinset.1 e))
    simpa [l] using (o u l).1
  rw [dQ, a, dif_pos (mem_powersetCard.2 ⟨image_subset_iff.2 fun n e => mem_image.2 ⟨⟨n, k n e⟩, mem_univ _, rfl⟩, by
    rw [card_image_of_injOn (Sm.pt_inj.mono fun n e => (k n e).trans_le z4), List.toFinset_card_of_nodup d, ← w, a]; rfl⟩)]
  nofun
open Classical in
theorem ref_q {I Mz : Type} {T} {Gl : FO → Prop} {H : I → Prop} {g : I → _} {k n q thr gx tn s s'} {pt : I → _} {y : I → _} {o : I → ByteArray → FO} {fin : Fintype (powersetCard q (univ.image (xs E fo)))}
    {Lf : Mz → _ → Prop} (e : ByteArray → Mz) (z4 : fo.n ≤ 2 ^ E.f.L) (a : Gd e0 εQ thr)
    (b : ∀ p, Pr (fun y => ∃ c, dQ E fo q y = some c ∧ p c) ≤ @Pr _ fin p) (h0 : ∀ i, H i → Opd fo T (g i)) (h : ∀ m z Q, dQ E fo q z = some Q →
      ∀ i, H i ∧ ztest E.f k n (pt i) (y i) m = true ∧ (X.draw fo.n q z.xof).1 = (g i).1 → Lf (e m) Q → Gl (o i m)) :
    Ref e0 c H (fun i => zrows E.f k n (pt i) (y i) >>= fun z => query s fo q thr gx tn >>= fun u => need (u.1 = (g i).1) s' >>= fun _ => pure (o i z))
      (.round εQ Mz _ fin fun z Q => .ret (Lf z Q)) fun _ b a => a → Gl b :=
  .round thr e (fun _ => dQ E fo q) _ (fun m _ i => pure (o i m)) a (fun _ => b) (zq (pt := pt) (y := y) z4 h0) fun m z Q u => .ret (h m z Q u)
section
variable (fo r) (T : ℕ → Option (ℕ × Poly)) (o : FO) (hz : E.K.i o.ze ∈ Xi E.f.K E.K.K E.D)
noncomputable abbrev wt' (us : Array F) (x : Fin r × Fin (p.i "k2") × Fin (E.k / E.D)) := E.K.i (us.getD ((x.1 * p.i "k2" + x.2.1) * (E.k / E.D) + x.2.2) 0)
/-- the quotients of every slot of the table under the run's pin, y0, weights, h, ζ, y' -/
noncomputable def Wo := let B := bk (r := r) fo hb (fun _ : Unit => .ret (True, 0, 0)) 1
  Wk (xt E fo T) (vs E fo r T) (fun _ : Unit => (kv E.f _ _ o.w[0]! : K0')) (fun _ j => kv E.f _ _ o.w[j.1 + 1]!) (fun _ => kv E.f _ _ (unpS o.b (p.i "t") E.f.L))
    (B.θ ⟨_, hz⟩) (B.ψ (True, wt' r o.us, 0) (E.f.pl o.h) ⟨_, hz⟩) (E.rv _ _ o.y1) (0 : _ →ₗ[E.f.K] Unit)
/-- slots that are present and pass the run's row tests -/
def okP (j : Fin fo.n) : Prop := T j ≠ none ∧ Chk (xt E fo T) (Wo fo r hb T o hz) (gam E _ _ hb _ 2 fun h j => E.f.i (o.g[h.1]!)[j.1]!)
  ((fun (a : Fin κ) (h : Fin 2) => E.f.i (unpS o.z (2 * κ) E.f.L)[h * κ + a]!) + 0) j
def okS (j : Fin fo.n) : Prop := T j ≠ none ∧ Chk (xt E fo T) (fun s => (Wo fo r hb T o hz s).1.1) ((bU E _ _).constr (M' := E.f.K) E.f.K fun j => E.f.i (o.g1[0]!)[j.1]!)
  (fun a : Fin κ => E.f.i (unpS o.b1 (1 * κ) E.f.L)[0 * κ + a]!) j ∧ Chk (xt E fo T) (Wo fo r hb T o hz)
  (LinearEquiv.congrRight (.funUnique (Fin 1) _ _) (gam E _ _ hb _ 1 fun h j => E.f.i (o.g[h.1]!)[j.1]!)) ((fun a : Fin κ => E.f.i (unpS o.z (1 * κ) E.f.L)[0 * κ + a]!) + 0) j
end
variable (e0 εζ εg εQ c C fs fo) in
structure Ctx (st : St) : Prop where
  pos : 0 ≤ e0
  bal : Bal E fo (p.i "q")
  sz : E.k = E.D * (E.k / E.D) ∧ 0 < E.k ∧ 0 < p.i "t" ∧ fo.n ≤ 2 ^ E.f.L ∧ (r + 2) * (p.i "t" + p.i "k2" * E.D) ≤ 2 ^ 22
  z : Gd e0 εζ (thrF (c.par.g.i "lam") E.K.s (2 * E.k - 2 + p.i "sig0"))
  g : Gd e0 εg (p.i "thrgam")
  q : Gd e0 εQ (p.i "thrq")
  mid : Ref e0 c (fun _ : Unit => True) (fun _ => middle C fs E.K (p.v "ra")) (mid st) fun _ u s => s.1 ∧ E.K.i u.2.2.c = s.2.2 ∧
    ∀ x, E.K.i (u.2.1.getD ((x.1 * p.i "k2" + x.2.1) * (E.k / E.D) + x.2.2) 0) = s.2.1 x
variable {hb mid} {st : St} (X : Ctx e0 εζ εg εQ c C fs fo mid st) {T : ℕ → Option (ℕ × Poly)} {Gl : FO → Prop}
include X
theorem tail_ref {η n} (hn : n ≤ 2) {H} {Q0 : Array ℕ × Array Poly → ℕ → Poly} {ξ φ y0 o} {Cn : Xi E.f.K E.K.K E.D → Type} {fin : ∀ ζ, Fintype (Cn ζ)} {Mz : Type}
    {Lf : _ → _ → ∀ ζ, Rt (E.ts _ hb).T ζ.1 → Cn ζ → Mz → _ → Prop} (dC : ∀ ζ, (AA E (p.i "t") (tapN (0 :: p.v "m0").toArray) hb ζ.1 →ₗ[E.f.K] (Fin n → E.f.K)) ≃ Cn ζ)
    (dM : (Fin κ → Fin n → E.f.K) → Mz) (h0 : ∀ i, H i → Opd fo T i ∧ ∀ u < i.1.size, kv E.f _ _ (Q0 i u) = quo ξ φ y0 (E.f.i i.1[u]!.toUInt32) fun j => E.f.i (i.2[u]!)[j.1]!)
    (hL : ∀ i, H i → ∀ s1 s2 us h0 ze hz y1 (g : Array Poly) b Q, let s := (s1, wt' r us, s2); let h := E.f.pl h0; let ζ : Xi E.f.K E.K.K E.D := ⟨E.K.i ze, hz⟩; let y' := E.rv _ _ y1
      let γ := gam E _ _ hb _ n fun h j => E.f.i (g[h.1]!)[j.1]!; let z := fun (a : Fin κ) (h : Fin n) => E.f.i (unpS b (n * κ) E.f.L)[h * κ + a]!; (bk fo hb mid η).ck1 st s h → (bk fo hb mid η).ck2 s h ζ y' → (∀ x ∈ (bk fo hb mid η).pos Q, ∃ u < i.1.size, ∃ j : Fin fo.n,
      T j = some (i.1[u]!, i.2[u]!) ∧ xt E fo T j = x ∧ Chk (xt E fo T) (Wk (xt E fo T) (vs E fo r T) (fun _ => ξ) (fun _ => φ) (fun _ => y0) ((bk fo hb mid η).θ ζ) ((bk fo hb mid η).ψ s h ζ) y' 0) γ z j) →
      Lf s h ζ y' (dC ζ γ) (dM z) Q → Gl (o us h0 ze y1 g b)) :
    Ref e0 c H (fun i => finTail C E fs fo p r n i.1 i.2 (Q0 i) o) ((mid st).bind fun s => .round εζ _ _ inferInstance fun h ζ => .round εg _ (Cn ζ) (fin ζ) fun y' γ =>
      .round εQ Mz _ inferInstance fun z Q => .ret (Lf s h ζ y' γ z Q)) fun _ b a => a → Gl b := by
  obtain ⟨z1, z2, z3, z4, z5⟩ := X.sz
  refine .bind (X.mid.mono fun _ _ _ _ _ _ r => ⟨(), trivial, r, fun _ => id⟩) fun s => .chalF' (fun b => E.f.pl (unpS b (2 * E.k - 1) E.f.L)) (fun _ => dZ E) _ _ (fun _ _ => X.z)
    (fun _ => X.bal.z) (fun _ _ _ _ _ x r => (hrow_d _ _ _ _ _ _ r).imp_right (.imp fun _ u => ⟨.inl u.1, And.intro x (u.2.2 ▸ u.2.1), u.2.2⟩)) (fun m y e _ _ _ _ _ r => ?_) fun m y ζ e => ?_
  · rw [Option.pmap_eq_none_iff.1 e] at r; exact r.throw
  obtain ⟨ze, hz, e1, rfl⟩ := Option.pmap_eq_some_iff.1 e
  simp only [e1]
  refine .chal (fun b => E.rv _ _ (unpS b (p.i "k2" * E.D - E.D) E.f.L ++ E.coords (E.evK (unpS m (2 * E.k - 1) E.f.L) ze))) (fun y => dC _ (gam E _ _ hb _ n fun h j => E.f.i ((E.f.tab n _ y.xof)[h.1]!)[j.1]!)) _ _ X.g
    (fun P => (X.bal.s _ _ (by nlinarith) fun g => P (dC _ (gam E _ _ hb _ n g))).trans (Pr_equiv ((gam E _ _ hb _ n).trans (dC _)) P).le)
    (snd _) fun b y => ?_
  refine .need ?_
  refine ref_q (T := T) (g := Prod.fst) (fun b => dM fun a h => E.f.i (unpS b (n * κ) E.f.L)[h * κ + a]!) z4 X.q X.bal.q (fun i x => (h0 _ x.1.1.1).1) fun m' y' Q e i x => ?_
  · obtain ⟨⟨⟨⟨x, s1, s2, s3⟩, x1⟩, x2⟩, x3, x4⟩ := x
    obtain ⟨⟨-, o⟩, q⟩ := h0 _ x
    obtain ⟨t1, t2, t3⟩ := s; obtain rfl : wt' r _ = t2 := funext s3
    refine hL _ x _ _ _ _ _ _ _ _ _ _ ⟨s1, (Sm.pl_deg _).trans ?_, ?_⟩ ((Ext.co_rv _ _).trans ?_) fun w k => ?_
    · change (Array.ofFn _).size - 1 ≤ 2 * (E.D * Fintype.card (Fin _) - 1) + 0
      rw [Array.size_ofFn, Fintype.card_fin]; omega
    · rw [← s2, ← x1, fold_sum E.K.i _ _ _ _ fun j _ r => GF.i_add r (E.evK _ (E.zt j)), GF.i_zero, zero_add, Finset.sum_range]
      exact sum_congr rfl fun j _ => (Ext.i_evK _ _).symm
    · rw [← Ext.i_evK, ← Ext.i_coords (E.evK _ _), Ext.i_el]
      refine sum_congr rfl fun d _ => ?_
      rw [Nat.sub_one_mul]; simp [unpS, getElem!_def, Array.getElem?_append]
    rw [dQ, x4] at e
    split at e <;> cases e
    obtain ⟨_, k', rfl⟩ := mem_image.1 k
    obtain ⟨u, l, rfl⟩ := Array.getElem_of_mem (Array.mem_toList_iff.1 (List.mem_toFinset.1 k'))
    obtain ⟨j0, o⟩ := (o u l).2
    have xj : xt E fo T j0 = E.f.i i.1.1[u]!.toUInt32 := by rw [xt, o]; rfl
    refine ⟨u, l, j0, o, by simp [xj, l], funext fun h => ?_⟩
    have x2 := nall.1 x2 u l
    have x3 := ztest_ok x3 (by simpa using l) h
    rw [pmap_get _ l] at x2 x3
    rw [← gam_ev hb, q u l, Ext.q1_ok hb hz x2, map_get _ _ l] at x3
    refine (by simp [xj] : _ = _).trans (x3.trans ?_)
    simp only [Wk, xj, show vs E fo r T j0 = fun j => E.f.i (i.1.2[u]!)[j.1]! from funext fun j => by rw [vs, o]; rfl]
    refine congrArg (fun ψ => gam E _ _ hb _ n _ ((_, quo _ ψ _ _ _), ()) h) (funext fun j => ?_)
    rw [psi, map_get _ _ (by simp [pmap_eq]), pmap_get _ j.2, Ext.rv, Finset.sum_range, ← Equiv.sum_comp Fin.revPerm]
    refine sum_congr rfl fun a _ => congrArg₂ _ ?_ (.trans (by simp [Nat.sub_sub, add_comm]; rfl) (Ext.xs_eq (dual_exists _ (E.ts _ hb).hX).choose_spec.2 a).symm)
    rw [Ext.el_flat _ (by simp; omega), ofFn_get _ (Fin.is_lt _)]
    refine (fold_sum E.K.i _ _ _ _ fun j _ r => by rw [GF.i_add]).trans ?_
    rw [GF.i_zero, zero_add, Finset.sum_range]
    have w := (lift_ex (E.ts _ hb).hK (sep_of (E.ts _ hb).hz (E.ts _ hb).hi) fun d => wt' r i.2.2.1 (j, a, d)).choose_spec
    refine .trans ?_ (congrArg _ (Ext.lift_eq z1 z2 w.1 w.2).symm)
    rw [map_sum]
    refine sum_congr rfl fun d _ => ?_
    rw [pmap_get _ d.2, Ext.i_zmap, Fin.val_mk, show p.i "k2" - 1 - (Fin.revPerm a).1 = a by simp; omega]
set_option maxHeartbeats 2000000 in
/-- every run of finBody on columns of T ends in a leaf whose test holds -/
theorem fin_ref {a} {ε1 ε1' : ℚ} {cl} (g1 : Gd e0 ε1 (p.i "thrpin")) (g2 : p.i "sp" = 1 → Gd e0 ε1' (p.i "thrpin"))
    (hG : ∀ (acc : Prop) (o : FO) (hz : E.K.i o.ze ∈ Xi E.f.K E.K.K E.D) ok, ok = (if p.i "sp" = 1 then okS fo r hb T o hz else okP fo r hb T o hz) → acc →
      cl st acc (Good (xt E fo T) (vs E fo r T) κ a (Wo fo r hb T o hz) ok) → Gl o) :
    Ref e0 c (Opd fo T) (fun i => finBody C E fs fo p r i.1 i.2)
      (if p.i "sp" = 1 then (bk fo hb mid 1).treeS (Fin fo.n) (fun ω _ => ω.1) (fun ω _ => ω.2) (fun _ _ _ _ _ => 0) a ε1 ε1' εζ εg εQ cl
        else (bk fo hb mid 2).tree (Fin fo.n) (fun ω _ => ω.1) (fun ω _ => ω.2) a ε1 εζ εg εQ cl) fun _ b a => a → Gl b := by
  obtain ⟨-, -, z3, -, z5⟩ := X.sz
  have z6 : (r + 1) * p.i "t" ≤ 2 ^ 22 := (Nat.mul_le_mul (by omega) (by omega)).trans z5
  have e0' : Gd e0 0 0 := by simpa using X.pos
  have one : ∀ P : Unit → Prop, Pr (fun _ : Co => P ()) ≤ Pr P := fun P => (Pr_equiv (Equiv.punitProd Co) _).ge.trans (TerminalLayers.Pr_fst P)
  have pin : ∀ {k} {f : _ → Xof → M FO}, (∀ y : Co, Ref e0 c (Opd fo T) (fun i => f i y.xof) (k (st, xt E fo T, vs E fo r T, fun i : Fin fo.n => T i ≠ none)
      (kv E.f _ _ (E.f.tab (r + 1) (p.i "t") y.xof)[0]!, fun j : Fin r => kv E.f _ _ (E.f.tab (r + 1) (p.i "t") y.xof)[j.1 + 1]!)) fun _ b (a : Prop) => a → Gl b) →
      Ref e0 c (Opd fo T) (fun i => chal "pin" (p.i "thrpin") >>= f i) (.round ε1 _ (K0' × (Fin r → K0')) inferInstance k) fun _ b a => a → Gl b := fun {k f} h =>
    Ref.chal (q := fun _ => pure ()) (f := fun i _ => f i) (fun _ => _) _ (fun _ => Opd fo T) (fun _ _ => ()) g1 (fun P => by
      let e := (Equiv.piCongrRight fun _ : Fin (r + 1) => (b0K E.f (p.i "t") (tapN (0 :: p.v "m0").toArray)).equivFun.symm.toEquiv).trans (Fin.consEquiv fun _ => _).symm
      refine le_trans (le_of_eq (congrArg _ (funext fun y => congrArg P ?_))) ((X.bal.s _ _ z6 fun g => P (e g)).trans (Pr_equiv e P).le)
      simp [e, Fin.consEquiv, Fin.tail_def, kv, b0K_eq, Finset.sum_range]) (fun _ _ _ _ _ x r => ⟨r.pure.2.1, _, .inr ⟨rfl, r.pure.1⟩, x, rfl⟩) fun _ => h
  have q0' : ∀ {w0 w y} {i : Array ℕ × Array Poly}, let Q := pmap i.1.size fun u => q0 E.f (0 :: p.v "m0").toArray (p.i "t") w0 (comb E.f _ i.2[u]! w r y) (i.1.map (·.toUInt32))[u]!
      (i.1.size.all fun u _ => Q[u]!.2) = true → ∀ u < i.1.size, kv E.f _ _ Q[u]!.1 =
        quo (kv E.f _ _ w0) (fun j : Fin r => kv E.f _ _ (w j)) (kv E.f _ _ y) (E.f.i i.1[u]!.toUInt32) fun j => E.f.i (i.2[u]!)[j.1]! := fun h u l => by
    have h := nall.1 h u l
    rw [pmap_get _ l] at h ⊢
    rw [q0_ok z3 h, map_get _ _ l]
  unfold finBody
  split <;> rename_i sp <;> simp only [sp, ite_true, ite_false] <;> refine pin fun y => ?_
  · let e := (Equiv.funUnique (Fin 1) _).trans ((bU E (p.i "t") (tapN (0 :: p.v "m0").toArray)).constr (M' := E.f.K) E.f.K).toEquiv
    refine .chal (fun b _ => kv E.f _ _ (unpS b (p.i "t") E.f.L)) (fun y => e fun h j => E.f.i ((E.f.tab 1 _ y.xof)[h.1]!)[j.1]!) _ _ (g2 sp)
      (fun P => (X.bal.s _ _ (by nlinarith) fun g => P (e g)).trans (Pr_equiv e P).le) (snd _) fun b y1 => .need ?_
    refine .chal (fun b a => E.f.i (unpS b (1 * κ) E.f.L)[0 * κ + a]!) (fun _ => ()) _ (fun m _ => m) e0' one
      (fun _ _ _ _ _ x r => (zrows_d _ _ _ _ _ _ _ _ _ r).imp_right fun u => ⟨_, .inl u.1, And.intro x u.2, rfl⟩) fun b1 _ =>
      tail_ref X (η := 1) one_le_two (fun _ => (LinearEquiv.congrRight (.funUnique (Fin 1) _ _)).toEquiv) (fun z a => z a 0) (fun i x => ⟨x.1.1, q0' x.1.2⟩)
        fun i x _ _ us h ze hz y' g z Q k1 k2 k3 L => ?_
    refine hG _ ⟨_, b, _, b1, us, h, ze, y', g, z⟩ hz _ (if_pos sp).symm ?_ (by unfold okS Wo; exact L)
    refine ⟨k1, k2, fun w k => ?_⟩
    obtain ⟨u, l, j, a1, a2, a3⟩ := k3 w k
    refine ⟨j, a2, by simp [a1], ?_, by simpa [Chk] using congrFun a3 0⟩
    have x3 := ztest_ok x.2 (by simpa using l) 0
    have := q0' x.1.2 u l
    rw [map_get _ _ l] at x3
    rw [← show xt E fo T j = E.f.i i.1[u]!.toUInt32 by rw [xt, a1]; rfl] at x3 this
    refine x3.trans (.trans ?_ (congrArg _ (funext fun _ => this.trans (congrArg _ (funext fun j => by dsimp only [vs]; rw [a1]; rfl)))))
    simp [kv_bU, e, Sm.i_dot, Finset.sum_range, mul_comm]
  · refine .chal (fun b _ => kv E.f _ _ (unpS b (p.i "t") E.f.L)) (fun _ => ()) _ _ e0' one (snd _) fun b y1 => .need
      (tail_ref X (η := 2) le_rfl (fun _ => .refl _) id (fun i x => ⟨x.1, q0' x.2⟩) fun i x _ _ us h ze hz y' g z Q k1 k2 k3 L => ?_)
    refine hG _ ⟨_, b, _, _, us, h, ze, y', g, z⟩ hz _ (if_neg sp).symm ?_ (by unfold okP Wo; exact L)
    refine ⟨k1, k2, fun w k => ?_⟩
    obtain ⟨u, l, j, a1, a2, a3⟩ := k3 w k
    exact ⟨j, a2, by simp [a1], (congrArg (Chk _ _ _ · j) (add_zero _)).mpr a3⟩
end TerminalVerifier
#print axioms TerminalVerifier.fin_ref
