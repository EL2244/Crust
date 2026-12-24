import StatelessSigner.WordVerifier
import StatelessSigner.SchemeInterface
/-! The ledger's key and signer on words are those of the generic scheme. -/
open Finset BigOperators Classical
namespace HashSigs.WordVerifier
open TowerField Leaf CompiledCircuits ChainSigSet LedgerRules.ChainCircuits
attribute [local irreducible] kh ad sumOk
variable {c : Cf} {k : Dg} {h : Addr K → List (L K) → Dg} {z : ChainSigSet.Sec} {V : Addr K → Dg} {S : HashSigs.Sec → L K}
theorem node_V (hV : ∀ T, V T = h T (par.graph.msg V S T)) (adr leaf) (a : ℕ → ℕ → Addr K) (N n : ℕ)
    (hk : ∀ j β, par.kids (a (j + 1) β) = [.inl (a j (2 * β)), .inl (a j (2 * β + 1))])
    (h0 : ∀ b, List.length b = N → leaf b = V (a 0 (ofBits b)))
    (ha : ∀ j < n, ∀ b M, j + 1 + List.length b = N →
      h (a (j + 1) (ofBits b)) M = kh (kL c) k (flat (adr (j + 1) b :: M))) (j) :
    j ≤ n → ∀ b, j + List.length b = N → node c k adr leaf j b = V (a j (ofBits b)) := by
  induction j with
  | zero => intro _ b e; exact h0 b (by omega)
  | succ j ih =>
    intro hj b e
    rw [ChainSigSet.node, ih (by omega) _ (by simp; omega), ih (by omega) _ (by simp; omega), ← ha j hj b _ e, hV (a (j + 1) _)]
    simp only [Graph.msg, Par.graph, hk]; rfl
theorem auth_V {adr leaf} {a : ℕ → ℕ → Addr K} {N m x : ℕ}
    (hn : ∀ j ≤ m, ∀ b, j + List.length b = N → node c k adr leaf j b = V (a j (ofBits b))) (n) :
    ∀ j b, j + n ≤ m → m ≤ N → j + List.length b = N → ofBits b = x / 2 ^ j →
      auth c k adr leaf n j b = (List.range' j n).map fun j => lo (V (a j (Par.sib (x / 2 ^ j)))) := by
  induction n with
  | zero => intro j b _ _ _ _; cases b <;> rfl
  | succ n ih =>
    rintro j (_ | ⟨b, bs⟩) h1 h2 h3 h4
    · simp at h3; omega
    simp only [List.length_cons] at h3
    have e : ofBits bs = x / 2 ^ (j + 1) := by
      rw [pow_succ, ← Nat.div_div_eq_div_mul, ← h4, bits_cons]; have := b.toNat_le; omega
    rw [auth, List.range'_succ, List.map_cons, ih (j + 1) bs (by omega) h2 (by omega) e,
      hn j (by omega) _ (by simpa using h3), ← h4]
    congr 4
    cases b <;> simp [bits_cons, Par.sib, Nat.add_mod]
theorem grind_eq (p n) : ∀ t, grind p n t = ((List.range' t n).map n64).find? p := by
  induction n with
  | zero => intro; rfl
  | succ n ih => intro t; rw [grind, List.range'_succ, List.map_cons, List.find?_cons, ih]; cases p (n64 t) <;> rfl
structure Tab (c : Cf) (k : Dg) (h) (z : ChainSigSet.Sec) (V : Addr K → Dg) (S : HashSigs.Sec → L K) : Prop where
  hh : IsH c k h
  hV : ∀ T, V T = h T (par.graph.msg V S T)
  hw : ∀ l < 12, ∀ b, List.length b = par.cum (l + 1) →
    z.w l b = (List.range 64).map fun i => S (.start l (ofBits b) i)
  hf : ∀ ib, List.length ib = 64 → ∀ i < 23, ∀ b, List.length b = 8 → z.f ib i b = S (.fors (ofBits ib) i (ofBits b))
variable (t : Tab c k h z V S)
include t
theorem vals_eq {l bs} (h1 : l < 12) (h2 : List.length bs = par.cum (l + 1)) (p : ℕ → ℕ) (hp : ∀ i, p i ≤ 3) :
    vals c k z l bs p = (List.range 64).map fun i => par.graph.cell V S (par.xc l (ofBits bs) i (p i)) := by
  rw [vals, t.hw l h1 bs h2, zip_range]
  refine List.map_congr_left fun i hi => ?_
  have st := fun p h4 => (step_eq t.hh h1 h2 (List.mem_range.1 hi) (p := p) h4 _).trans
    (congrArg lo (t.hV (.chain l (ofBits bs) i p)).symm)
  have e2 := st 2 (by omega)
  have e1 := (congrArg _ e2).trans (st 1 (by omega))
  have e0 := (congrArg _ e1).trans (st 0 (by omega))
  have := hp i
  rcases (by omega : p i = 0 ∨ p i = 1 ∨ p i = 2 ∨ p i = 3) with e | e | e | e <;> simp only [e]
  exacts [e0, e1, e2, rfl]
theorem nodeW {l} (h1 : l < 12) : ∀ j ≤ par.hs l, ∀ b, j + List.length b = par.cum (l + 1) →
    node c k (adW c l) (leafW c k z l) j b = V (.node l j (ofBits b)) := by
  refine node_V t.hV _ _ (.node l) _ _ (fun _ _ => rfl) (fun b e => ?_) fun j hj b M e => node_eq t.hh h1 hj ?_ M
  · have : vals c k z l b (fun _ => 0) = (par.ends l (ofBits b)).map (par.graph.cell V S) := by
      rw [vals_eq t h1 e _ (by omega), Par.ends, List.map_map]; rfl
    rw [leafW, two_eq t.hh h1 e, this, t.hV (.node ..), ← List.map_take, ← List.map_drop]
    congr 2
    exact congrArg lo (t.hV (.leaf0 ..)).symm
  · have := bits_lt b
    rw [Par.cum_succ] at e
    rwa [show b.length = par.cum l + (par.hs l - (j + 1)) by omega] at this
theorem nodeF {ib i} (h1 : List.length ib = 64) (h2 : i < 23) : ∀ j ≤ 8, ∀ b, j + List.length b = 8 →
    node c k (adF c ib i) (leafF c k z ib i) j b = V (.fnode (ofBits ib) i j (ofBits b)) := by
  refine node_V t.hV _ _ (.fnode _ i) _ _ (fun _ _ => rfl) (fun b e => ?_)
    fun j hj b M e => fnode_eq t.hh h1 h2 hj (by omega) ?_ M
  · rw [leafF, ← fleaf_eq t.hh h1 h2 e.le, t.hf ib h1 i h2 b e]; exact (t.hV (.fnode _ i 0 _)).symm
  · have := bits_lt b
    rwa [show b.length = 8 - (j + 1) by omega] at this
theorem root_eq (id) : ChainSigSet.root c k z (set id) = V par.top := nodeW t (l := 0) (by omega) 4 le_rfl [] rfl
omit t in
/-- The honest values. -/
noncomputable def hon (V : Addr K → Dg) (S : HashSigs.Sec → L K) (D : Dg) : Raw K (L K) where
  fs i := S (.fors (par.idx D) i (par.lf D i))
  fp i j := lo (V (.fnode (par.idx D) i j (Par.sib (par.lf D i / 2 ^ j))))
  ctr l := (par.gs V l (par.al (par.idx D) (l + 1))).getD default
  xs l i := par.graph.cell V S (par.xc l (par.al (par.idx D) (l + 1)) i (par.dgt V l (par.al (par.idx D) (l + 1)) i))
  path l j := lo (V (.node l j (Par.sib (par.al (par.idx D) (l + 1) / 2 ^ j))))
omit t in
def hsr : ℕ → List ℕ
  | 0 => []
  | l + 1 => ConcreteParams.hs l :: hsr l
omit t in
theorem hsr_length (l) : (hsr l).length = l := by induction l <;> simp [hsr, *]
theorem signL_eq (D) (l) : l ≤ 12 → ∀ bs, List.length bs = par.cum l → ofBits bs = par.al (par.idx D) l →
    signL c k z 71 (hsr l) bs (V (par.root l (ofBits bs))) =
      if ∀ i < l, (par.gs V i (par.al (par.idx D) (i + 1))).isSome then some (lays (hon V S D) l) else none := by
  induction l with
  | zero => intro _ bs _ _; simp [hsr, signL, lays]
  | succ l ih =>
    intro h1 bs h2 h3
    have h4 := h2; rw [Par.cum_succ] at h4
    have hm : ∀ γ, msg (kL c) k l bs (V (par.root (l + 1) (ofBits bs))) γ = lo (V (.dg l (ofBits bs) γ)) :=
      fun γ => (msg_eq t.hh h1 h2 _ _).trans (congrArg lo (t.hV (.dg ..)).symm)
    have hc : ctr c k 71 l bs (V (par.root (l + 1) (ofBits bs))) = par.gs V l (ofBits bs) := by
      simp only [ctr, hm]; rw [grind_eq, ← upto_def]; rfl
    have hl : (bs.drop (ConcreteParams.hs l)).length = par.cum l := by
      rw [List.length_drop, h4]; exact Nat.add_sub_cancel ..
    have hn := nodeW t h1 (ConcreteParams.hs l) le_rfl (bs.drop (ConcreteParams.hs l)) (by rw [hl, Par.cum_succ, Nat.add_comm]; rfl)
    have hi := ih (by omega) _ hl (by rw [bits_drop, h3]; exact Par.al_succ h1)
    rw [Par.root, if_pos (show l < par.L from h1)] at hi
    have ha := auth_V (x := ofBits bs) (nodeW t h1) (ConcreteParams.hs l) 0 bs (Nat.zero_add _).le (by omega) (by omega) (by simp)
    simp only [hsr, signL, hsr_length, hc, hn, hm, ha, Nat.forall_lt_succ_right]
    erw [hi]
    rw [h3]
    cases hg : par.gs V l (par.al (par.idx D) (l + 1)) with
    | none => simp
    | some γ =>
      simp only [Option.bind_some, Option.isSome_some, and_true]
      split_ifs
      · rw [vals_eq t h1 h2 _ (digit3 _), h3]
        simp only [Option.map_some, lays, hon, hg, Par.dgt]; rfl
      · rfl
theorem signF_eq (D) (n) : ∀ i, i + n = 23 →
    signF c k z 8 (bitsOf D.a) n i ((fb D).drop (8 * i)) = tre (hon V S D) i n := by
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro i hi
    have hl : (((fb D).drop (8 * i)).take 8).length = 8 := by simp [fb_len]; omega
    rw [tre, List.range'_succ (s := i), List.map_cons, signF, List.drop_drop, t.hf _ (ib_len D) i (by omega) _ hl,
      auth_V (x := par.lf D i) (nodeF t (ib_len D) (by omega)) 8 0 _ le_rfl le_rfl (by omega) (Nat.div_one _).symm]
    exact congrArg _ (ih (i + 1) (by omega))
omit t
theorem lays_congr {σ σ' : Raw K (L K)} (n) (a : ∀ l < n, σ.ctr l = σ'.ctr l)
    (b : ∀ l < n, ∀ i < 64, σ.xs l i = σ'.xs l i) (d : ∀ l < n, ∀ j < ConcreteParams.hs l, σ.path l j = σ'.path l j) :
    lays σ n = lays σ' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [lays, lays, ih (fun l _ => a l (by omega)) (fun l _ => b l (by omega)) (fun l _ => d l (by omega)),
      a n (by omega), List.map_congr_left fun i hi => b n (by omega) i (List.mem_range.1 hi),
      List.map_congr_left fun i hi => d n (by omega) i (by simpa using hi)]
/-- The body that holds the values of σ in range. -/
def body (σ : Raw K (L K)) : par.Body :=
  ⟨fun i => σ.fs i, fun i j => σ.fp i j, fun l => σ.ctr l, fun l i => σ.xs l i, fun l j => σ.path l j⟩
theorem sig_body (p r σ) : sig p r (body σ).raw = sig p r σ := by
  refine congrArg₂ (Sig.mk p r) ?_ ?_
  · refine List.map_congr_left fun i hi => ?_
    have hi : i < 23 := by simpa using hi
    refine Prod.ext (dif_pos hi) (List.map_congr_left fun j hj => dif_pos ⟨hi, show j < 8 by simpa using hj⟩)
  · exact lays_congr 12 (fun l a => dif_pos a) (fun l a i b => dif_pos ⟨a, b⟩) fun l a i b => dif_pos ⟨a, b⟩
theorem sign_eq {id p} (t : Tab c (key (kL c) (set id) p) h z V S) (ak m r) :
    ChainSigSet.sign c z (set id) ak m p r =
      (par.signT V S (digest (kL c) (key (kL c) (set id) p) ak m r)).map fun b => sig p r b.raw := by
  simp only [ChainSigSet.sign, draw_eq]
  generalize digest _ _ ak m r = D
  generalize key (kL c) (set id) p = k at t ⊢
  have a : kh (kL c) k (keyI c (bitsOf D.a) (roots c k z 8 (bitsOf D.a) 23 0)) = V (par.root 12 (ofBits (bitsOf D.a))) := by
    rw [← fkey_eq t.hh (ib_len D)]
    refine Eq.trans (congrArg _ ?_) (t.hV (.fkey _)).symm
    simp only [roots, Graph.msg, Par.graph, Par.kids, List.map_map, List.range_eq_range']
    exact List.map_congr_left fun i hi => congrArg lo (nodeF t (ib_len D) (by simpa using hi) 8 le_rfl [] rfl)
  have b := signL_eq t D 12 le_rfl _ ((ib_len D).trans (by decide +kernel)) (Nat.div_one _).symm
  rw [← a] at b
  erw [b, signF_eq t D 23 0 rfl]
  unfold Par.signT
  by_cases h1 : ∀ i < 12, (par.gs V i (par.al (par.idx D) (i + 1))).isSome
  · rw [if_pos h1, dif_pos (fun l : Fin par.L => h1 l.1 l.2)]
    refine congrArg some ((sig_body p r (hon V S D)).symm.trans ?_)
    unfold body; congr
    funext l; exact (Option.get_eq_getD _).symm
  · rw [if_neg h1, dif_neg (fun h2 => h1 fun l hl => h2 ⟨l, hl⟩)]; rfl
/-- The values of a signature on words, by position. -/
def rawOf (g : Sig K) : Raw K (L K) where
  fs i := (g.fors.getD i default).1
  fp i j := (g.fors.getD i default).2.getD j default
  ctr l := (g.lays.reverse.getD l ⟨0, [], []⟩).ctr
  xs l i := (g.lays.reverse.getD l ⟨0, [], []⟩).vs.getD i default
  path l j := (g.lays.reverse.getD l ⟨0, [], []⟩).path.getD j default
theorem map_getD {α} (l : List α) (d n) (e : l.length = n) : (List.range' 0 n).map (l.getD · d) = l := by
  apply List.ext_getElem
  · simp [e]
  · intro i a b; simp [b]
theorem lays_rev (σ l) : (lays σ l).reverse = (List.range' 0 l).map fun l =>
    ⟨σ.ctr l, (List.range 64).map (σ.xs l), (List.range' 0 (ConcreteParams.hs l)).map (σ.path l)⟩ := by
  induction l with
  | zero => rfl
  | succ l ih => simp [lays, ih, List.range'_concat]
theorem sig_raw {id} {g : Sig K} (hs : g.shape (set id) = true) : sig g.p g.r (rawOf g) = g := by
  simp only [Sig.shape, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hs
  obtain ⟨⟨a, b⟩, d⟩ := hs
  have la : g.fors.length = 23 := by simpa [set] using congrArg List.length a
  have lb : g.lays.reverse.length = 12 := by simpa [set] using congrArg List.length b
  show Sig.mk _ _ _ _ = Sig.mk g.p g.r g.fors g.lays
  congr 1
  · refine Eq.trans (List.map_congr_left fun i hi => ?_) (map_getD _ default _ la)
    refine Prod.ext rfl (map_getD _ _ _ ?_)
    have hi : i < g.fors.length := by simpa [la] using hi
    rw [List.getD_eq_getElem _ _ hi]
    exact List.eq_of_mem_replicate (a ▸ List.mem_map_of_mem (f := fun x : L K × List (L K) => x.2.length) (List.getElem_mem hi))
  · apply List.reverse_injective
    rw [lays_rev]
    refine Eq.trans (List.map_congr_left fun l hl => ?_) (map_getD _ ⟨0, [], []⟩ _ lb)
    have hl : l < 12 := by simpa using hl
    have e : g.lays.reverse.map (·.path.length) = (set id).hs := by rw [List.map_reverse, b, List.reverse_reverse]
    simp only [rawOf, List.range_eq_range']
    rw [map_getD, map_getD] <;> rw [List.getD_eq_getElem _ _ (lb ▸ hl)]
    · have := congrArg (·[l]?) e
      simp only [List.getElem?_map, List.getElem?_eq_getElem (lb ▸ hl), Option.map_some] at this
      apply Option.some.inj; rw [this]
      interval_cases l <;> rfl
    · exact d _ (List.mem_reverse.1 (List.getElem_mem _))

/-- The ledger's functions, for any compression function c, set id and path. -/
noncomputable def fns (c : Cf) (id : Dg) (path : K) : Par.Fns par Dg Dg Dg K Dg Dg where
  B11 s := ((sub c (set id) s path 0).1, (sub c (set id) s path 0).2, (sub c (set id) s path 1).1)
  B9 q s := match s.1 with
    | .start l α i => ((secOf c q).w l (low (par.cum (l + 1)) α)).getD i default
    | .fors I i J => (secOf c q).f (low 64 I) i (low 8 J)
  B12 q x := ((xof c q ⟨x.1, 12, 0, 0⟩ x.2 [0]).headD (Z, Z)).1
  H p T M := kh (kL c) (key (kL c) (set id) p) (enc T.1 (flat M))
  H8 p r vk m := digest (kL c) (key (kL c) (set id) p) vk m r
variable (c) (id : Dg) (path : K)
theorem isH (p) : IsH c (key (kL c) (set id) p) ((fns c id path).Hc p) := fun T M ho => by
  rw [Par.Fns.Hc, par.code_ok ho]; rfl
theorem tab (p q) : Tab c (key (kL c) (set id) p) ((fns c id path).Hc p) (secOf c q)
    (par.graph.tab ((fns c id path).Hc p) (par.extS ((fns c id path).B9 q))) (par.extS ((fns c id path).B9 q)) where
  hh := isH c id path p
  hV := par.graph.tab_eq _ _
  hw l h1 b h2 := by
    rw [← map_getD ((secOf c q).w l b) default 64 (by simp [secOf, xof, four, List.range, List.range.loop]),
      List.range_eq_range']
    refine List.map_congr_left fun i hi => ?_
    rw [Par.extS, dif_pos (show par.okS (.start l _ i) from ⟨h1, h2 ▸ bits_lt b, show i < 64 by simpa using hi⟩)]
    simp only [fns, ← h2, low_bits]
  hf ib h1 i h2 b h3 := by
    rw [Par.extS, dif_pos (show par.okS (.fors (ofBits ib) i (ofBits b)) from
      ⟨by have := bits_lt ib; rwa [h1] at this, h2, by have := bits_lt b; rwa [h3] at this⟩)]
    simp only [fns]
    rw [← h1, ← h3, low_bits, low_bits]
theorem keyOf_eq (s) : keyOf c (set id) s path = (fns c id path).vk s := root_eq (tab c id path _ _) id
noncomputable def up (x : Dg × Dg × par.Body) : Sig K := sig x.1 x.2.1 x.2.2.raw
def dn (g : Sig K) : Dg × Dg × par.Body := (g.p, g.r, body (rawOf g))
theorem signOf_eq (s o m) : signOf c (set id) m s path o = ((fns c id path).sign s o m).map up := by
  rw [signOf, sign_eq (tab c id path _ _), keyOf_eq, Par.Fns.sign, Par.sign, Option.map_map]; rfl
theorem verify_up (ak m x) : verify c (set id) ak m (up x) = true ↔
    par.Vf (fns c id path).Hc (fns c id path).H8 ak m x := verify_iff (isH c id path _) _ _ _ _
theorem verify_dn {ak m g} (h : verify c (set id) ak m g = true) :
    par.Vf (fns c id path).Hc (fns c id path).H8 ak m (dn g) := by
  rw [← verify_up, up, dn, sig_body, sig_raw (id := id)]
  · exact h
  · simp only [verify, Bool.and_eq_true] at h; exact h.1
def wide : par.Wide where
  lift x := ⟨x.1, x.2, 0, 0⟩
  tr_lift _ := rfl
  dig_tr := rfl
  w_pos := by decide
  k_pos := by decide

/-! The forgery game on the ledger's signer. -/
variable {U C : Type}
abbrev Qry (U : Type) := MarkingChances.Qry (par.ty U Dg Dg Dg K Dg Dg Unit)
inductive Ans | key (vk p : Dg) | sig (g : Option (Sig K)) | seed (s : Dg)
def game (sd : U → Dg) : Qry U → Ans
  | .pub u => .key (keyOf c (set id) (sd u) path) (sub c (set id) (sd u) path 1).1
  | .sign u o m => .sig (signOf c (set id) m (sd u) path o)
  | .corrupt u => .seed (sd u)
structure Forger (U C : Type) where
  adv : C → List (Qry U × Ans) → Qry U
  out : C → List (Qry U × Ans) → U × Dg × Sig K
  n : ℕ
def Wins (A : Forger U C) (x : C × (U → Dg)) : Prop :=
  let θ := HashSigs.run (A.adv x.1) (fun _ => game c id path x.2) A.n
  let f := A.out x.1 θ
  verify c (set id) (keyOf c (set id) (x.2 f.1) path) f.2.1 f.2.2 = true ∧ ¬ asked θ (.corrupt f.1) ∧
    ∀ o, ¬ asked θ (.sign f.1 o f.2.1)
noncomputable def upA : Par.GAns par Dg Dg Dg → Ans
  | .key vk p => .key vk p
  | .sig σ => .sig (σ.map up)
  | .seed s => .seed s
/-- The same forger, for the generic scheme. -/
noncomputable def Forger.gen (A : Forger U C) : Par.Forger par U Dg Dg Dg K Dg Dg C where
  adv x θ := A.adv x (θ.map (Prod.map _root_.id upA))
  out x θ := let f := A.out x (θ.map (Prod.map _root_.id upA)); (f.1, f.2.1, dn f.2.2)
  n := A.n
theorem wins_gen (A : Forger U C) (x) (h : Wins c id path A x) : (fns c id path).Wins A.gen x := by
  unfold Wins at h
  rw [run_map upA (A.adv x.1) (fun _ => (fns c id path).game x.2) _ A.n fun _ q => by
    cases q <;> simp only [game, keyOf_eq, signOf_eq] <;> rfl] at h
  simp only [asked_map, keyOf_eq] at h
  exact ⟨verify_dn c id path h.1, h.2⟩
end HashSigs.WordVerifier
