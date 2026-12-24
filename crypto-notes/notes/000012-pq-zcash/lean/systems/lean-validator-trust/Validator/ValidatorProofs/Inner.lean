import Validator.ValidatorProofs.Lv
/-! An inner level runs Lvl.stage. -/
open Finset Module Polynomial BlockRowFolds
open scoped Classical NNReal
set_option linter.deprecated false
namespace ByteValidator
theorem XP.bind_assoc {α β γ : Type} (e : XP α) (f : α → XP β) (g : β → XP γ) : (e.bind f).bind g = e.bind fun a => (f a).bind g := by
  induction e <;> simp only [XP.bind, *]
namespace SealLevels
open XP _root_.Seal
/-- A round whose coins are read at the places τ, those of A off GF(2^64). -/
theorem _root_.ByteValidator.XP.SimAt.sel {α O A B C : Type} [Fintype A] [Fintype B] [Fintype C] {Us} {R : α → List Orc → O → Prop} {b n f0 f1 k} {ε : ℝ≥0}
    {k' : C → PolyMultLevels.Proto O} (τ : A ⊕ B → ℕ) (e : (A → ZZ) × (B → F) ≃ C) (inj : Function.Injective τ) (lt : ∀ a, τ a < n)
    (rg : ∀ a, f0 ≤ τ (.inl a) ∧ τ (.inl a) < f1) (hε : ε ≤ 2 ^ b / 2 ^ 133) (h : ∀ a : V, offSub a f0 f1 →
      SimAt Us (k a) (k' (e (fun i => toZ a[τ (.inl i)]!, fun i => a[τ (.inr i)]!))) R) : SimAt Us (.round b n f0 f1 k) (.coin ε C k') R := by
  refine .round (fun x => e (fun i => toZ (Array.ofFn x)[τ (.inl i)]!, fun i => (Array.ofFn x)[τ (.inr i)]!)) hε (fun E => ?_) fun x => h _
  have := Pr_emb (ok := fun y : A ⊕ B → F => ∀ a, (toZ (y (.inl a)) : F) = y (.inl a)) (fun y => ((fun i => toZ (y (.inl i)), fun i => y (.inr i)) : (A → ZZ) × (B → F)))
    (fun z => Sum.elim (fun a => z.1 a) z.2) (fun z z' u => Prod.ext (funext fun a => Subtype.ext (congrFun u (.inl a))) (funext fun a => congrFun u (.inr a)))
    (fun y o => funext fun | .inl a => o a | .inr _ => rfl) fun z => E (e z)
  rw [PolyMultLevels.Pr_equiv e E, Pr_inst _ _ fun y : A ⊕ B → F => _ ∧ _, ← Pr_inj (σ := fun a => (⟨τ a, lt a⟩ : Fin n)) fun _ _ u => inj (Fin.mk.inj u)] at this
  refine (PolyMultLevels.Pr_mono fun x o => ?_).trans ((Pr_inst _ _ _).trans_le this)
  simp only [Function.comp_apply, ← ofFn_get x (lt _)]
  exact ⟨fun a => toZ_off o.1 (rg a).1 (rg a).2, o.2⟩
variable (v : Lv) (h : Fine v)
theorem lt_lc (I : Fin v.k) : I.1 < 2 ^ (v.lm + lg v.H) := I.2.trans_le (by rw [pow_add]; exact Nat.mul_le_mul_left _ (le_lg _))
noncomputable abbrev code : FoldTowerTests.Code B32 F := ⟨Dom v.n, v.k, v.lm + lg v.H, fun I => XB I, fun I => XB_lt I.2, XB_li.comp _ Fin.val_injective,
  FoldTowerTests.cellsOf fun I => (cubeE _).symm ⟨I, lt_lc v I⟩, FoldTowerTests.cellsOf_inj fun _ _ e => Fin.ext (Fin.mk.inj ((cubeE _).symm.injective e)), true, h.k,
  by rw [card_Dom (h.n.2.trans (by norm_num))]; exact h.n.1⟩
theorem code_poly {g : Fin v.k → F} {a : ℕ → F} (e : ∀ I : Fin v.k, a I = g I) : (code v h).poly g = nv v.k a := by
  rw [nv, sum_range]; exact sum_congr rfl fun I _ => congrArg₂ _ (congrArg C (e I).symm) (map_B _)
noncomputable abbrev lvl : Lvl B32 F := ⟨code v h, v.lm, 2 ^ v.lm, v.H, 9, v.t3, spl v.lm, rfl, LinearMap.pi fun I : Fin v.k => cf F I,
  fun g => funext fun I : Fin v.k => by
    refine (congrArg (cf F I) (code_poly v h (g := g) fun I => ofFn_get g I.2)).trans ?_
    exact (cf_sum _ _ _).trans ((if_pos I.2).trans (ofFn_get g I.2)), ZZ, ZZ_gen⟩
variable {v h}
theorem foldW_eq {W : Type} [AddCommGroup W] [Module F W] {n} (y : F) (w : Dual F (FoldTowerTests.Tab (n + 1) W)) (Y : Fin n → F) (g : W) :
    FoldTowerTests.foldW true y w (fun b => PolyMultLevels.eqw Y b • g) = w fun b => PolyMultLevels.eqw (Fin.cons y Y) b • g := by
  simp only [FoldTowerTests.foldW, if_true, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, ← map_smul, ← map_add]
  refine congrArg w (funext fun b => ?_)
  cases e : b 0 <;> simp [FoldTowerTests.half, e, PolyMultLevels.eqw, Fin.prod_univ_succ, smul_smul, Fin.tail] <;> rfl
variable {Us : List Orc} {β O : Type} {R : β → List Orc → O → Prop} {εf εχ ε₈ : ℝ≥0} {co : V}
theorem move_eq {n i x} {z : (code v h).Pts 7 (n + 1)} {vl sl : V} {a s : Fin 7 → F} (ha : ∀ p : Fin 7, vl[p.1]! = a p) (hs : ∀ p : Fin 7, sl[p.1]! = s p)
    (hz : ∀ p : Fin 7, (z p).1 0 = co[p * (toX v).sc + i]!) (p : Fin 7) : ((toX v).move co i x vl sl)[p.1]! = (code v h).move z a s x p := by
  rw [XL.move, tab_get _ p.2, ha, hs, ← hz, FoldTowerTests.Code.move, CharTwo.sub_eq_add]
theorem next_eq (m : V) (c x : F) : (lvl v h).nextVal (m[0]!, m[1]!) c x = m[0]! + (c + m[1]!) * x + m[1]! * (x * x) := by
  show _ + (c - 2 * _ - _) * _ + _ = _
  rw [CharTwo.two_eq_zero, CharTwo.sub_eq_add]; ring
theorem sim_folds (hf : εf + εχ + 2 / Fintype.card F ≤ 2 ^ v.gf / 2 ^ 133) (n) : ∀ i (m vl sl : V) (z : (code v h).Pts 7 (n + 1)) a s w c K k,
    (∀ p : Fin 7, vl[p.1]! = a p) → (∀ p : Fin 7, sl[p.1]! = s p) → (∀ (p : Fin 7) j, (z p).1 j = co[p * (toX v).sc + (i + j)]!) →
    (∀ Y (x vl' : V) c' (χ : Fin v.t3 → ZZ) a' ω, (∀ p : Fin 7, vl'[p.1]! = a' p) → (∀ j, (χ j : F) = x[1 + j.1]!) → (∀ g, ω g = w fun b => PolyMultLevels.eqw Y b • g) →
      SimAt Us (K (List.ofFn Y, x, vl', c')) (((lvl v h).tail ε₈ (fun t => (z t).2) a' (ω, c') χ).bind fun o => k (Y, o)) R) →
    SimAt Us (((toX v).folds co n i m vl sl c).bind K) (((lvl v h).run εf εχ ε₈ z a s w c).bind k) R := by
  induction n with
  | zero =>
    intro i m vl sl z a s w c K k ha hs hz H
    rw [XL.folds, Lvl.run, XP.bind, PolyMultLevels.Proto.bind]
    refine .msg (m[0]!, m[1]!) ?_
    rw [PolyMultLevels.Proto.bind]
    refine .sel (A := Fin v.t3) (B := Unit) (Sum.elim (1 + ·) 0) ((Equiv.prodComm _ _).trans (.prodCongr (.funUnique _ _) (.refl _)))
      (by rintro (a | a) (b | b) e <;> simp at e ⊢ <;> omega) (by rintro (a | a) <;> simp [toX]) (by simp [toX]) hf fun x o => ?_
    rw [PolyMultLevels.Proto.bind_assoc, next_eq, XP.bind]
    refine H ![x[0]!] x _ _ _ _ _ (move_eq ha hs fun p => hz p 0) (fun j => toZ_off o (by simp) (by simp [toX])) fun g => ?_
    exact Eq.trans (congrArg (FoldTowerTests.foldW true x[0]! w) (funext fun b => by simp [PolyMultLevels.eqw])) (foldW_eq x[0]! w ![] g)
  | succ n ih =>
    intro i m vl sl z a s w c K k ha hs hz H
    rw [XL.folds, Lvl.run, XP.bind, PolyMultLevels.Proto.bind]
    refine .msg (m[0]!, m[1]!) ?_
    rw [PolyMultLevels.Proto.bind]
    refine .sel (A := Empty) (B := Unit) 0 ((Equiv.uniqueProd _ _).trans (.funUnique _ _)) (by rintro (⟨⟨⟩⟩ | a) (⟨⟨⟩⟩ | b) e; rfl) (by simp) nofun
      (le_trans (by gcongr; exact le_self_add) hf) fun x _ => ?_
    rw [XP.bind, PolyMultLevels.Proto.bind]
    refine .send fun m' _ => ?_
    rw [XP.bind]
    refine .send fun sl' _ => .msg (fun p => sl'[p.1]!) ?_
    rw [PolyMultLevels.Proto.bind_assoc, next_eq, XP.bind_assoc]
    refine ih (i + 1) m' _ sl' _ _ _ _ _ _ _ (move_eq ha hs fun p => hz p 0) (fun _ => rfl)
      (fun p j => (hz p j.succ).trans (by rw [Fin.val_succ, Nat.add_right_comm i 1 j, Nat.add_assoc i])) fun Y x' vl' c' χ a' ω h1 h2 h3 => ?_
    have := H (Fin.cons x[0]! Y) x' vl' c' χ a' ω h1 h2 fun g => (h3 g).trans (foldW_eq _ w Y g)
    rw [List.ofFn_succ] at this
    exact this
/-- The row eq(y, I mod 2^lm) g(I div 2^lm). -/
def rowT (v : Lv) (y g : V) (I : Fin v.k) : F := eqN (y[·]!) v.lm (I % 2 ^ v.lm) * g[I.1 / 2 ^ v.lm]!
theorem part_eq (Ω : Dual F (Fin v.k → F)) (y : Fin v.lm → F) (g : V) : mle ((lvl v h).part Ω) y (nv v.H (g[·]!)) = Ω (rowT v (.ofFn y) g) := by
  have : ∀ u, (lvl v h).part Ω u (nv v.H (g[·]!)) = Ω fun I => if I.1 % 2 ^ v.lm = Nat.ofBits u then g[I.1 / 2 ^ v.lm]! else 0 := fun u =>
    congrArg Ω (funext fun I => by
      show cf F I (((spl v.lm).b u : B32[X]).map _ * aeval ((spl v.lm).sg.map _) _) = _
      rw [spl_b, spl_sg, map_B, ← comp_eq_aeval]
      exact cf_part (Nat.ofBits_lt_two_pow u) _ I.2)
  simp only [mle, LinearMap.sum_apply, LinearMap.smul_apply, this, ← map_smul, ← map_sum]
  refine congrArg Ω (funext fun I => ?_)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, eqw_A y]
  refine (sum_ofBits v.lm fun u => eqN _ _ u * if I.1 % 2 ^ v.lm = u then _ else 0).trans ?_
  simp [rowT, Nat.mod_lt]
theorem ext_eq {z : Fin (v.lm + lg v.H) → F} {a : ℕ → F} (hz : ∀ b, z b = a b) (y g : V) : (lvl v h).extD z (rowT v y g) =
    ByteValidator.prod v.lm (fun b => 1 + a b + y[b]!) * dot (eqt (fun b => a (v.lm + b)) 1 (lg v.H)) g v.H := by
  rw [BlockRowProofs.extD_eq]
  refine (FoldTowerTests.cellsOf_ext _ z _).trans ((sum_congr rfl fun I _ => congrArg _ ((eqw_N (fun b => (hz b).symm) _).trans (congrArg _
    (congrArg Fin.val ((cubeE _).apply_symm_apply _))))).trans ((sum_range fun I => eqN (y[·]!) v.lm (I % 2 ^ v.lm) * g[I / 2 ^ v.lm]! *
      eqN a (v.lm + lg v.H) I).symm.trans ?_))
  have : ∏ b ∈ range v.lm, (1 + a b + y[b]!) = ∑ u ∈ range (2 ^ v.lm), eqN (y[·]!) v.lm u * eqN a v.lm u := by
    simp only [eqN, tenN_mul, sum_ten]
    exact prod_congr rfl fun b _ => by linear_combination (a b + y[b]! - a b * y[b]!) * CharTwo.two_eq_zero (R := F)
  rw [Lv.k, sum_mul_range, prod_eq, dot_eq, this, mul_sum]
  refine sum_congr rfl fun j l => ?_
  rw [eqt_N _ (lt_lg (mem_range.1 l)), sum_mul]
  exact sum_congr rfl fun u m => by rw [eqN_add, mod_of (mem_range.1 m), div_of (mem_range.1 m)]; ring
structure TR (x : V) (a : V × V × V × V) (o : (lvl v h).End) : Prop where
  test : o.Test
  y : a.1 = .ofFn o.out.1
  g : o.h = nv v.H (a.2.1[·]!)
  p : ∀ j i, o.p j i = a.2.2.1[4 * j.1 + i]!
  ζ : o.ζ = a.2.2.2[0]!
  Z : PolyMultLevels.poly o.Z = nv 9 fun i => a.2.2.2[1 + i]!
  χ : ∀ j, o.χ j = x[1 + j.1]!
theorem sim_tail (h8 : ε₈ ≤ 2 ^ v.gz / 2 ^ 133) {x eY vl : V} {c ev} {z : Fin 7 → Fin (v.lm + lg v.H) → F} {a ω} {χ : Fin v.t3 → ZZ}
    (ha : ∀ p : Fin 7, vl[p.1]! = a p) (hz : ∀ p b, z p b = co[p * (toX v).sc + 4 + b]!) (hχ : ∀ j, (χ j : F) = x[1 + j.1]!)
    (hω : ∀ y g, ω (rowT v y g) = ev eY y g) : Sim ((toX v).tail co eY vl c ev) ((lvl v h).tail ε₈ z a (ω, c) χ) (TR x) :=
  .send fun fc _ => .msg (fun j i => fc[4 * j.1 + i]!) <| .round (.refl _) (by simpa using lab_le (d := 1) (b := 5) le_rfl) fun γ =>
  (sim_sums _ _ (by rw [dot_eq, sum_range]; simp only [ha, ofFn_get γ (Fin.prop _)]; rfl)).bind fun _ o e => .send fun g _ =>
  .msg ⟨_, mem_degreeLT.2 (nv_deg v.H (g[·]!))⟩ <| .test fun t Us => .sel (A := Unit) (B := Fin 9) (Sum.elim 0 (1 + ·))
    (.prodCongr (.funUnique _ _) (novE 9)) (by rintro (a | a) (b | b) e <;> simp at e ⊢ <;> omega) (by rintro (a | a) <;> simp; omega)
    (by simp) h8 fun zz u => .pure ⟨rfl, by
      obtain ⟨rfl, e⟩ := e
      refine ⟨?_, rfl, rfl, fun _ _ => rfl, toZ_off u le_rfl one_pos, (poly_novE _).trans (nv_congr fun i l => ofFn_get _ l), hχ⟩
      show o.2.1 (nv v.H _) = o.2.2
      rw [e]
      refine (part_eq _ o.1 g).trans ?_
      rw [← (beq_iff_eq.1 t : _ = o.2.2), sum_eq, sum_range, LinearMap.add_apply, LinearMap.sum_apply, hω]
      exact congrArg _ (sum_congr rfl fun p _ => congrArg₂ _ (ofFn_get γ p.2).symm (ext_eq (hz p) _ _))⟩
theorem conj_eq (i) (x : F) : conj B32 i x = x.frob (32 * i) := by rw [conj, card32, frob_eq, pow_mul 2]
theorem lam_eq {zz : V} {Z : Fin 9 → F} (e : PolyMultLevels.poly Z = nv 9 fun i => zz[1 + i]!) (x : F) : ((lvl v h).Lam zz[0]! Z).eval x = (toX v).lam zz x := by
  have m : mz B32 zz[0]! = (X - C zz[0]!) * ((X - C (zz[0]!.frob 32)) * (X - C (zz[0]!.frob 64)) * (X - C (zz[0]!.frob 96))) := by
    simp only [mz, rank32, prod_range_succ, prod_range_zero, conj_eq, one_mul, mul_assoc]; rfl
  have s : ((lvl v h).σ.sg.map (algebraMap B32 F)).eval x = sb x v.lm := by
    rw [sb_eq, ← Xp_two_pow, ← eval_XF, ← spl_sg]
  rw [Lvl.Lam, m, mul_divByMonic_cancel_left _ (monic_X_sub_C _), XL.lam, dot_Xt _ _ _ _ _ (by decide), ← e]
  simp only [eval_add, eval_mul, eval_comp, s, eval_C, eval_X, CharTwo.sub_eq_add, toX]
  ring
end SealLevels
end ByteValidator
