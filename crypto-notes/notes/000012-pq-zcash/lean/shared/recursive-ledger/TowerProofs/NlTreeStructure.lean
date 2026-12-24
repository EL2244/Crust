import TowerProofs.KeccakBodyAgree
import TowerProofs.KeccakLayers
import CellCircuit.BuiltFieldClosure
/-! NL, structure: a tree with whole messages that follows the events of a generator; its soundness passes to KeccakPrograms.iop. -/
open Finset Classical
set_option linter.unusedSectionVars false
namespace TowerProofs.ReferenceVerifier.GeneratorTree
open IP
open FamilyFormats (Cell0 Bn St ln)
open TowerProofs.KeccakPrograms (e lo hi rdz lanes HI)
attribute [local irreducible] instFintypeQ
variable {π : FamilyFormats.Par} {α β γ σ τ : Type}
abbrev AT (π : FamilyFormats.Par) := IOP (List Q) (Cell0 π) (List TowerField.K)
def adv (m : List Q) (c : Cell0 π) : AT π γ → AT π γ
  | .send _ k => adv m c (k m)
  | .coin _ k => k c
  | _ => .rej
def vals (ρ : ℕ → Q) (v n : ℕ) : List Q := (List.range' v n).map ρ
/-- a step whose lane 16 is free ends a message -/
def Run (ρ : ℕ → Q) (sd : Bn π) (o : γ) : List HI → ℕ → ℕ → List Q → AT π γ → Prop
  | [], _, _, _, p => p = .ret o
  | .step a _ :: l, v, j, b, p => let n := a.countP (· = none)
    if a[16]? = some none then ∀ c : Cell0 π, lanes c.1 = vals ρ (v + n) 25 → Run ρ sd o l (v + n + 25) j [] (adv (b ++ vals ρ v n) c p) else Run ρ sd o l (v + n + 25) j (b ++ vals ρ v n) p
  | .seed _ :: l, v, j, b, p => lanes (sd (.ofNat _ j)) = vals ρ v 25 → Run ρ sd o l (v + 25) (j + 1) b p
  | .qry x r n _ _ _ _ :: l, v, j, b, p => ∀ w : List TowerField.K, (w.take n).map e = vals ρ v n → n ≤ w.length → ∃ k, p = .read 0 (KeccakPrograms.I x (lo (ρ r)) 0) k ∧ Run ρ sd o l (v + n) j b (k w)
  | _, _, _, _, _ => False
def Ext (l : List Q) (ρ : ℕ → Q) : Prop := ∀ i < l.length, ρ i = l.getD i 0
theorem Ext.vals {v : Array Q} {x l : List Q} {ρ n} (h : Ext l ρ) (p : (v ++ x).toList <+: l) (k : x.length = n) : x = vals ρ v.size n := by
  obtain ⟨r, rfl⟩ := p
  refine List.ext_getElem (by simp [GeneratorTree.vals, k]) fun i a _ => ?_
  simp only [GeneratorTree.vals, List.getElem_map, List.getElem_range', one_mul]
  rw [h _ (by simp; omega)]; simp [List.getD, List.getElem?_append_left, List.getElem?_append_right, a]
variable {ε : ℝ} (e0 : 0 ≤ ε)
include e0
theorem coin_all {M S} {Φ T n} {k : Cell0 π → IOP M (Cell0 π) S α} (h : ∀ c, (k c).Safe ε Φ T) : (IOP.coin n k).Safe ε Φ T := by
  show (_ : ℝ) ≤ _; rw [filter_false_of_mem fun c _ => not_not.mpr (h c), card_empty, Nat.cast_zero]; positivity
theorem adv_safe {Φ T m} : ∀ p : AT π γ, p.Safe ε Φ T → (IOP.coin 0 (adv m · p)).Safe ε Φ T
  | .send _ k, h => adv_safe (k m) (h m)
  | .coin .., h => h
  | .ret _, _ | .rej, _ | .commit .., _ | .read .., _ => coin_all e0 fun _ => trivial
/-- only steps, seeds and queries; a query reads its position from an earlier variable -/
def Ok : List HI → ℕ → Bool
  | [], _ => true
  | .step a _ :: l, v => Ok l (v + a.countP (· = none) + 25)
  | .seed _ :: l, v => Ok l (v + 25)
  | .qry _ r n .. :: l, v => r < v && Ok l (v + n)
  | _, _ => false
theorem run_safe {Φ T nc cap sd} : ∀ l (v : Array Q) nz j b (p : AT π γ), Ok l v.size → Ln v.toList → p.Safe ε Φ T →
    (KeccakPrograms.iop #[] nc l v nz cap j sd).Safe ε (fun T a => a.1 = cap.take 4 ∧ v.toList <+: a.2 ∧ Ln a.2 ∧ ∀ ρ o, Ext a.2 ρ → Run ρ sd o l v.size j b p → Φ T o) T
  | [], v, _, _, _, _, _, n, h => ⟨rfl, List.prefix_rfl, n, fun _ _ _ r => by cases r; exact h⟩
  | .step a t :: l, v, nz, j, b, p, k, n, h => fun z => by
    have q := fun c b p => @run_safe Φ T nc cap sd l (v ++ rdz (ln z) a 4 ++ lanes c) (nz + 1) j b p (by rwa [sz_app, sz_app, (KeccakPrograms.rdz_ok ..).1, lanes, List.length_ofFn]) ((n.app (ln_rdz _ _ _)).app (ln_lanes _))
    have s : ∀ c x, (v ++ rdz (ln z) a 4 ++ lanes c).toList <+: x → v.toList <+: x ∧ ∀ ρ, Ext x ρ → rdz (ln z) a 4 = vals ρ v.size (a.countP (· = none)) ∧ lanes c = vals ρ (v.size + a.countP (· = none)) 25 := fun c x y =>
      ⟨.trans (by simp) y, fun ρ u => ⟨u.vals (.trans (by simp) y) (KeccakPrograms.rdz_ok ..).1, by simpa [sz_app, (KeccakPrograms.rdz_ok ..).1] using u.vals y (List.length_ofFn ..)⟩⟩
    simp only [sz_app, (KeccakPrograms.rdz_ok ..).1, show ∀ c, (lanes c).length = 25 from fun _ => List.length_ofFn] at q
    by_cases f : a[16]? = some none
    · refine le_trans (Nat.cast_le.mpr (card_le_card fun c m => ?_)) (adv_safe e0 (m := b ++ rdz (ln z) a 4) p h)
      simp only [mem_filter, mem_univ, true_and] at m ⊢
      exact fun x => m <| (q c.1 [] _ x).mono le_rfl fun _ _ _ y => ⟨y.1, (s _ _ y.2.1).1, y.2.2.1, fun ρ o u r => y.2.2.2 ρ o u (by have := (s _ _ y.2.1).2 ρ u; rw [this.1]; exact (if_pos f).mp r c this.2)⟩
    · exact coin_all e0 fun c => (q c.1 (b ++ rdz (ln z) a 4) p h).mono le_rfl fun _ _ _ y => ⟨y.1, (s _ _ y.2.1).1, y.2.2.1, fun ρ o u r => y.2.2.2 ρ o u (by rw [((s _ _ y.2.1).2 ρ u).1]; exact (if_neg f).mp r)⟩
  | .seed _ :: l, v, nz, j, b, p, k, n, h => (run_safe l (v ++ lanes (sd (.ofNat _ j))) nz (j + 1) b p (by rwa [sz_app, lanes, List.length_ofFn]) (n.app (ln_lanes _)) h).mono le_rfl fun _ _ _ y =>
    ⟨y.1, .trans (by simp) y.2.1, y.2.2.1, fun ρ o u r => y.2.2.2 ρ o u (by rw [sz_app, lanes, List.length_ofFn]; exact r (u.vals y.2.1 (List.length_ofFn ..)))⟩
  | .qry x r m _ _ _ _ :: l, v, nz, j, b, p, k, n, h => fun w t => by
    beta_reduce; split_ifs with f; trivial
    have lw : ((w.take m).map e).length = m := by simp; omega
    have : ∃ p' : AT π γ, p'.Safe ε Φ T ∧ ∀ k, p = .read 0 (KeccakPrograms.I x (lo (v.getD r 0)) 0) k → p' = k w := by
      by_cases u : ∃ k, p = .read 0 (KeccakPrograms.I x (lo (v.getD r 0)) 0) k
      · obtain ⟨k, rfl⟩ := u; exact ⟨_, h w t, fun _ e => by cases e; rfl⟩
      · exact ⟨.rej, trivial, fun k e => (u ⟨k, e⟩).elim⟩
    obtain ⟨p', a, c⟩ := this
    refine (run_safe l (v ++ (w.take m).map e) nz j b p' (by rw [sz_app, lw]; exact (Bool.and_eq_true_iff.mp k).2) (n.app (List.forall_mem_map.2 fun _ _ => ⟨_, rfl⟩)) a).mono le_rfl fun _ z _ y => ⟨y.1, .trans (by simp) y.2.1, y.2.2.1, fun ρ o u s => y.2.2.2 ρ o u ?_⟩
    have d : r < v.size := of_decide_eq_true (Bool.and_eq_true_iff.mp k).1
    obtain ⟨k, f, s⟩ := s w (u.vals y.2.1 lw) (not_lt.mp f)
    obtain ⟨q, i⟩ := y.2.1
    rw [u r (by rw [← i]; simp; omega), ← i, show ((v ++ (w.take m).map e).toList ++ q).getD r 0 = v.getD r 0 by simp [List.getD, List.getElem?_append_left, d]] at f
    rwa [sz_app, lw, c k f]
/-- the cap: messages, the commitment, and the cell that holds the seeds -/
theorem cap_safe {Φ nc l} (h : ∀ cap u, Ln cap → (IOP.coin 0 fun c : Cell0 π => KeccakPrograms.iop #[] nc l #[] nc cap 0 c.2).Safe ε Φ [u]) :
    ∀ (A : List _) nz cap (sd : Bn π), A ≠ [] → nz + A.length = nc → Ln cap → (KeccakPrograms.iop #[] nc (A.map .cap ++ l) #[] nz cap 0 sd).Safe ε Φ []
  | a :: A, nz, cap, _, _, s, n => fun z => by
    have n' := List.forall_mem_append.2 ⟨n, ln_rdz (ln z) a 4⟩
    beta_reduce; dsimp only; split_ifs with f
    · obtain rfl : A = [] := List.length_eq_zero_iff.mp (by simp at s; omega)
      subst f; exact fun u => h _ u n'
    · exact coin_all e0 fun c => cap_safe h A _ _ _ (by rintro rfl; exact f s) (by simp at s; omega) n'
omit e0
/-! coins -/
def pr2 : TowerField.K × TowerField.K ≃ Q := ⟨fun p => SlotProgramsModel.q2 p.1 p.2, fun x => (lo x, hi x), fun _ => Prod.ext (SlotProgramsModel.lo_q2 ..) (SlotProgramsModel.hi_q2 ..), fun x => SlotProgramsModel.q2_eta x⟩
noncomputable def mkC (n : ℕ) (f : Option (Fin n) × Fin 2 → Option (Fin (π.J + 1)) × Fin 25) (i : Function.Injective f) : Coin (Cell0 π) := let L := fun (y : Cell0 π) x => (f x).1.elim y.1 y.2 (f x).2
  { n, tw y := SlotProgramsModel.q2 (L y (none, 0)) (L y (none, 1)), cw y j := SlotProgramsModel.q2 (L y (some j, 0)) (L y (some j, 1)), unif p := by
      let E : (Option (Fin n) × Fin 2 → TowerField.K) ≃ Q × (Fin n → Q) := (Equiv.curry _ _ _).trans ((Equiv.piCongrRight fun _ => (piFinTwoEquiv _).trans pr2).trans Equiv.piOptionEquivProd)
      refine le_of_eq (Eq.trans ?_ (pr_equiv E p))
      exact unif_add L (fun a b => funext fun x => by simp only [L, Pi.add_apply]; cases (f x).1 <;> rfl) (fun w => by
        obtain ⟨z, rfl⟩ := i.surjective_comp_right w
        exact ⟨(fun k => z (none, k), fun j k => z (some j, k)), funext fun x => by simp only [L, Function.comp]; rcases f x with ⟨_ | _, _⟩ <;> rfl⟩) fun w => p (E w) }
variable (π) in
noncomputable def cA : Coin (Cell0 π) := mkC 8 (fun x => (none, .ofNat 25 (x.1.elim 20 (fun j => 2 * j.1 + 4) + x.2))) fun x y h => (by decide : Function.Injective fun x : Option (Fin 8) × Fin 2 => Fin.ofNat 25 (x.1.elim 20 (fun j => 2 * j.1 + 4) + x.2)) (congrArg (·.2) h)
variable (π) in
noncomputable def cS : Coin (Cell0 π) := mkC (10 * (π.J + 1)) (fun x => (x.1.map fun j => .ofNat _ (j / 10), .ofNat 25 (x.1.elim 0 (fun j => 2 * (j.1 % 10)) + x.2))) (by
  rintro ⟨_ | a, i⟩ ⟨_ | b, j⟩ h <;> simp [Fin.ext_iff] at h ⊢
  · omega
  · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (a := 2 * _ + _) (by omega), Nat.mod_eq_of_lt (a := 2 * _ + _) (by omega)] at h; omega)
def dK (m : List Q) (i : ℕ) : Q := m.getD (2 * i) 0 + Q.of (2 ^ 64) * m.getD (2 * i + 1) 0
/-- a context for the value lemmas of Cx -/
noncomputable def cx (π : FamilyFormats.Par) (ρ : ℕ → Q) : Cx (List Q) (Cell0 π) := ⟨cA π, id, fun m i => m.getD i 0, fun _ _ => rfl, fun _ _ => 0, ρ, []⟩
variable (ρ : ℕ → Q) (sd : Bn π) (j : ℕ) (γ)
def TK (m : GK α) (P : (β → AT π γ) → AT π γ) (R : α → β → Prop) : Prop := ∀ n l k o, Holds (fun _ _ => 0) ρ (m n).2.2.2 → (∀ b, R (m n).1 b → Run ρ sd o l (m n).2.1.1 j [] (k b)) → Run ρ sd o ((m n).2.2.1 ++ l) n.1 j [] (P k)
def Tr (m : GK α) (p : IP (List Q) (Cell0 π) β) (R : α → β → Prop) : Prop := TK γ ρ sd j m p.andThen R
variable {γ ρ sd j} {R : α → β → Prop}
theorem holds_app {tv a b} (h : Holds tv ρ (a ++ b)) : Holds tv ρ a ∧ Holds tv ρ b := ⟨⟨fun t m => h.1 t (List.mem_append_left _ m), fun t m => h.2 t (List.mem_append_left _ m)⟩, fun t m => h.1 t (List.mem_append_right _ m), fun t m => h.2 t (List.mem_append_right _ m)⟩
theorem TK.bind {R' : σ → τ → Prop} {m P} {f : α → GK σ} {U : β → (τ → _) → _} (h : TK γ ρ sd j m P R) (g : ∀ a b, R a b → TK γ ρ sd j (f a) (U b) R') : TK γ ρ sd j (m >>= f) (fun k => P fun b => U b k) R' :=
  fun n l k o x y => by
    show Run _ _ _ (_ ++ _ ++ l) _ _ _ _; rw [List.append_assoc]
    exact h n _ _ o (holds_app x).1 fun b r => g _ b r _ l k o (holds_app x).2 y
theorem Tr.bind {R' : σ → τ → Prop} {m p} {f : α → GK σ} {q : β → IP _ _ τ} (h : Tr γ ρ sd j m p R) (g : ∀ a b, R a b → Tr γ ρ sd j (f a) (q b) R') : Tr γ ρ sd j (m >>= f) (p.bind q) R' := by
  have : (p.bind q).andThen = fun k : τ → AT π γ => p.andThen fun a => (q a).andThen k := funext fun k => by clear h; induction p <;> simp only [IP.bind, andThen, *]
  rw [Tr, this]; exact TK.bind h g
theorem TK.mono {R' : α → β → Prop} {m P} (h : TK γ ρ sd j m P R) (i : ∀ a b, R a b → R' a b) : TK γ ρ sd j m P R' := fun n l k o x y => h n l k o x fun b r => y b (i _ _ r)
theorem tr_ret {a b} (h : R a b) : Tr γ ρ sd j (pure a) (.ret b) R := fun _ _ _ _ _ y => y b h
theorem tk_chk {t} {F : Unit → GK α} {P} (h : (cx π ρ).D t = 0 → TK γ ρ sd j (F ()) P R) : TK γ ρ sd j (NL.ask (.chk t) >>= F) P R := fun n l k o x => h (x.1 t (.head _)) n l k o (holds_app (a := [_]) x).2
theorem tk_nz {t} {F : Unit → GK α} {P} (h : (cx π ρ).D t ≠ 0 → TK γ ρ sd j (F ()) P R) : TK γ ρ sd j (NL.ask (.nz t) >>= F) P R := fun n l k o x => h (x.2 t (.head _)) n l k o (holds_app (a := [_]) x).2
instance : LawfulMonad GK := .mk' GK (fun x => funext fun _ => Prod.ext rfl (Prod.ext rfl (Prod.ext (List.append_nil _) (List.append_nil _)))) (fun _ _ => rfl)
  fun _ _ _ => funext fun _ => Prod.ext rfl (Prod.ext rfl (Prod.ext (List.append_assoc ..) (List.append_assoc ..)))
/-- y = the terms of a message of L lanes and of its answer; m, c = their values -/
structure Got (ρ : ℕ → Q) (L b : ℕ) (y : LV × LV) (m : List Q) (c : Cell0 π) : Prop where
  len : y.1.length = L
  msg : (cx π ρ).dl y.1 <+: m
  ans : ∃ v, y.2 = vars v 25 ∧ lanes c.1 = vals ρ v 25
  tst : ∀ i < b, ((cA π).tw c).bit i = false
theorem Got.ms {L b y m} {c : Cell0 π} (h : Got ρ L b y m c) {i} (l : 2 * i + 1 < L) : dK m i = (cx π ρ).D (NL.ms y i) := by
  obtain ⟨r, rfl⟩ := h.msg; have := h.len
  rw [dK, List.getD_append _ _ _ _ (by rw [Cx.dl_len]; omega), List.getD_append _ _ _ _ (by rw [Cx.dl_len]; omega), ← Cx.D_g, ← Cx.D_g]; rfl
theorem Got.ln {L b y m} {c : Cell0 π} (h : Got ρ L b y m c) (i : Fin 25) : (cx π ρ).D (g y.2 i) = e (c.1 i) := by
  obtain ⟨v, a, b⟩ := h.ans; rw [Cx.D_g, a, Cx.dl_vars, show (cx π ρ).vals v 25 = _ from b.symm]; simp [lanes, List.getD, -List.ofFn_succ]
theorem Got.co {L b y m} {c : Cell0 π} (h : Got ρ L b y m c) {i} (l : i < 8) : (cA π).wd ((cA π).cw c) i = (cx π ρ).D (NL.co y i) := by
  rw [Coin.wd, dif_pos (show i < (cA π).n from l), NL.co, prs2, pk, Cx.D_add, Cx.D_sc, show (cx π ρ).D (g y.2 _) = _ from h.ln ⟨_, by omega⟩, show (cx π ρ).D (g y.2 _) = _ from h.ln ⟨_, by omega⟩, sh64, e, SlotProgramsModel.q2_add]
  interval_cases i <;> simp <;> rfl
theorem Got.chal {ζ L b y m} {c : Cell0 π} (h : Got ρ L b y m c) (φ : (ℕ → Q) → ζ) (p : ζ → IP _ _ β) (k : β → AT π γ) : adv m c ((chal ((cA π).rd b φ) p).andThen k) = (p (φ ((cA π).wd ((cA π).cw c)))).andThen k := by
  simp only [IP.chal, andThen, adv, Coin.rd, if_pos h.tst]
theorem dead {o : γ} : ∀ l v j b (p : IP _ _ β) q, Run ρ sd o l v j b (p.andThen fun _ => .rej) → Run ρ sd o l v j b q
  | [], _, _, _, p, _, h => by cases p <;> cases h
  | .step a _ :: l, _, _, _, p, _, h => by
    have : ∀ m (c : Cell0 π) (p : IP _ _ β), ∃ p' : IP _ _ β, adv (γ := γ) m c (p.andThen fun _ => .rej) = p'.andThen fun _ => .rej := fun m c p => by
      induction p with
      | send _ _ ih => exact ih m
      | coin _ k => exact ⟨k c, rfl⟩
      | _ => exact ⟨.rej, rfl⟩
    simp only [Run] at h ⊢; split_ifs at h ⊢
    · intro c x; obtain ⟨p', e⟩ := this _ c p; exact dead l _ _ _ p' _ (e ▸ h c x)
    · exact dead l _ _ _ p _ h
  | .seed _ :: l, _, _, _, p, _, h => fun x => dead l _ _ _ p _ (h x)
  | .qry .. :: l, _, _, _, p, _, h => fun w x y => by obtain ⟨k, e, -⟩ := h w x y; cases p <;> cases e
  | .ar _ :: _, _, _, _, _, _, h | .cap _ :: _, _, _, _, _, _, h | .stm _ :: _, _, _, _, _, _, h => h
/-- a check that the generator makes later -/
theorem tr_late {m} {P : Prop} {_ : Decidable P} {p} (h : Tr γ ρ sd j m p fun a b => R a b ∧ P) : Tr γ ρ sd j m (check P p) R := fun n l k o x y => by
  unfold check; split_ifs with c
  exacts [h n l k o x fun b r => y b r.1, dead _ _ _ _ p _ (h n l _ o x fun b r => (c r.2).elim)]
theorem tr_ck {P : Prop} {_ : Decidable P} {m p} (c : P) (h : Tr γ ρ sd j m p R) : Tr γ ρ sd j m (check P p) R := by rwa [check, if_pos c]
variable {s : NL} (md : s.md = 15)
include md
theorem tk_step {L b lag P} {f : LV × LV → GK α} (hb : b ≤ 64) (h : ∀ y m c, Got ρ L b y m c → TK γ ρ sd j (f y) (fun k => adv m c (P k)) R) : TK γ ρ sd j (s.step L b lag >>= f) P R := by
  have ml : s.ML = 16 := by simp [NL.ML, md]
  have cnt : ∀ z, ∀ n ≤ 16, ∀ t : Bool, (s.lanes 1 z n t).countP (· = none) = n + t.toNat ∧ ((s.lanes 1 z n t)[16]? = some none ↔ t) := fun z n l t => by
    simp only [NL.lanes, ml, NL.R]; interval_cases n <;> cases t <;> simp [List.range_succ]
  unfold NL.step; simp only [ml, bind_assoc, pure_bind, NL.R, List.range_eq_range']
  generalize hk : s.nblk L + lag = K
  have k1 : 0 < K ∧ L ≤ 16 * K := by simp only [NL.nblk, ml] at hk; omega
  generalize hF : (fun j => _ <$> NL.ev1 _ _ 1) = F
  have key : ∀ r i n bf l p o, i + r + 1 = K → let x := (List.range' i (r + 1)).mapM F n
      x.2.2.2 = [] ∧ (x.1.flatMap (·.1)).length = L - 16 * i ∧ ∃ v, (x.1.getLastD ([], [])).2 = vars v 25 ∧
      ((∀ (c : Cell0 π) m, bf ++ (cx π ρ).dl (x.1.flatMap (·.1)) <+: m → lanes c.1 = vals ρ v 25 → Run ρ sd o l x.2.1.1 j [] (adv m c p)) → Run (γ := γ) ρ sd o (x.2.2.1 ++ l) n.1 j bf p) := fun r => by
    have tk : ∀ v a b, (vars v (a + b + 25)).take a = vars v a ∧ (vars v (a + b + 25)).drop (a + b) = vars (v + (a + b)) 25 := fun v a b => by simp [vars, ← List.map_take, ← List.map_drop, List.take_range'_of_length_ge, add_assoc, show a + (b + 25) - (a + b) = 25 by omega]
    induction r with
    | zero =>
      intro i n bf l p o t; subst hF
      have c := cnt n.2 (min 16 (L - 16 * i)) (by omega) true
      simp only [zero_add, List.range'_one, List.mapM_cons, List.mapM_nil, show i + 1 = K from t, decide_true]
      refine ⟨rfl, by show (List.take _ _ ++ []).length = _; simp [NL.ev1, vars]; omega, _, (tk ..).2, fun u => (if_pos (c.2.mpr rfl)).mpr fun y w => ?_⟩
      rw [c.1] at w ⊢; rw [add_assoc]
      refine u y _ ((List.prefix_append_right_inj _).mpr ?_) w
      show (cx π ρ).dl (List.take _ (vars _ _) ++ []) <+: _
      rw [List.append_nil, (tk ..).1, Cx.dl_vars, vals, ← List.range'_append_1, List.map_append]; exact List.prefix_append ..
    | succ r ih =>
      intro i n bf l p o t
      have c := cnt n.2 (min 16 (L - 16 * i)) (by omega) false
      have e : F i n = ((vars n.1 (min 16 (L - 16 * i)), vars (n.1 + (min 16 (L - 16 * i) + 0)) 25), (n.1 + min 16 (L - 16 * i) + 25, n.2 + 1), [.step (s.lanes 1 n.2 (min 16 (L - 16 * i)) false) none], []) := by
        subst hF; simp only [decide_eq_false (show ¬ i + 1 = K by omega)]; exact Prod.ext (Prod.ext (tk _ _ 0).1 (tk _ _ 0).2) rfl
      obtain ⟨a1, a2, v, a3, a4⟩ := ih (i + 1) (F i n).2.1 (bf ++ vals ρ n.1 (min 16 (L - 16 * i))) l p o (by omega)
      have x : (List.range' i (r + 1 + 1)).mapM F n = (let y := (List.range' (i + 1) (r + 1)).mapM F (F i n).2.1; ((F i n).1 :: y.1, y.2.1, (F i n).2.2.1 ++ (y.2.2.1 ++ []), (F i n).2.2.2 ++ (y.2.2.2 ++ []))) := by
        rw [List.range'_succ, List.mapM_cons]; rfl
      rw [x]; generalize (List.range' (i + 1) (r + 1)).mapM F (F i n).2.1 = y at *
      rw [e] at a4 ⊢
      refine ⟨by simp [a1], by simp [a2, vars, -List.length_flatMap]; omega, v, ?_, fun u => (if_neg (by simp [c.2])).mpr ?_⟩
      · rw [← a3]; cases z : y.1; (rw [z] at a3; cases a3); simp [z]
      · rw [c.1, List.append_nil]; exact a4 fun c m w => u c m (by simpa [Cx.dl, ← Cx.dl_vars (C := cx π ρ), show ∀ a b, vals ρ a b = (cx π ρ).vals a b from fun _ _ => rfl] using w)
  intro n l k o x y
  obtain ⟨K, rfl⟩ : ∃ r, K = r + 1 := ⟨K - 1, by omega⟩
  obtain ⟨a1, a2, v, a3, a4⟩ := key K 0 n [] _ (P k) o (by omega)
  show Run _ _ _ (_ ++ _ ++ l) _ _ _ _; rw [List.append_assoc]
  refine a4 fun c m u w => ?_
  have G : Got ρ L 0 (((List.range' 0 (K + 1)).mapM F n).1.flatMap (·.1), (((List.range' 0 (K + 1)).mapM F n).1.getLastD ([], [])).2) m c := ⟨a2, u, ⟨v, a3, w⟩, nofun⟩
  have z : Q.apl _ ((cx π ρ).D (g _ 20)) 128 = 0 := (holds_app x).2.1 _ (.head _)
  refine h _ m c ⟨G.1, G.2, G.3, fun i t => ?_⟩ _ l k o (holds_app (a := [_]) (holds_app x).2).2 y
  have := Q.apl_bit (e (c.1 20)) i b (by omega)
  rw [show (cx π ρ).D (g _ 20) = _ from G.ln 20, KL.apl_eq, ← sum_subset (range_mono (show b ≤ 128 by omega)) fun i m n => by simp at m n; simp [mat, m, n.not_gt],
    sum_congr rfl fun i m => by simp at m; rw [show Array.getD _ i 0 = Q.of (2 ^ i) by simp [mat, m, show i < 128 by omega]], ← KL.apl_eq] at z
  rw [z, e, KL.q2_bit, if_pos (by omega), decide_eq_true t] at this
  exact (KL.q2_bit ..).trans ((if_pos (by omega)).trans (this.symm.trans BitVec.getLsbD_zero))
end TowerProofs.ReferenceVerifier.GeneratorTree
