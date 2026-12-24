import CommitFirst.RandomOracleHashLayer
import CommitFirst.CertifiedShapeInstance
import CommitFirst.CheckerFront
/-! The schedule of the checker follows the tree: decoders of messages, coins and tables; the leaf as a function of the transcript. -/
set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSectionVars false
open Polynomial Finset
namespace CommitFirst.ByteVerifier
open TerminalVerifier (F D4)
open SampledLists SampledLists.Pt SampledLists.BuiltInstances UniformProbability PinRoundKnowledge
attribute [local irreducible] Pr
def mL (m : Ln) (i : ℕ) : F := ⟨m[2 * i]!, m[2 * i + 1]!⟩
def syL (m : Ln) (n : ℕ) : A := tab n fun i => sv (Tx.h32 m[i / 2]! i)
def dPin (p : ℕ) (c : A) (j : Fin p) : F × F := ((c)[8 + 2 * j.1]!, (c)[9 + 2 * j.1]!)
def dGam (J : Type) (f : J → ℕ) (p b o : ℕ) (c : A) : (J → F) × (Fin b → F) := (fun j => (c)[o + f j]!, fun e => (c)[o + p + e.1]!)
def dPos (q n : ℕ) (c : A) (i : Fin q) : Fin (2 ^ n) := let x := (c)[1 + i.1 / 4]!; ⟨(Tx.h32 (if i.1 % 4 < 2 then x.lo else x.hi) i).toNat % 2 ^ n, Nat.mod_lt _ (by positivity)⟩
theorem bal_sel {J C : Type} [Fintype J] [DecidableEq J] [Fintype C] {n} {q : J → ℕ} (i : q.Injective) (h : ∀ j, q j < n) (e : (J → F) ≃ C) {d : A → C}
    (k : ∀ c : A, d c = e fun j => (c)[q j]!) : Bal fun x : Fin n → F => d (.ofFn x) := by
  have := (Bal.res (Y := F) (q := fun j => (⟨q j, h j⟩ : Fin n)) fun a b e => i (congrArg Fin.val e)).comp (.bij e.bijective)
  simpa [k, h] using this
theorem bal_pin (p) : Bal fun x : Fin (8 + 2 * p) → F => dPin p (.ofFn x) :=
  bal_sel (J := Fin p × Fin 2) (q := fun j => 8 + j.2 + 2 * j.1) (fun a b e => Prod.ext (Fin.ext (by dsimp only at e; omega)) (Fin.ext (by dsimp only at e; omega))) (fun j => by omega)
    ((Equiv.curry _ _ _).trans (.arrowCongr (.refl _) (finTwoArrowEquiv F))) fun _ => rfl
theorem bal_0 (n) : Bal fun x : Fin (8 + n) → F => (Array.ofFn x)[0]! :=
  bal_sel (J := Unit) (q := fun _ => 0) (fun _ _ _ => rfl) (fun _ => by omega) (.funUnique _ _) (d := (·[0]!)) fun _ => rfl
theorem bal_z (p b) : Bal fun x : Fin (8 + (p + b)) → F => ((Array.ofFn x)[0]!, dGam (Fin p) (·.1) p b 8 (.ofFn x)) :=
  bal_sel (J := Option (Fin p ⊕ Fin b)) (q := fun j => j.elim 0 (Sum.elim (8 + ·.1) (8 + p + ·.1)))
    (by rintro (_ | a | a) (_ | b | b) e <;> simp [Fin.ext_iff] at e ⊢ <;> omega) (by rintro (_ | a | a) <;> simp <;> omega)
    (Equiv.piOptionEquivProd.trans (.prodCongr (.refl _) (.sumArrowEquivProdArrow _ _ _))) (d := fun c => ((c)[0]!, dGam (Fin p) (·.1) p b 8 c)) fun _ => rfl
def ix2 (p p' : ℕ) : Fin p ⊕ Fin p' → ℕ := Sum.elim (·.1) (p + ·.1)
theorem bal_g (p p' b) : Bal fun (x : Fin (8 + 2 * (p + p' + b)) → F) (l : Fin 2) => dGam _ (ix2 p p') (p + p') b (8 + l * (p + p' + b)) (.ofFn x) :=
  bal_sel (J := Fin 2 × ((Fin p ⊕ Fin p') ⊕ Fin b)) (q := fun j => j.2.elim (8 + j.1 * (p + p' + b) + ix2 p p' ·) (8 + j.1 * (p + p' + b) + (p + p') + ·.1))
    (by rintro ⟨l, (a | a) | a⟩ ⟨k, (b | b) | b⟩ e <;> fin_cases l <;> fin_cases k <;> simp [Fin.ext_iff, ix2] at e ⊢ <;> omega)
    (by rintro ⟨l, (a | a) | a⟩ <;> fin_cases l <;> simp [ix2] <;> omega)
    ((Equiv.curry _ _ _).trans (.arrowCongr (.refl _) (.sumArrowEquivProdArrow _ _ _)))
    (d := fun c (l : Fin 2) => dGam _ (ix2 p p') (p + p') b (8 + l * (p + p' + b)) c) fun _ => rfl
theorem bal_pos {q n} (hq : q ≤ 28) (hn : n ≤ 32) : Bal fun x : Fin (8 + 0) → F => dPos q n (.ofFn x) := by
  have b1 : Function.Bijective fun (x : Fin (8 + 0) → F) (j : Fin (8 + 0) × Fin 128) => (x j.1).bit j.2 := (Fintype.bijective_iff_injective_and_card _).2
    ⟨fun x y e => funext fun j => TerminalVerifier.F.ext fun i h => congrFun e (j, ⟨i, h⟩), by simp only [Fintype.card_fun, cardF, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, ← pow_mul]⟩
  have b2 : Function.Bijective fun (x : Fin q → Fin (2 ^ n)) (j : Fin q × Fin n) => (x j.1).1.testBit j.2 := (Fintype.bijective_iff_injective_and_card _).2
    ⟨fun x y e => funext fun j => Fin.ext (Nat.eq_of_testBit_eq fun i => if h : i < n then congrFun e (j, ⟨i, h⟩) else by
      rw [Nat.testBit_lt_two_pow ((x j).2.trans_le (Nat.pow_le_pow_right two_pos (not_lt.1 h))), Nat.testBit_lt_two_pow ((y j).2.trans_le (Nat.pow_le_pow_right two_pos (not_lt.1 h)))]),
      by simp [← pow_mul, mul_comm]⟩
  have := ((Bal.bij b1).comp (Bal.res (q := fun j : Fin q × Fin n => ((⟨1 + j.1 / 4, by omega⟩, ⟨32 * (j.1 % 4) + j.2, by omega⟩) : Fin (8 + 0) × Fin 128))
    fun a b e => by simp only [Prod.ext_iff, Fin.ext_iff] at e ⊢; omega)).comp (.bij (Equiv.ofBijective _ b2).symm.bijective)
  convert this with x
  refine (Equiv.eq_symm_apply _).2 (funext fun ⟨i, b⟩ => ?_)
  have l : 1 + i.1 / 4 < 8 + 0 := by omega
  have := b.2
  simp only [Equiv.ofBijective_apply, dPos, Nat.testBit_mod_two_pow, b.2, decide_true, Bool.true_and, TerminalVerifier.F.bit_eq, Tx.h32, BitVec.getLsbD, UInt64.toNat_toBitVec,
    show (Array.ofFn x)[1 + i.1 / 4]! = x ⟨_, l⟩ by simp [l]]
  have m : ∀ y : UInt64, (y &&& 4294967295).toNat.testBit b = y.toNat.testBit b := fun y => by
    rw [UInt64.toNat_and, Nat.testBit_and, show UInt64.toNat 4294967295 = 2 ^ 32 - 1 from rfl, Nat.testBit_two_pow_sub_one, decide_eq_true (by omega), Bool.and_true]
  have r : ∀ y : UInt64, (y >>> 32).toNat.testBit b = y.toNat.testBit (32 + b) := fun y => by rw [UInt64.toNat_shiftRight, Nat.testBit_shiftRight]; rfl
  split_ifs <;> first | omega | (simp only [m, r]; congr 1; omega)

variable {Fs U X S0 : Type} [Field Fs] [Fintype Fs] [Algebra (ZMod 2) Fs] [Algebra Fs F] [IsScalarTower (ZMod 2) Fs F] [Fintype U] [DecidableEq U]
  {s : Sh} (E : Env Fs F U s) (pj : F → Fs)
/-- the table under the tops nm o, nm (o + 1), .. -/
noncomputable def dTb (o d r n : ℕ) (nm : ℕ → Tm) : Tb Fs (Fin n) (Fin r) := let c := fun x : Fin n => tb (nm (o + x.1 >>> d)) d (lanes r) x
  (fun x i => pj (cols ((c x).getD #[]) r)[i.1]!, fun x => (c x).isSome)
noncomputable def dPol (a : A) (o n : ℕ) : Fs[X] := ∑ e ∈ Finset.range n, pj a[o + e]! • XX Fs e
variable (front : X → Pt S0) (ck : S0 → Prop) (val : S0 → F) (W : S0 → Pl (Fin s.RD) s.mu s.J → U → F) (dX : Ln → X) (τ : Tr) (o : S0)
local notation "P" => E.t3 front ck val W
noncomputable def h1 (s : Sh) (τ : Tr) := dPol pj (syL τ.1.M[s.iZ]! (8 * s.J)) 0 (8 * s.J)
noncomputable def h2 (s : Sh) (τ : Tr) := dPol pj (syL τ.1.M[s.iP + 2]! (8 * s.J2 - 1)) 0 (8 * s.J2 - 1)
noncomputable def t1 : T3.C1 Fs F (Fin s.RD) (Fin s.p) (Fin s.p → F × F) (Fin s.n1) s.mu s.J :=
  ⟨dTb pj 1 s.d _ _ (τ.2 0), dPin _ τ.1.C[0]!, fun p => E.L1.B.wt (fun b => τ.1.c (s.iF + b) 0) (W o p), h1 pj s τ, τ.1.c (s.iZ) 0, dGam _ (·.1) s.p _ 8 τ.1.C[s.iZ]!⟩
noncomputable def dY (ζ : F) (h : Fs[X]) (m : Ln) := E.L2.el ζ fun c => if c + 1 < s.M2 then mL m c else aeval ζ h
variable (s) in
/-- pins, ze, ze' lie outside GF(2^64) -/
def Ref : Prop := (∀ j, (dPin s.p τ.1.C[0]! j).1 ∈ Aset F) ∧ (∀ j, (dPin s.pE τ.1.C[1]! j).1 ∈ Aset F) ∧ τ.1.c (s.iZ) 0 ∈ Aset F ∧
  (∀ j, (dPin s.pL τ.1.C[s.iZ + 1]! j).1 ∈ Aset F) ∧ τ.1.c (s.iP + 2) 0 ∈ Aset F
/-- the leaf of the tree at the transcript τ, o = the front's end -/
def leafT (cl : X → Prop → Prop → (((Pl (Fin s.RD) s.mu s.J → F) → Prop) → Prop) → Prop) : Prop :=
  let t := t1 E pj W τ o; let mE := dTb pj 0 s.d2 s.rE s.n2 (τ.2 1); let mL' := dTb pj 0 s.d2 s.rL s.n2 (τ.2 (s.iZ + 1))
  let ωE := dPin s.pE τ.1.C[1]!; let ωL := dPin s.pL τ.1.C[s.iZ + 1]!; let y : Fin s.pE ⊕ Fin s.pL → F := Sum.elim (mL τ.1.M[2]! ·) (mL τ.1.M[s.iZ + 2]! ·)
  let Q := dPos s.q _ τ.1.C[s.iZ + 2]!; let oq := fun u => (P).p1.ix (Q u); let gm := τ.1.c (s.iS) 0; let Ts := fun u : Fin s.q => mL τ.1.M[s.iS]! u
  let e := fun b : Fin s.nh => τ.1.c (s.iS + 1 + b) 0; let Bw := fun p => E.L2.B.wt ![τ.1.c s.iP 0, τ.1.c (s.iP + 1) 0] ((P).W2 t oq gm p)
  let ζ := τ.1.c (s.iP + 2) 0; let y' := dY E ζ (h2 pj s τ) τ.1.M[s.iP + 3]!; let c := fun l : Fin 2 => dGam _ (ix2 s.pE s.pL) s.np s.M2 (8 + l * (s.np + s.M2)) τ.1.C[s.iP + 3]!
  let z := fun l : Fin 2 => dPol pj (syL τ.1.M[s.iP + 4]! (2 * (4 * s.G2 - 1))) (l * (4 * s.G2 - 1)) (4 * s.G2 - 1); let Q2 := dPos s.q2 _ τ.1.C[s.iP + 4]!
  let v := fun i => Sum.elim (mE.1 i) (mL'.1 i)
  let ok := fun i => mE.2 i ∧ mL'.2 i ∧ ∀ k, (z k).eval ((P).p2.x i) = prj Fs (P).u0 (E.L2.Tv ((P).ξ2 ωE ωL) ((P).φ2 ωE ωL) y ζ (E.L2.psi Bw ζ) y' (c k) ((P).p2.x i) (v i))
  cl (dX τ.1.M[0]!) (ck o ∧ IsUnit (E.L1.el t.ζ t.c.2) ∧ (∀ u, (P).p1.rng (Q u)) ∧ (∀ β, e β ≠ 0) ∧ ∀ u, (P).p2.rng (Q2 u))
    (E.L1.ckh t.h (val o + ∑ b : Fin 7, (- (E.L1.B.fr ^ 2 ^ (b.rev : ℕ)) (mL τ.1.M[s.iF + b]! 0) + τ.1.c (s.iF + b) 0 * mL τ.1.M[s.iF + b]! 0)) ∧ (∀ u, t.tb.2 (oq u)) ∧
      ∑ u : Fin s.q, gm ^ ((u : ℕ) + 1) * Ts u + ∑ b, w6 (e b) (mL τ.1.M[s.iS + 1 + b]! ·) = (P).endv t oq gm e ∧
      E.L2.ckh (h2 pj s τ) ((P).v2 t oq gm Ts - (E.L2.B.fr ^ 2) (mL τ.1.M[s.iP]! s.mu) + τ.1.c s.iP 0 * mL τ.1.M[s.iP]! s.mu -
        (E.L2.B.fr ^ 1) (mL τ.1.M[s.iP + 1]! 0) + τ.1.c (s.iP + 1) 0 * mL τ.1.M[s.iP + 1]! 0) ∧
      E.L2.top ζ y' = aeval ζ (h2 pj s τ) ∧ (∀ k, (z k).degree < (P).κ2) ∧ ∀ u, ok ((P).p2.ix (Q2 u)))
    fun Wit => PinRoundKnowledge.Good (P).p2.x v (P).κ2 (P).a2 (E.L2.Wv (P).p2.x v ((P).ξ2 ωE ωL) ((P).φ2 ωE ωL) y ζ (E.L2.psi Bw ζ) y') ok
      fun π2 => (P).Got1 t Wit ((P).yof (E.L2.arr π2)) ((P).dG (E.L2.arr π2))
theorem Fol.at {ε α l i j} {t : Pt α} {Φ} (e : i = j) (h : Fol ε l j t Φ) : Fol ε l i t Φ := e ▸ h
set_option maxHeartbeats 200000 in
theorem walk_t3 (h : s.q ≤ 28 ∧ s.q2 ≤ 28 ∧ s.d + clog s.mt ≤ 32 ∧ s.d2 + clog s.mt2 ≤ 32) {Φ : X → Tr → S0 → Prop} (hf : ∀ x, Fol (1 / 2 ^ s.lam) s.fr 2 (front x) (Φ x)) (cl) :
    Fol (1 / 2 ^ s.lam) s.rounds 0 ((P).tree s.eps cl) fun τ a => Ref s τ → ∃ o, Φ (dX τ.1.M[0]!) τ o ∧ a = leafT E pj front ck val W dX τ o cl := by
  have e0 : (0 : ℚ) ≤ 1 / 2 ^ s.lam := by positivity
  have lb : ∀ g, s.lab g ≤ 1 / 2 ^ s.lam * 2 ^ g := fun g => by rw [Sh.lab]; exact le_of_eq (by ring)
  rw [show s.rounds = _ :: _ :: (s.fr ++ (.replicate 7 _ ++ _ :: _ :: _ :: _ :: (.replicate s.nh _ ++ ([_, _] ++ [_, _, _])))) by
    simp only [Sh.rounds, Sh.fr, List.append_assoc, List.cons_append, List.nil_append]; rfl]
  refine .round (fun m nm => (dX m, dTb pj 1 s.d _ _ nm)) _ (bal_pin _) (lb _) fun m0 n0 x0 => .at (j := 1) rfl ?_
  split; swap; · rename_i n; exact .dead e0 fun τ a r => (n (a.2.2 ▸ r.1)).elim
  refine .round (fun m nm => dTb pj 0 s.d2 _ _ nm) _ (bal_pin _) (lb _) fun m1 n1 x1 => .at (j := 2) rfl ?_
  split; swap; · rename_i n; exact .dead e0 fun τ a _ r => (n (a.2.2 ▸ r.2.1)).elim
  refine .free (fun m j => mL m j) fun yE => (hf _).bind fun o => .at (j := s.iF) (by simp [Sh.fr, Sh.iF, Sh.iC, Sh.iU, Sh.iT, Sh.iH, Sh.iE, Sh.iN]; omega) ?_
  refine (Fol.iter (lb _) (mL · 0) 7 _ _ (fun b x m => - (E.L1.B.fr ^ 2 ^ (b.rev : ℕ)) m + x * m) _ fun _ _ _ _ => by rw [sub_eq_add_neg, add_assoc]; rfl).bind fun f => ?_
  refine .at (j := s.iZ) rfl (.round (fun m _ => dPol pj (syL m (8 * s.J)) 0 (8 * s.J)) _ (bal_z _ _) (lb _) fun m2 n2 x2 => ?_)
  split; swap; · rename_i n; exact .dead e0 fun τ a _ _ _ _ _ r => (n (a.2.2 ▸ r.2.2.1)).elim
  refine .round (fun m nm => dTb pj 0 s.d2 _ _ nm) _ (bal_pin _) (lb _) fun m3 n3 x3 => .at (j := s.iZ + 2) rfl ?_
  split; swap; · rename_i n; exact .dead e0 fun τ a _ _ _ _ _ _ r => (n (a.2.2 ▸ r.2.2.2.1)).elim
  refine .round (fun m _ j => mL m j) _ (bal_pos h.1 h.2.2.1) (lb _) fun m4 n4 x4 => .at (j := s.iS) rfl <| .round (fun m _ j => mL m j) _ (bal_0 _) (lb _) fun m5 n5 x5 => ?_
  refine (Fol.iter (lb _) (fun m (j : Fin 6) => mL m j) _ _ _ (fun _ x m => w6 x m) _ fun _ _ _ _ => rfl).bind fun e => .at (j := s.iP) (by simp [Sh.iP]) ?_
  refine .round (fun m _ => mL m s.mu) _ (bal_0 _) (lb _) fun m6 n6 x6 => .round (fun m _ => mL m 0) _ (bal_0 _) (lb _) fun m7 n7 x7 => .at (j := s.iP + 2) rfl ?_
  refine .round (fun m _ => dPol pj (syL m (8 * s.J2 - 1)) 0 (8 * s.J2 - 1)) _ (bal_0 _) (lb _) fun m8 n8 x8 => .at (j := s.iP + 3) rfl ?_
  split; swap; · rename_i n; exact .dead e0 fun τ a _ _ _ _ _ _ _ _ _ _ _ _ r => (n (a.2.2 ▸ r.2.2.2.2)).elim
  refine .round (fun m _ => dY E _ (dPol pj (syL m8 (8 * s.J2 - 1)) 0 (8 * s.J2 - 1)) m) _ (bal_g _ _ _) (lb _) fun m9 n9 x9 => .at (j := s.iP + 4) rfl <|
    .round (fun m _ (l : Fin 2) => dPol pj (syL m (2 * (4 * s.G2 - 1))) (l * (4 * s.G2 - 1)) (4 * s.G2 - 1)) _ (bal_pos h.2.1 h.2.2.2) (lb _) fun m n x => .ret ?_
  obtain ⟨e1, e2⟩ := e; obtain ⟨f1, f2⟩ := f
  generalize Array.ofFn x0 = c0, Array.ofFn x1 = c1, Array.ofFn x2 = c2, Array.ofFn x3 = c3, Array.ofFn x4 = c4, Array.ofFn x5 = c5, Array.ofFn x6 = c6, Array.ofFn x7 = c7,
    Array.ofFn x8 = c8, Array.ofFn x = c
  rintro τ ⟨rfl, -, rfl⟩ ⟨rfl, -, h9⟩ ⟨rfl, -, rfl⟩ ⟨rfl, -, rfl⟩ ⟨rfl, -, rfl⟩ ⟨a, b⟩ ⟨rfl, -, rfl⟩ ⟨rfl, -, rfl⟩ ⟨-, rfl, rfl⟩ ⟨rfl, -, rfl⟩ ⟨c, d⟩ u rfl ⟨-, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ -
  obtain rfl := funext a; obtain rfl := funext c; dsimp only at b d; subst b d
  refine ⟨o, u, ?_⟩
  rw [leafT, h9]; rfl
end CommitFirst.ByteVerifier
#print axioms CommitFirst.ByteVerifier.walk_t3
