import ConcreteParameterSets
/-! The verifiers V and V' of Section B as functions of the hash, with the addresses of Section A. -/
open Finset BigOperators Sum
namespace AesLineSignature
open Line Line.Par OracleChains
set_option linter.unusedSectionVars false
variable {E Wd : Type} [Field E] [Field Wd] [Algebra B E] [CharP E 2] [CharP Wd 2] [Fintype E] [Fintype Wd]
  [DecidableEq Wd]

/-- a point of h: an address (τ, e, i, f) and twelve words -/
abbrev Point (Wd : Type) := ((Fin 16 × Fin 16 × Fin 256) × Fs) × (Fin 12 → Wd)
abbrev Lbl (Wd : Type) := (Wd × Wd) × Wd
def lw (b : Lbl Wd) (j : ℕ) : Wd := if j = 0 then b.1.1 else if j = 1 then b.1.2 else b.2
def ow (y : Out Wd) (j : ℕ) : Wd := if j = 0 then y.1.1 else if j = 1 then y.1.2 else if j = 2 then y.2.1 else y.2.2
def lab (y : Out Wd) : Lbl Wd := (y.1, y.2.1)

/-- level and index of a tree address, or the class of a chain address; other addresses get classes above 100 -/
def kind (a : Fin 16 × Fin 16 × Fin 256) : (Fin 10 × Fin 15 × Fin 256) ⊕ ℕ :=
  let τ := a.1.1; let e := a.2.1.1; let i := a.2.2.1
  let t (l j : ℕ) := inl (Fin.ofNat _ l, Fin.ofNat _ e, Fin.ofNat _ j)
  if e < 15 ∧ τ ≤ 5 then t τ i
  else if e < 15 ∧ τ = 15 ∧ 64 ≤ i ∧ i < 128 then t 6 (i - 64)
  else if e < 15 ∧ τ = 15 ∧ 16 ≤ i ∧ i < 32 then t 7 (i - 16)
  else if e < 15 ∧ τ = 15 ∧ 4 ≤ i ∧ i < 8 then t 8 (i - 4)
  else if e < 15 ∧ τ = 15 ∧ i = 1 then t 9 0
  else if e = 15 ∧ τ = 1 ∧ i < 7 then inr i
  else if e = 15 ∧ τ = 2 ∧ i = 0 then inr 7
  else if e = 15 ∧ τ = 3 ∧ i < 7 then inr (8 + i)
  else if e = 15 ∧ τ = 4 ∧ i = 0 then inr 15
  else if e = 15 ∧ τ = 5 ∧ i < 5 then inr (16 + i)
  else inr (100 + 4096 * τ + 256 * e + i)
lemma kind_inj : Function.Injective kind := by
  let t (τ e i : ℕ) : Fin 16 × Fin 16 × Fin 256 := (Fin.ofNat _ τ, Fin.ofNat _ e, Fin.ofNat _ i)
  exact Function.LeftInverse.injective (g := Sum.elim
    (fun a => if a.1.1 ≤ 5 then t a.1 a.2.1 a.2.2 else t 15 a.2.1 (4 ^ (9 - a.1.1) + a.2.2))
    fun n => if n < 7 then t 1 15 n else if n = 7 then t 2 15 0 else if n < 15 then t 3 15 (n - 8)
      else if n = 15 then t 4 15 0 else if n < 21 then t 5 15 (n - 16)
      else t ((n - 100) / 4096) ((n - 100) / 256) (n - 100))
    fun a => by
      obtain ⟨⟨τ, _⟩, ⟨e, _⟩, ⟨i, _⟩⟩ := a
      simp only [kind]
      split_ifs <;> simp only [Sum.elim_inl, Sum.elim_inr, t, Fin.val_ofNat] <;> split_ifs <;>
        simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_ofNat, Nat.reduceMod, Nat.reduceSub, Nat.reducePow] <;> omega
def dec (z : Point Wd) : Pt Wd := (kind z.1.1).map (fun a => (z.1.2, a, z.2))
  fun n => (n, ((z.2 0, z.2 1), z.2 2, z.2 3), z.1.2, fun j => z.2 (j.natAdd 4))
lemma dec_inj : Function.Injective (dec (Wd := Wd)) := by
  rintro ⟨⟨a, f⟩, w⟩ ⟨⟨a', f'⟩, w'⟩ h
  simp only [dec] at h
  cases e : kind a <;> cases e' : kind a' <;> simp only [e, e', Sum.map_inl, Sum.map_inr, inl.injEq, inr.injEq,
    Prod.mk.injEq, reduceCtorEq] at h
  · rw [kind_inj (e.trans (h.2.1 ▸ e'.symm)), h.1, h.2.2]
  · obtain ⟨h0, ⟨⟨a0, a1⟩, a2, a3⟩, h1, h2⟩ := h
    rw [kind_inj (e.trans (h0 ▸ e'.symm)), h1]
    refine congrArg _ (funext (Fin.addCases (m := 4) (n := 8) (fun j => ?_) (congrFun h2)))
    fin_cases j
    exacts [a0, a1, a2, a3]

variable (h : Point Wd → Out Wd)
section chain
variable (τ : Fin 16) (f : Fs) (st : Out Wd) (w : ℕ → Wd)
def cpt (s : Out Wd) (i : ℕ) : Point Wd :=
  (((τ, 15, Fin.ofNat _ i), f), fun j => if j.1 < 4 then ow s j else w (8 * i + (j - 4)))
/-- the first n calls of the chain on the words w, newest first -/
def chain : ℕ → List (Dat Wd × Out Wd)
  | 0 => []
  | n + 1 => ((f, fun j => w (8 * n + j)), h (cpt τ f w (top st (chain n)) n)) :: chain n
def cpts (n : ℕ) : List (Point Wd) := (List.range n).map fun i => cpt τ f w (top st (chain h τ f st w i)) i
lemma chain_len (n) : (chain h τ f st w n).length = n := by induction n <;> simp [chain, *]
lemma chain_data (n) : ((chain h τ f st w n).map (·.1)).reverse =
    (List.range n).map fun i => (f, fun j : Fin 8 => w (8 * i + j)) := by
  induction n <;> simp_all [chain, List.range_succ]
lemma wd_chain {n k} (hk : k < 8 * n) : wd ((chain h τ f st w n).map (·.1)) k = w k := by
  rw [wd, chain_data, List.getElem?_map, List.getElem?_range (by omega)]
  simp [Fin.ofNat, Nat.div_add_mod]
lemma top_append (ak : Out Wd) (l l0 : List (Dat Wd × Out Wd)) : top ak (l ++ l0) = top (top ak l0) l := by
  cases l <;> rfl
lemma Ch_chain {D : List (Point Wd × Out Wd)} {ak l0} (c : Ch (D.map (Prod.map dec id)) ak l0) (n)
    (hk : ∀ i < n, kind (τ, 15, Fin.ofNat _ i) = inr (l0.length + i))
    (hD : ∀ z ∈ cpts h τ f (top ak l0) w n, (z, h z) ∈ D) :
    Ch (D.map (Prod.map dec id)) ak (chain h τ f (top ak l0) w n ++ l0) := by
  induction n with
  | zero => exact c
  | succ n ih =>
    simp only [cpts, List.range_succ, List.map_append, List.mem_append, or_imp, forall_and] at hD
    refine .cons (ih (fun i hi => hk i (by omega)) hD.1) (List.mem_map.2 ⟨_, hD.2 _ List.mem_cons_self, ?_⟩)
    simp only [Prod.map, dec, cpt, hk n (by omega)]
    simp [top_append, chain_len, add_comm, ow]
end chain

/-- a signature: contents, salts, siblings, R, A_0 .. A_3, the counters, x and f -/
structure Sig (Wd : Type) where
  v : Fin 15 → Fin 52 → Wd
  salt : Fin 15 → Fin 3 → Wd
  sib : Fin 15 → Fin 4 → Fin 3 → Lbl Wd
  R : Fin 4 → Wd
  A : Fin 8 → Wd
  n2 : Wd
  n3 : Wd
  x : Fin 15 → B
  f : Fs
/-- words, followed by zeros -/
def pad {n : ℕ} (v : Fin n → Wd) (k : ℕ) : Wd := if h : k < n then v ⟨k, h⟩ else 0

section path
variable (f : Fs) (e : Fin 15) (x : Fin 256) (v : Fin 52 → Wd) (s : Fin 3 → Wd) (sib : Fin 4 → Fin 3 → Lbl Wd)
def adr (l : ℕ) : (Fin 16 × Fin 16 × Fin 256) × Fs :=
  (if l ≤ 5 then (Fin.ofNat _ l, e.castSucc, x) else (15, e.castSucc, Fin.ofNat _ ((256 + x) / 4 ^ (l - 5))), f)
/-- the input of the hash call at level l of a path -/
def pin : ℕ → Fin 12 → Wd
  | 0 => fun j => if j.1 < 3 then pad s j else pad v (j - 3)
  | l + 1 => fun j =>
    let b := lab (h (adr f e x l, pin l))
    let d := x.1 / 4 ^ (l - 5) % 4
    if l < 5 then if j.1 < 3 then lw b j else pad v (9 * (l + 1) + (j - 3))
    else lw (if j.1 / 3 = d then b else
      sib (Fin.ofNat _ (l - 5)) (Fin.ofNat _ (if j.1 / 3 < d then j.1 / 3 else j.1 / 3 - 1))) (j.1 % 3)
def rootOf : Lbl Wd := lab (h (adr f e x 9, pin h f e x v s sib 9))
def ppts : List (Point Wd) := (List.range 10).map fun l => (adr f e x l, pin h f e x v s sib l)
noncomputable def blocks : ℕ → List (Fin 9 → Wd)
  | 0 => []
  | l + 1 => (tree192 Wd).ext l (pin h f e x v s sib l) (blocks l)

lemma mem_sel {Fs Ad Pay Y Dat : Type} {D : List (((Fs × Ad × Pay) ⊕ (ℕ × Y × Dat)) × Y)} {f z y}
    (m : (inl (f, z), y) ∈ D) : (inl z, y) ∈ sel f D := by
  induction D with
  | nil => simp at m
  | cons a D ih =>
    rcases List.mem_cons.1 m with rfl | m'
    · simp [sel]
    · obtain ⟨a | a, _⟩ := a <;> rw [sel]
      · split_ifs
        exacts [List.mem_cons_of_mem _ (ih m'), ih m']
      · exact ih m'
lemma kind_adr : ∀ l < 10, ∀ (e : Fin 15) (x : Fin 256), kind (adr 0 e x l).1 =
    inl (Fin.ofNat _ l, e, Fin.ofNat _ (x / 4 ^ (l - 5))) := by decide +kernel
lemma Op_path {D : List (Point Wd × Out Wd)} (hD : ∀ z ∈ ppts h f e x v s sib, (z, h z) ∈ D) (l) (hl : l < 10)
    (r : Fin 10 × Fin 15 × Fin 256 → Lbl Wd)
    (hr : lab (h (adr f e x l, pin h f e x v s sib l)) = r ((tree192 Wd).ad (e, x) l)) :
    (tree192 Wd).Op (sel f (D.map (Prod.map dec id))) ∅ (e, x) (l + 1) r (blocks h f e x v s sib (l + 1)) := by
  have a : ∀ l < 10, (tree192 Wd).ad (e, x) l = (Fin.ofNat _ l, e, Fin.ofNat _ (x / 4 ^ (l - 5))) := fun l hl => by
    have := Nat.div_le_self x (4 ^ (l - 5))
    simp only [tree192, tr, Fin.ofNat, Prod.mk.injEq, Fin.mk.injEq, true_and]
    generalize x.1 / 4 ^ (l - 5) = t at *
    omega
  have m : ∀ l < 10, (inl ((tree192 Wd).ad (e, x) l, pin h f e x v s sib l), h (adr f e x l, pin h f e x v s sib l)) ∈
      sel f (D.map (Prod.map dec id)) := fun l hl =>
    mem_sel (List.mem_map.2 ⟨_, hD _ (List.mem_map.2 ⟨l, List.mem_range.2 hl, rfl⟩), by
      have := kind_adr l hl e x
      simp only [adr] at this
      simp only [Prod.map, dec, adr, this, a l hl, Sum.map_inl, id]⟩)
  induction l generalizing r with
  | zero => exact .step (m 0 hl) hr (.zero _)
  | succ l ih =>
    refine .step (m _ hl) hr (ih (by omega) _ ?_)
    rw [a l (by omega)]
    have : x.1 / 4 ^ (l - 5) < 256 := (Nat.div_le_self _ _).trans_lt x.2
    simp only [tree192, tr, pin, Fin.ofNat, Nat.mod_eq_of_lt this, Nat.mod_eq_of_lt (show l < 10 by omega)]
    generalize lab (h _) = b
    have : x.1 / 4 ^ (l - 5) % 4 < 4 := Nat.mod_lt _ (by decide)
    generalize x.1 / 4 ^ (l - 5) % 4 = d at *
    by_cases q : l < 5
    · simp [q, lw]
    · interval_cases d <;> simp [q, lw]
end path

namespace Env
variable (η : Env E Wd)
lemma asm_blocks (f e x v s sib) : η.asm (blocks h f e x v s sib 10) = η.cont (pad v) := by
  refine congrArg η.cont (funext fun n => ?_)
  have : (blocks h f e x v s sib 10).reverse = (List.range 6).map fun l (j : Fin 9) => pad v (9 * l + j) := by
    simp [blocks, Tr.ext, tree192, tr, List.range_succ, funext_iff, Fin.forall_fin_succ, pin, Fin.ofNat]
  rw [this, List.getElem?_map]
  by_cases q : n < 54
  · rw [List.getElem?_range (by omega)]; simp [Fin.ofNat, Nat.div_add_mod]
  · rw [List.getElem?_eq_none (by simp; omega), pad, dif_neg (by omega)]; rfl

variable (κ : Fin 10 → E) (ak : Out Wd) (m : Fin 4 → Wd) (σ : Sig Wd)
def w1 (n : ℕ) : Wd := if n < 4 then pad m n else if q : (n - 4) / 3 < 15 then
  let e := ⟨_, q⟩; lw (rootOf h σ.f e (σ.x e) (σ.v e) (σ.salt e) (σ.sib e)) ((n - 4) % 3) else 0
def l1 := chain h 1 σ.f ak (w1 h m σ) 7
def w2 (n : ℕ) : Wd := if n = 4 then σ.n2 else pad σ.R n
def l2 := chain h 2 0 (top ak (l1 h ak m σ)) (w2 σ) 1
def ch1 := top ak (l1 h ak m σ)
def ch2 := top ak (l2 h ak m σ)
/-- the element of E in words n and n + 1 -/
def pair (w : ℕ → Wd) (n : ℕ) : E := η.pr (w n, w (n + 1))
def conts (e : Fin 15) := η.cont (pad (σ.v e))
def ψ : E := η.pr (ch2 h ak m σ).1
def Δ : E := η.S.Dx σ.x
/-- G on the words of a content: μ is in words 8 to 11, and Y_1, .., Y_24 are the other pairs in order -/
def Gw (g : E × E) (w : ℕ → Wd) : E × E :=
  let Y (k : ℕ) := η.pair w (if k < 4 then 2 * k else 2 * k + 4)
  (η.pair w 8 + ∑ k : Fin 24, g.1 ^ (k.1 + 1) * Y k, η.pair w 10 + ∑ k : Fin 24, g.2 ^ (k.1 + 1) * Y k)
lemma Gw_eq (g w) : η.Gw g w = η.S.G g (η.cont w) := by
  have p : ∀ a, pk η.be (η.un a) = a := fun a =>
    (sum_congr rfl fun j _ => by rw [Algebra.smul_def, mul_comm]).trans (η.be_un a)
  have y : ∀ k : Fin 24, η.S.Y (η.cont w).1 k = η.pair w (if k.1 < 4 then 2 * k else 2 * k + 4) := fun k => by
    fin_cases k <;> first | exact p _ | rfl
  rw [G_apply]
  exact Prod.ext (congrArg (η.pair w 8 + ·) (sum_congr rfl fun k _ => congrArg (g.1 ^ (k.1 + 1) * ·) (y k).symm))
    (congrArg (η.pair w 10 + ·) (sum_congr rfl fun k _ => congrArg (g.2 ^ (k.1 + 1) * ·) (y k).symm))
def P (e : Fin 15) : Lbl Wd := η.G' (lab (ch2 h ak m σ))
  (η.Gw (η.pr (ch1 h ak m σ).1, η.pr (ch1 h ak m σ).2) (pad (σ.v e)) +
    σ.x e • (η.pair (pad σ.R) 0, η.pair (pad σ.R) 2))
variable (z : E)
/-- A_4, from the value z that stands for Z -/
def A4 : E := z + ∑ i : Fin 4, η.pair (pad σ.A) (2 * i) * η.Δ σ ^ (16 - 2 ^ i.1)
def w3 (n : ℕ) : Wd :=
  if q : n / 3 < 15 then lw (η.P h ak m σ ⟨_, q⟩) (n % 3) else if n < 53 then pad σ.A (n - 45)
  else if n = 53 then (η.pr.symm (η.A4 σ z)).1 else if n = 54 then (η.pr.symm (η.A4 σ z)).2
  else if n = 55 then σ.n3 else 0
def l3 := chain h 3 0 (ch2 h ak m σ) (η.w3 h ak m σ z) 7
def ch3 := top ak (η.l3 h ak m σ z)
/-- the checks common to V and V': ch_2 and ch_3 are good, and ch_3 gives x -/
def Run : Prop := ((ch2 h ak m σ).2.2 ∈ η.low 6 ∧ η.ψ h ak m σ ≠ 0) ∧
  η.raw (η.ch3 h ak m σ z).1 = (σ.x, 0) ∧ (η.ch3 h ak m σ z).2.1 ∈ η.low 4 ∧ σ.x ≠ 0
def paths : List (Point Wd) :=
  (List.finRange 15).flatMap fun e => ppts h σ.f e (σ.x e) (σ.v e) (σ.salt e) (σ.sib e)
def chains : List (Point Wd) := cpts h 1 σ.f ak (w1 h m σ) 7 ++ cpts h 2 0 (ch1 h ak m σ) (w2 σ) 1 ++
  cpts h 3 0 (ch2 h ak m σ) (η.w3 h ak m σ z) 7

def Zv : E := Z (rel _ _ η.G' η.hG' κ : Rel η.S) (η.ψ h ak m σ ^ 2 ^ 4)
  (η.S.mB (η.conts σ)) (η.S.mM (η.conts σ)) (η.Δ σ)
/-- **the verifier V** -/
def V : Prop := η.Run h ak m σ (η.Zv h κ ak m σ)

structure Hint (E Wd : Type) where
  o' : E
  o : Fin 8 → Wd
  y : Fin 36 → Wd
  n4 : Fs
variable (a : Hint E Wd)
def Zh : E := Z' η.be κ (η.ψ h ak m σ) (η.Δ σ) (η.S.mM (η.conts σ)) a.o' fun i => η.pair (pad a.o) (2 * i)
def l4 := chain h 4 a.n4 (η.ch3 h ak m σ (η.Zh h κ ak m σ a)) (pad a.o) 1
def ch4 := top ak (η.l4 h κ ak m σ a)
def l5 := chain h 5 0 (η.ch4 h κ ak m σ a) (pad a.y) 5
def ch5 := top ak (η.l5 h κ ak m σ a)
/-- **the folded verifier V'** -/
def V' : Prop := η.Run h ak m σ (η.Zh h κ ak m σ a) ∧ (η.ch4 h κ ak m σ a).2.2 ∈ η.low 5 ∧
  (η.ch5 h κ ak m σ a).2.2 ∈ η.low 7 ∧
  let χ := η.pr (η.ch4 h κ ak m σ a).1
  let ω := η.pr (η.ch5 h κ ak m σ a).1 ^ 2 ^ 32
  (Hc (η.ψ h ak m σ) χ a.o' (fun i => η.pair (pad a.o) (2 * i)) fun k => η.pair (pad a.y) (2 * (k - 1))).eval ω =
    (Hs η.be (η.ψ h ak m σ) (η.Δ σ) (η.S.mB (η.conts σ)) χ).eval ω
def chains' : List (Point Wd) := η.chains h ak m σ (η.Zh h κ ak m σ a) ++
  cpts h 4 a.n4 (η.ch3 h ak m σ (η.Zh h κ ak m σ a)) (pad a.o) 1 ++ cpts h 5 0 (η.ch4 h κ ak m σ a) (pad a.y) 5

/-- V reads h at 165 points of the trees and chains, and V' at 171; the public key takes three more calls -/
theorem calls : (paths h σ).length + (η.chains h ak m σ z).length = 165 ∧
    (paths h σ).length + (η.chains' h κ ak m σ a).length = 171 := by
  simp [paths, chains, chains', cpts, ppts, List.length_flatMap]
end Env
end AesLineSignature
