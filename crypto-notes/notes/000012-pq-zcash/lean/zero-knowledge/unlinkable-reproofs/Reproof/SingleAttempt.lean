import Reproof.FreezingAndKeyedLeaf
/-! One attempt: distance to the ideal attempt; the ideal record is free of w. -/
open Finset Classical
noncomputable section
namespace Reproofs
open Law
variable {X W Ω Msg C J A V Z P : Type} [AddCommGroup A] [AddCommGroup V] [Fintype A] [Fintype J]
  (I : IOP X W Ω Msg C J A) (K : Compiler X Msg C J A V Z P)

/-- draw a salt s and hash (u + T s, s) -/
def Compiler.seal (x : X) (T : V →+ A) (j : J) (u : A) : Law (Z × V) :=
  K.salt.map fun s => (K.h x j (u + T s, s), s)

/-- the first i rounds; each shift and salt is drawn in the round that uses it -/
def rounds (sl : J → A → Law (Z × V)) (x : X) (w : W) (T : V →+ A) (r : Ω) :
    ℕ → Law (St Msg C J A V Z)
  | 0 => pure ⟨[], [], [], fun _ => none⟩
  | i + 1 => do
    let st ← rounds sl x w T r i
    let k ← K.shift
    let cell ← pi fun j =>
      if I.rnd j = i then (sl j (I.leaf x w r st.c j + k)).map some else pure (st.cell j)
    let m := I.msg x w r st.c :: st.m
    pure ⟨k :: st.k, m,
      K.H x T (k :: st.k) m (digests cell) (salts (I.opened x m st.c) cell) :: st.c, cell⟩

omit [Fintype A] [Fintype J] in
theorem exec_loc (x w T r) {k k' : ℕ → A} {s s' : J → V} : ∀ i, (∀ a < i, k a = k' a) →
    (∀ j, I.rnd j < i → s j = s' j) → exec I K x w T r k s i = exec I K x w T r k' s' i
  | 0, _, _ => rfl
  | i + 1, hk, hs => by
    have e : ∀ st : St Msg C J A V Z, (fun j => if I.rnd j = i then
        some (K.h x j (I.leaf x w r st.c j + k' i + T (s j), s j), s j) else st.cell j)
        = fun j => if I.rnd j = i then
        some (K.h x j (I.leaf x w r st.c j + k' i + T (s' j), s' j), s' j) else st.cell j := by
      intro st; funext j; split_ifs with c
      · rw [hs j (by omega)]
      · rfl
    simp only [exec, exec_loc x w T r i (fun a h => hk a (by omega)) fun j h => hs j (by omega),
      hk i (by omega), e]

omit [Fintype A] in
/-- drawing each shift and salt in the round that uses it gives the same law -/
theorem rounds_eq (x w T r) : ∀ i, i ≤ I.n → ∀ f, (rounds I K (K.seal x T) x w T r i).E f
    = (pi fun _ : Fin I.n => K.shift).E fun k => (pi fun _ : J => K.salt).E fun s =>
      f (exec I K x w T r (fun i => if h : i < I.n then k ⟨i, h⟩ else 0) s i)
  | 0, _, f => by simp [rounds, exec]
  | i + 1, hi, f => by
    have e : ∀ (st : St Msg C J A V Z) k, (pi fun j => if I.rnd j = i then
          (K.seal x T j (I.leaf x w r st.c j + k)).map some else ret (st.cell j))
        = (pi fun _ : J => K.salt).map fun s j => if I.rnd j = i then
          some (K.h x j (I.leaf x w r st.c j + k + T (s j), s j), s j) else st.cell j := by
      intro st k
      rw [← pi_map (fun _ => K.salt) fun j s => if I.rnd j = i then
        some (K.h x j (I.leaf x w r st.c j + k + T s, s), s) else st.cell j]
      congr 1; funext j
      exact ext_E fun g => by by_cases c : I.rnd j = i <;> simp [c, Compiler.seal]
    simp only [rounds, bind_eq, pure_eq, E_bind, E_ret, e, E_map]
    rw [rounds_eq x w T r i (by omega)]
    symm
    rw [resample _ fun a : Fin I.n => (a : ℕ) < i]
    refine E_congr _ fun k => ?_
    rw [E_comm, resample _ fun j => I.rnd j < i]
    refine E_congr _ fun s => ?_
    rw [E_comm, ← E_pi_coord (fun _ : Fin I.n => K.shift) ⟨i, hi⟩]
    refine E_congr _ fun k' => E_congr _ fun s' => congrArg f ?_
    have hi' : i < I.n := hi
    have c : ∀ st : St Msg C J A V Z, (fun j => if I.rnd j = i then some (K.h x j (I.leaf x w r st.c j
          + k' ⟨i, hi⟩ + T (@ite _ (I.rnd j < i) (propDecidable _) (s j) (s' j)),
          @ite _ (I.rnd j < i) (propDecidable _) (s j) (s' j)),
          @ite _ (I.rnd j < i) (propDecidable _) (s j) (s' j)) else st.cell j)
        = fun j => if I.rnd j = i then some (K.h x j (I.leaf x w r st.c j + k' ⟨i, hi⟩ + T (s' j),
          s' j), s' j) else st.cell j := by
      intro st; funext j
      by_cases c : I.rnd j = i <;> simp [c]
    simp only [exec]
    rw [exec_loc I K x w T r (k' := fun i => if h : i < I.n then k ⟨i, h⟩ else 0) (s' := s) i
      (fun a h => by simp [h]) fun j h => by simp [h]]
    simp only [hi', dite_true, lt_irrefl, ite_false, c]

omit [Fintype A] in
theorem attemptT_eq (T x w) : attemptT I K T x w = (I.coins x w).bind fun r =>
    (rounds I K (K.seal x T) x w T r I.n).bind fun st => ret (record I K x T st) :=
  ext_E fun f => by
    simp only [attemptT, attemptS, bind_eq, pure_eq, E_bind, E_ret, rounds_eq I K x w T _ _ le_rfl]

/-- ideal digest, and a table of salts, one for each possible leaf value -/
def idealTab (x : X) (T : V →+ A) (j : J) : Law (Z × (A → V)) :=
  (meanLaw K.salt (K.h x j)).bind fun d =>
    (pi fun u => K.salt.cond (fun s => K.h x j (u + T s, s)) d).map fun σ => (d, σ)
def idealSeal (x : X) (T : V →+ A) (j : J) (u : A) : Law (Z × V) :=
  (idealTab K x T j).map fun t => (t.1, t.2 u)

omit [Fintype J] in
theorem seal_dv (x : X) (T : V →+ A) (j : J) (u : A) : DV (K.seal x T j u) (idealSeal K x T j u)
    (chi2 (leafLaw K.salt (K.h x j) T u) (meanLaw K.salt (K.h x j))) := by
  have e : idealSeal K x T j u = (meanLaw K.salt (K.h x j)).bind fun d =>
      (K.salt.cond (fun s => K.h x j (u + T s, s)) d).map fun s => (d, s) := by
    refine ext_E fun f => ?_
    simp only [idealSeal, idealTab, E_map, E_bind]
    exact E_congr _ fun d => E_pi_coord (A := fun _ => V)
      (fun u => K.salt.cond (fun s => K.h x j (u + T s, s)) d) u fun s => f (d, s)
  rw [e, Compiler.seal, disint]
  exact (DV.of_chi2 (leaf_ac _ _ T u)).bindL _

omit [Fintype A] in
theorem rounds_dv {sl sl' : J → A → Law (Z × V)} {e : J → A → ℝ}
    (h : ∀ j u, DV (sl j u) (sl' j u) (e j u)) (x w T r) (i : ℕ) :
    DV (rounds I K sl x w T r i) (rounds I K sl' x w T r i)
      (∑ i' ∈ range i, (rounds I K sl x w T r i').E fun st => K.shift.E fun k =>
        ∑ j, if I.rnd j = i' then e j (I.leaf x w r st.c j + k) else 0) := by
  induction i with
  | zero => simp only [rounds, range_zero, sum_empty]; exact DV.refl _
  | succ i ih =>
    rw [sum_range_succ]
    simp only [rounds, bind_eq, pure_eq]
    refine ih.bind fun st _ => DV.bindR _ fun k _ => DV.bindL (DV.pi fun j => ?_) _
    by_cases c : I.rnd j = i
    · simp only [c, ite_true]; exact (h j _).map _
    · simp only [c, ite_false]; exact DV.refl _

/-- in the real run, given T, each hashed value u_j is uniform -/
def UnifLeaf : Prop := ∀ x w, I.R x w → ∀ T j (g : A → ℝ),
  ((I.coins x w).E fun r => (rounds I K (K.seal x T) x w T r (I.rnd j)).E fun st =>
    K.shift.E fun k => g (I.leaf x w r st.c j + k)) = (unif A).E g

theorem unifLeaf_shift (h : K.shift = unif A) : UnifLeaf I K := by
  intro x w _ T j g; simp only [h, E_unif_add, E_const]

def idealT (T : V →+ A) (x : X) (w : W) : Law (Rec Msg C J A V Z) :=
  (I.coins x w).bind fun r =>
    (rounds I K (idealSeal K x T) x w T r I.n).bind fun st => ret (record I K x T st)

/-- δ_j(T) -/
def del (ϖ : Law V) (h : A × V → Z) (T : V →+ A) : ℝ :=
  (unif A).E fun u => chi2 (leafLaw ϖ h T u) (meanLaw ϖ h)

theorem del_nonneg (ϖ : Law V) (h : A × V → Z) (T : V →+ A) : 0 ≤ del ϖ h T :=
  E_nonneg _ fun u => (DV.of_chi2 (leaf_ac ϖ h T u)).nonneg

theorem attempt_dv (hU : UnifLeaf I K) {x w} (hw : I.R x w) (T : V →+ A) :
    DV (attemptT I K T x w) (idealT I K T x w) (∑ j, del K.salt (K.h x j) T) := by
  simp only [attemptT_eq, idealT]
  refine (DV.bindR _ fun r _ => (rounds_dv I K (seal_dv K x T) x w T r I.n).bindL _).mono ?_
  simp only [E_sum]
  rw [sum_comm]
  refine sum_le_sum fun j _ => ?_
  refine le_trans (sum_le_sum (g := fun i' => if I.rnd j = i' then del K.salt (K.h x j) T else 0)
    fun i' _ => ?_) ?_
  · by_cases c : I.rnd j = i'
    · subst c; simp only [ite_true]
      exact (hU x w hw T j fun u => chi2 (leafLaw K.salt (K.h x j) T u) (meanLaw _ _)).le
    · simp [c]
  · rw [sum_ite_eq]; split_ifs
    · exact le_rfl
    · exact del_nonneg _ _ _

abbrev Dr (J A V Z : Type) := A × (J → Z × (A → V))
def draws {β : Type} (ν : Law β) : ℕ → Law (List β)
  | 0 => ret []
  | i + 1 => (draws ν i).bind fun l => ν.map fun b => b :: l
theorem draws_len {β : Type} (ν : Law β) (i : ℕ) : ∀ l, (draws ν i).w l ≠ 0 → l.length = i := by
  induction i with
  | zero => intro l h; rw [← supp_ret h]; rfl
  | succ i ih =>
    intro l h
    obtain ⟨l', h1, h2⟩ := supp_bind h
    obtain ⟨b, -, rfl⟩ := supp_map h2
    simp [ih l' h1]

def fold (x : X) (w : W) (T : V →+ A) (r : Ω) : List (Dr J A V Z) → St Msg C J A V Z
  | [] => ⟨[], [], [], fun _ => none⟩
  | ϱ :: l =>
    let st := fold x w T r l
    let cell := fun j => if I.rnd j = l.length then
      some ((ϱ.2 j).1, (ϱ.2 j).2 (I.leaf x w r st.c j + ϱ.1)) else st.cell j
    let m := I.msg x w r st.c :: st.m
    ⟨ϱ.1 :: st.k, m,
      K.H x T (ϱ.1 :: st.k) m (digests cell) (salts (I.opened x m st.c) cell) :: st.c, cell⟩

def nu (x : X) (T : V →+ A) : Law (Dr J A V Z) :=
  K.shift.bind fun k => (pi fun j => idealTab K x T j).map fun ξ => (k, ξ)

theorem rounds_ideal (x w T r) (i : ℕ) :
    rounds I K (idealSeal K x T) x w T r i = (draws (nu K x T) i).map (fold I K x w T r) := by
  induction i with
  | zero => exact ext_E fun f => by simp [rounds, draws, fold]
  | succ i ih =>
    refine ext_E fun f => ?_
    simp only [rounds, draws, ih, bind_eq, pure_eq, E_bind, E_map, E_ret]
    refine E_congr' _ fun l hl => ?_
    have hl := draws_len _ _ l hl
    simp only [nu, E_bind, E_map]
    refine E_congr _ fun k => ?_
    have e : (fun j => if I.rnd j = i then
          (idealSeal K x T j (I.leaf x w r (fold I K x w T r l).c j + k)).map some
        else ret ((fold I K x w T r l).cell j))
        = fun j => (idealTab K x T j).map fun t => if I.rnd j = i then
          some (t.1, t.2 (I.leaf x w r (fold I K x w T r l).c j + k))
        else (fold I K x w T r l).cell j := by
      funext j
      refine ext_E fun g => ?_
      by_cases c : I.rnd j = i <;> simp [c, idealSeal]
    rw [e, pi_map, E_map]
    simp only [fold, hl]

omit [AddCommGroup V] [Fintype A] [Fintype J] in
def tab : List (Dr J A V Z) → J → Option (Z × (A → V))
  | [], _ => none
  | ϱ :: l, j => if I.rnd j = l.length then some ((ϱ.2 j).1, fun a => (ϱ.2 j).2 (a + ϱ.1))
      else tab l j
def vcell (l : List (Dr J A V Z)) (a : J → A) : J → Option (Z × V) :=
  fun j => (tab I l j).map fun t => (t.1, t.2 (a j))
def vch (x : X) (T : V →+ A) : List (Dr J A V Z) → List Msg → List C
  | ϱ :: l, m :: ms => K.H x T ((ϱ :: l).map Prod.fst) (m :: ms) (digests (vcell I (ϱ :: l) 0))
      (salts (I.opened x (m :: ms) (vch x T l ms))
        (vcell I (ϱ :: l) (I.ans x (m :: ms) (vch x T l ms)))) :: vch x T l ms
  | _, _ => []

set_option linter.unusedSectionVars false
theorem tab_none (l : List (Dr J A V Z)) (j : J) (h : l.length ≤ I.rnd j) : tab I l j = none := by
  induction l with
  | nil => rfl
  | cons ϱ l ih =>
    simp only [List.length_cons] at h
    rw [tab, ih (by omega)]; simp; omega
theorem vcell_congr (l : List (Dr J A V Z)) {a b : J → A} {j : J}
    (h : I.rnd j < l.length → a j = b j) : vcell I l a j = vcell I l b j := by
  by_cases c : I.rnd j < l.length
  · simp only [vcell, h c]
  · simp only [vcell, tab_none I l j (by omega), Option.map_none]
theorem dig_vcell (l : List (Dr J A V Z)) (a : J → A) :
    digests (vcell I l a) = digests (vcell I l 0) := by
  funext j; simp only [digests, vcell, Option.map_map]; rfl
theorem pre_cons (a : C) (c : List C) (i : ℕ) (h : i ≤ c.length) : pre (a :: c) i = pre c i := by
  simp only [pre, List.length_cons]; rw [show c.length + 1 - i = (c.length - i) + 1 by omega]; rfl

theorem fold_inv {x w} (hw : I.R x w) (T r) (l : List (Dr J A V Z)) :
    let st := fold I K x w T r l
    st.k = l.map Prod.fst ∧ st.c.length = l.length ∧ fed (I.msg x w r) st.c = st.m ∧
    st.cell = vcell I l (fun j => I.leaf x w r (pre st.c (I.rnd j)) j) ∧ vch I K x T l st.m = st.c ∧
    salts (I.opened x st.m st.c.tail) st.cell
      = salts (I.opened x st.m st.c.tail) (vcell I l (I.ans x st.m st.c.tail)) := by
  induction l with
  | nil => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | cons ϱ l ih =>
    obtain ⟨h1, h2, h3, h4, h5, -⟩ := ih
    simp only [fold]
    generalize fold I K x w T r l = st at *
    have e : (fun j => if I.rnd j = l.length then
        some ((ϱ.2 j).1, (ϱ.2 j).2 (I.leaf x w r st.c j + ϱ.1)) else st.cell j)
        = vcell I (ϱ :: l) (fun j => I.leaf x w r (pre st.c (I.rnd j)) j) := by
      funext j
      by_cases c : I.rnd j = l.length
      · simp [vcell, tab, c, pre, h2]
      · simp [h4, vcell, tab, c]
    have s : salts (I.opened x (I.msg x w r st.c :: st.m) st.c)
          (vcell I (ϱ :: l) (fun j => I.leaf x w r (pre st.c (I.rnd j)) j))
        = salts (I.opened x (I.msg x w r st.c :: st.m) st.c)
          (vcell I (ϱ :: l) (I.ans x (I.msg x w r st.c :: st.m) st.c)) := by
      funext j
      simp only [salts]
      split_ifs with o
      · rw [vcell_congr I (ϱ :: l) (b := I.ans x (I.msg x w r st.c :: st.m) st.c)]
        intro hj
        rw [← h3] at o ⊢
        exact (I.honest x w r st.c j hw (by simp at hj; omega) o).symm
      · rfl
    rw [e]
    refine ⟨by simp [h1], by simp [h2], by simp [fed, h3], ?_, ?_, s⟩
    · funext j
      exact vcell_congr I _ fun hj => by rw [pre_cons _ _ _ (by simp at hj; omega)]
    · simp only [vch, h5, s, h1, List.map_cons]
      rw [dig_vcell I (ϱ :: l) fun j => I.leaf x w r (pre st.c (I.rnd j)) j]

theorem vch_unique (x T) (Q : List C → Msg) (l : List (Dr J A V Z)) : ∀ c c' : List C,
    c.length = l.length → c'.length = l.length → vch I K x T l (fed Q c) = c →
    vch I K x T l (fed Q c') = c' → c = c' := by
  induction l with
  | nil => intro c c' h h' _ _; simp at h h'; rw [h, h']
  | cons ϱ l ih =>
    intro c c' h h' e e'
    obtain _ | ⟨a, c⟩ := c
    · simp at h
    obtain _ | ⟨a', c'⟩ := c'
    · simp at h'
    have : c = c' := ih c c' (by simpa using h) (by simpa using h')
      (List.cons.inj e).2 (List.cons.inj e').2
    subst this
    exact e.symm.trans e'

theorem ideal_free (pwi : I.PWI K.Good) {x w w'} (hw : I.R x w) (hw' : I.R x w') (T) :
    idealT I K T x w = idealT I K T x w' := by
  have iff : ∀ {w}, I.R x w → ∀ l r (v : View Msg C),
      ((fold I K x w T r l).m, (fold I K x w T r l).c) = v ↔
      (v.2.length = l.length ∧ vch I K x T l v.1 = v.2) ∧ fed (I.msg x w r) v.2 = v.1 := by
    intro w hw l r v
    obtain ⟨-, h2, h3, -, h5, -⟩ := fold_inv I K hw T r l
    constructor
    · rintro rfl; exact ⟨⟨h2, h5⟩, h3⟩
    · rintro ⟨⟨a, b⟩, c⟩
      have := vch_unique I K x T (I.msg x w r) l _ _ h2 a (by rw [h3, h5]) (by rw [c, b])
      rw [← h3, this, c]
  have rc : ∀ {w}, I.R x w → ∀ l r, record I K x T (fold I K x w T r l)
      = (fun o : Option (View Msg C) => (T, l.map Prod.fst, digests (vcell I l 0), o.map fun v =>
          (v, salts (I.opened x v.1 v.2.tail) (vcell I l (I.ans x v.1 v.2.tail)))))
        (if K.Good x ((fold I K x w T r l).m, (fold I K x w T r l).c)
          then some ((fold I K x w T r l).m, (fold I K x w T r l).c) else none) := by
    intro w hw l r
    obtain ⟨h1, -, -, h4, -, h6⟩ := fold_inv I K hw T r l
    simp only [record, h1, h6]
    rw [h4, dig_vcell]
    split_ifs <;> rfl
  refine ext_E fun f => ?_
  simp only [idealT, rounds_ideal, E_bind, E_map, E_ret]
  rw [E_comm, E_comm (I.coins x w')]
  refine E_congr' _ fun l hl => ?_
  have hl := draws_len _ _ l hl
  have := fixed_coins_law (I.coins x w) (I.coins x w') (I.msg x w) (I.msg x w') _ _ _ (K.Good x)
    (iff hw l) (iff hw' l) fun v c g => pwi x w w' v hw hw' (hl ▸ c.1) g
  simp only [rc hw, rc hw']
  have := congrArg (fun μ : Law (Option (View Msg C)) => μ.E fun o =>
    f (T, l.map Prod.fst, digests (vcell I l 0), o.map fun v =>
          (v, salts (I.opened x v.1 v.2.tail) (vcell I l (I.ans x v.1 v.2.tail))))) this
  simpa only [E_map] using this
end Reproofs
