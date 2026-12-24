import CommitFirst.FrontRefinement
/-! The prover's side of the round-by-round soundness: messages of the wire's sizes exist for every coin (HW), following a tree that the prover wins (FW). -/
set_option autoImplicit false
set_option linter.deprecated false
namespace CommitFirst.ByteVerifier
open TerminalVerifier (F)
open SampledLists SampledLists.Pt SampledLists.MaskedFront SampledLists.FlatSoundness Finset CompiledCircuits LayoutChecks
/-- a round of tops -/
def Rs.cm (r : Rs) : Bool := r.sk = 4 && r.n ≠ 0
/-- as At, but tops are free -/
def At' (τ : Tr) (r : Rs) (i : ℕ) (m : Ln) (nm : ℕ → Tm) (c : A) : Prop := (r.cm = false → τ.1.M[i]! = m) ∧ τ.2 i = nm ∧ τ.1.C[i]! = c
/-- round by round: some message of the round's size, then every array of coins -/
def HW : List Rs → ℕ → (Tr → Prop) → Prop
  | [], _, P => ∀ τ, P τ
  | r :: l, i, P => ∃ m nm, m.size = r.w ∧ ∀ x : r.Co, HW l (i + 1) fun τ => At' τ r i m nm (.ofFn x) → P τ
variable {α β : Type}
def FW (l : List Rs) (i : ℕ) (t : Pt α) (Φ : Tr → α → Prop) : Prop :=
  ∀ Q l' (P : Tr → Prop), Wins Q t → (∀ a, Q a → HW l' (i + l.length) fun τ => Φ τ a → P τ) → HW (l ++ l') i P
theorem HW.mono : ∀ {l i} {P Q : Tr → Prop}, HW l i P → (∀ τ, P τ → Q τ) → HW l i Q
  | [], _, _, _, h, f => fun τ => f τ (h τ)
  | _ :: _, _, _, _, ⟨m, nm, a, h⟩, f => ⟨m, nm, a, fun x => (h x).mono fun τ a b => f τ (a b)⟩
theorem win_bind {Q : β → Prop} {f : α → Pt β} : ∀ {t : Pt α}, Wins Q (t.bind f) → Wins (fun a => Wins Q (f a)) t
  | .ret _, h => .ret h
  | .round .., h => by cases h with | round m q => exact .round m fun c => win_bind (q c)
theorem enc_F (f : ℕ → F) (n) : ∃ m : Ln, m.size = 2 * n ∧ ∀ i < n, el m i = f i :=
  ⟨tab (2 * n) fun j => if j % 2 = 0 then (f (j / 2)).lo else (f (j / 2)).hi, tab_size .., fun i h => by
    rw [el, tab_get _ (by omega), tab_get _ (by omega), if_pos (by omega), if_neg (by omega),
      show 2 * i / 2 = i by omega, show (2 * i + 1) / 2 = i by omega]⟩
theorem enc_fin {n} (y : Fin n → F) : ∃ m : Ln, m.size = 2 * n ∧ (fun j : Fin n => el m j) = y :=
  (enc_F (fun i => if h : i < n then y ⟨i, h⟩ else 0) n).imp fun _ h => ⟨h.1, funext fun j => (h.2 j j.2).trans (dif_pos j.2)⟩
namespace FW
variable {l l2 : List Rs} {i : ℕ} {t : Pt α} {Φ Ψ : Tr → α → Prop}
theorem ret {a} (h : ∀ τ, Φ τ a) : FW [] i (.ret a) Φ := fun _ _ _ q k => by cases q; exact (k a ‹_›).mono fun τ x => x (h τ)
theorem mono (h : FW l i t Φ) (f : ∀ τ a, Φ τ a → Ψ τ a) : FW l i t Ψ := fun Q l' P q k => h Q l' P q fun a x => (k a x).mono fun τ y z => y (f τ a z)
theorem at' {j} (e : i = j) (h : FW l j t Φ) : FW l i t Φ := e ▸ h
theorem bind {f : α → Pt β} {Θ : Tr → β → Prop} (h : FW l i t Φ) (g : ∀ a, FW l2 (i + l.length) (f a) fun τ b => Φ τ a → Θ τ b) :
    FW (l ++ l2) i (t.bind f) Θ := fun Q l' P q k => by
  rw [List.append_assoc]
  exact h _ _ P (win_bind q) fun a x => g a Q l' _ x fun b y => by
    rw [Nat.add_assoc, ← List.length_append]; exact (k b y).mono fun τ u v w => u (v w)
theorem bind0 {f : α → Pt β} {Θ : Tr → β → Prop} (h : FW l i t Φ) (g : ∀ a, FW [] (i + l.length) (f a) fun τ b => Φ τ a → Θ τ b) :
    FW l i (t.bind f) Θ := by simpa only [List.append_nil] using h.bind g
theorem roundC {r : Rs} {e M C fin k} (d : r.Co → C)
    (h : ∀ y, ∃ m nm, m.size = r.w ∧ ∀ x, FW l (i + 1) (k y (d x)) fun τ a => At' τ r i m nm (.ofFn x) → Φ τ a) :
    FW (r :: l) i (.round e M C fin k) Φ := fun Q l' P q g => by
  cases q with | round y q => ?_
  obtain ⟨m, nm, a, h⟩ := h y
  exact ⟨m, nm, a, fun x => h x Q l' _ (q _) fun a y => by
    rw [Nat.add_assoc, Nat.add_comm 1]; exact (g a y).mono fun τ u v w => u (v w)⟩
theorem round {r : Rs} {e M C fin k} (c : r.cm = false) (d : r.Co → C)
    (h : ∀ y, ∃ m nm, m.size = r.w ∧ ∀ x, FW l (i + 1) (k y (d x)) fun τ a => At τ i m nm (.ofFn x) → Φ τ a) :
    FW (r :: l) i (.round e M C fin k) Φ :=
  .roundC d fun y => (h y).imp fun _ => .imp fun _ => .imp_right fun h x => (h x).mono fun _ _ u v => u ⟨v.1 c, v.2⟩
theorem round1 {r : Rs} {e M C fin k} (c : r.cm = false) (em : Ln → M) (d : r.Co → C) (en : ∀ y, ∃ m, m.size = r.w ∧ em m = y)
    (h : ∀ m nm x, FW l (i + 1) (k (em m) (d x)) fun τ a => At τ i m nm (.ofFn x) → Φ τ a) : FW (r :: l) i (.round e M C fin k) Φ :=
  .round c d fun y => by obtain ⟨m, a, rfl⟩ := en y; exact ⟨m, fun _ => .leaf, a, h m _⟩
theorem free {M k} (h : ∀ y, FW l i (k y ()) Φ) : FW l i (.round 0 M Unit inferInstance k) Φ := fun Q l' P q g => by
  cases q with | round y q => exact h y Q l' P (q _) g
theorem dead {a} (h : ∀ τ, Φ τ a) : FW l i (.ret a) Φ := fun Q l' P q g => by
  cases q; have := (g a ‹_›).mono fun τ x => x (h τ)
  clear g; induction l generalizing i P with
  | nil => exact this
  | cons r l ih => exact ⟨.replicate r.w 0, fun _ => .leaf, by simp, fun x => ih _ (by
      rw [Nat.add_assoc, Nat.add_comm 1]; exact this.mono fun _ u _ => u)⟩
theorem close {Q} (h : FW l i t Φ) (q : Wins Q t) : HW l i fun τ => ∃ a, Q a ∧ Φ τ a := by
  simpa using h Q [] _ q fun a x τ y => ⟨a, x, y⟩
theorem iter {M : Type} {r : Rs} {e} (c : r.cm = false) (em : Ln → M) (en : ∀ y, ∃ m, m.size = r.w ∧ em m = y) : ∀ n i (u : Fin n → F → M → F → F) (w : Fin n → F → M → F) v, (∀ b x m v, u b x m v = v + w b x m) →
    FW (.replicate n r) i (SampledLists.iter e M n u v) fun τ o => (∀ b, o.1 b = τ.1.c (i + b) 0) ∧ o.2 = v + ∑ b, w b (τ.1.c (i + b) 0) (em τ.1.M[i + b]!)
  | 0, _, _, _, _, _ => .ret fun _ => by simp
  | n + 1, i, u, w, v, h => .round1 c em (fun x : r.Co => x ⟨0, by omega⟩) en fun m nm x => by
    rw [← List.append_nil (List.replicate n r)]
    refine (FW.iter c em en n (i + 1) _ (Fin.tail w) _ fun _ => h _).bind fun o => .ret fun τ a b => ?_
    have := b.c 0 (by omega)
    simp only [Fin.forall_fin_succ, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ, Nat.add_zero, this, b.1, a.1, a.2, h, Fin.tail,
      Nat.add_right_comm i 1, add_assoc, implies_true, true_and, add_comm 1]
theorem draws1 {e} {r : Rs} (m : Ln) (hm : m.size = r.w) : ∀ {n} (l : List Rs) i, l.length + 1 = n →
    FW ([r] ++ l) i (draws F e 8 n) fun τ c => (∀ a j, c a j = τ.1.c (i + a) j) ∧ (r.cm = false → τ.1.M[i]! = m)
  | _, l, i, rfl => .roundC (fun x j => x (j.castAdd _)) fun _ => ⟨m, fun _ => .leaf, hm, fun x => by
    have : FW l (i + 1) (draws F e 8 l.length) fun τ c => ∀ a j, c a j = τ.1.c (i + 1 + a) j := match l with
      | [] => .ret fun _ a => a.elim0
      | r :: l => (draws1 (.replicate r.w 0) (by simp) l _ rfl).mono fun _ _ => And.left
    refine this.bind0 fun o => .ret fun τ a b => ⟨?_, b.1⟩
    rw [Fin.forall_fin_succ]
    exact ⟨fun j => (At.c ⟨rfl, b.2⟩ j (by omega)).symm, fun c j => (a c j).trans (by rw [Fin.val_succ, Nat.add_right_comm, Nat.add_assoc])⟩⟩
termination_by _ l => l.length
theorem hr {r : Rs} (c : r.cm = false) (he : r.w = 4) (n i v) : FW (.replicate n r) i (Hr F n v)
    fun τ o => (∀ b, o.1 b = τ.1.c (i + b) 0) ∧ o.2 = v + τ.1.hv i n :=
  (FW.iter c (fun m => (el m 0, el m 1)) (fun y => (enc_fin ![y.1, y.2]).imp fun _ h => ⟨h.1.trans he.symm, Prod.ext (congrFun h.2 0) (congrFun h.2 1)⟩)
    n i _ (fun _ x m => x⁻¹ * m.1 + x * m.2) v fun _ _ _ _ => by rw [one_mul]).mono
    fun τ o a => ⟨a.1, by rw [a.2, Tx.hv, sum_eq, Finset.sum_range]; rfl⟩
theorem er {r : Rs} (c : r.cm = false) (he : r.w = 4) {n} (i) (p : Fin n → F) (v) : FW (.replicate n r) i (Er p v)
    fun τ o => (∀ b, o.1 b = τ.1.c (i + b) 0) ∧ o.2 = v + ∑ b : Fin n, ((τ.1.c (i + b) 0 + p b) * τ.1.m (i + b) 0 +
      (τ.1.c (i + b) 0 * τ.1.c (i + b) 0 + p b) * τ.1.m (i + b) 1) :=
  (FW.iter c (fun m (j : Fin 2) => el m j) (he ▸ enc_fin) n i _ (fun b x m => wP (fun _ => p b) x m) v fun _ _ _ _ => rfl).mono
    fun τ o a => ⟨a.1, by simp only [a.2, wP_two, CharTwo.sub_eq_add, sq]; rfl⟩
end FW
theorem front_fw (s : Sh) (b : ByteArray) (B : DB) (lk) (hN : s.NI = B.d.NI) (x : ℕ → TowerField.K) (mE : Ln) (hE : mE.size = 2 * s.pE) :
    FW s.fr 2 ((ax B.d.NI s.CBn).fr b s.Cn lk x).run fun τ o => τ.1.M[2]! = mE ∧ ((∀ i < 4, x i = (τ.1.M[0]!)[i]!.toBitVec) →
      let y := front2 s b B τ.1 lk
      o.v = y.v ∧ (∀ i, o.Ap i = y.Ap[i.1]!) ∧ (∀ z, o.ee z = y.ee[z.1]!) ∧ (∀ i, o.xc i = τ.1.c (s.iC + i) 0) ∧
        (frontOk s τ.1 = true → o.ok)) := by
  let r2 : Rs := { w := 4, g := s.gb 2 }
  rw [show s.fr = ([{ w := 2 * s.pE, g := s.gb 10, lag := 4 }] ++ .replicate ((B.d.NI + 9) / 8) { w := 0, g := s.gb 10 }) ++ ({ w := 4, g := s.gb 4 } ::
    (.replicate B.d.NI r2 ++ (.replicate 12 r2 ++ ({ w := 6, g := s.gb 4 } :: (.replicate 8 r2 ++ (.replicate s.CBn r2 ++ [])))))) by
    simp only [Sh.fr, List.replicate_add, List.append_assoc, List.append_nil, hN, r2, List.cons_append, List.nil_append]]
  refine .bind (FW.draws1 mE hE _ 2 (by simp; rfl)) fun c => ?_
  rw [show 2 + List.length _ = s.iN by simp [Sh.iN, hN]; omega]
  refine FW.round1 (M := Fin 2 → F) rfl (fun m j => el m j.1) (· ⟨0, Nat.succ_pos _⟩) enc_fin fun m1 _ η => ?_
  rw [Fr.lay]
  refine .bind (FW.er (r := r2) rfl rfl _ _ _) fun o1 => .bind (FW.hr (r := r2) rfl rfl _ _ _) fun o2 => ?_
  refine FW.round1 (M := Fin 3 → F) rfl (fun m j => el m j.1) (fun x => ((fun j => x ⟨j, by omega⟩, x ⟨3, by omega⟩), fun j => x ⟨5 + j, by omega⟩, x ⟨4, by omega⟩))
    enc_fin fun m2 _ y => ?_
  rw [Fr.step3]
  refine .bind (FW.hr (r := r2) rfl rfl _ _ _) fun o3 => .bind (FW.hr (r := r2) rfl rfl _ _ _) fun o4 => .ret ?_
  simp only [List.length_replicate]
  rw [show s.iN + 1 + B.d.NI + 12 + 1 + 8 = s.iC by rw [← hN]; rfl, show s.iN + 1 + B.d.NI + 12 + 1 = s.iU by rw [← hN]; rfl,
    show s.iN + 1 + B.d.NI + 12 = s.iT by rw [← hN]; rfl, show s.iN + 1 + B.d.NI = s.iH by rw [← hN]; rfl, show s.iN + 1 = s.iE from rfl]
  rintro ⟨t, nm⟩ h4 h3 hT h2 h1 hη ⟨hc, hm⟩
  refine ⟨hm rfl, fun hx => ?_⟩
  dsimp only at h1 h2 h3 h4 hc hx
  have cc : ∀ i, c (((ax B.d.NI s.CBn).fr b s.Cn lk x).nm i).1 (((ax B.d.NI s.CBn).fr b s.Cn lk x).nm i).2 = c0 t (nmN i) := fun i => hc _ _
  have eη : η ⟨0, by omega⟩ = t.c s.iN 0 := (hη.c 0 _).symm
  have ey : ∀ j h, y ⟨j, h⟩ = t.c s.iT j := fun j h => (hT.c j h).symm
  obtain rfl : t.M[s.iN]! = m1 := hη.1
  obtain rfl : t.M[s.iT]! = m2 := hT.1
  simp only [cc, eη, ey] at h1 h3 h4 ⊢
  generalize hw : Fr.wg ((ax B.d.NI s.CBn).fr b s.Cn lk x) _ _ o1.1 o2.1 _ _ = w at h3 h4 ⊢
  let a := ax B.d.NI s.CBn
  have p1 : ∀ u i, a.pos u i < 12288 ∧ a.pos u i / 4096 = i ∧ a.pos u i % 4096 = a.nH u := fun u i => by
    have : (a.nH u : ℕ) < 4096 := (a.nH u).2
    unfold Ax.pos; omega
  have thm : mem THa (pw th) = (th ^ ·) := (mem_tab _ _).trans (pw_eq _)
  have e0 : atN a.nI (MaskedFront.ten eqw o1.1) = gt (eqA s t) := by
    rw [eqA, hN]; exact lo_ten eqw o1.1 _ _ fun i => ⟨(CharTwo.sub_eq_add _ _).trans (by rw [h1.1]), h1.1 i⟩
  have eU : ∀ u i, (a.fr b s.Cn lk x).U (fun i => c0 t (nmN i)) (t.c s.iN 0) u i = (UA2 s t)[a.pos u i]! := fun u i => by
    have := lo_ten tw (fun j : Fin 8 => c0 t (B.d.NI + j.1)) (fun _ => 1) (fun j => c0 t (B.d.NI + j)) fun _ => ⟨rfl, rfl⟩
    refine Eq.trans ?_ (tab_get _ (p1 u i).1).symm
    rw [thm, pw_eq, hN, ← this]; rfl
  have e1 : a.atP w.wa = gt (waA s t) := by
    rw [← hw, waA]; refine atP_tab a fun u i => ?_
    rw [(p1 u i).2.1, (p1 u i).2.2, ← gt_N a.nH (hx_eq h2.1) u]; rfl
  have e2 : a.atP w.wb = gt (wbA s t (UA2 s t)) := by
    rw [← hw, wbA]; refine atP_tab a fun u i => ?_
    rw [(p1 u i).2.1, (p1 u i).2.2, ← eU, ← gt_N a.nH (hy_eq h2.1) u]; rfl
  have e3 : a.atP w.wc = gt (wcA s b B (UA2 s t) (eqA s t)) := by
    rw [← hw, wcA]; refine atP_tab a fun u i => ?_
    rw [← eU, tab_get _ (by have := (p1 u i).1; omega), sum_eq, hN, ← sumN a.nI]
    refine congrArg₂ (· * ·) rfl (sum_congr rfl fun I _ => ?_)
    rw [gt_N _ e0 I]
    show _ * mu b B _ _ = _
    unfold mu; split <;> simp [*]
  have f0 := lo_ten tw (fun j : Fin 2 => t.c s.iT (5 + j)) (fun _ => 1) (fun i => t.c s.iT (5 + i)) fun _ => ⟨rfl, rfl⟩
  have e4 : atN a.nF w.wf = gt (fmA s t) := funext fun i => by
    rw [gt_eq, fmA, tab_size, atN]
    split_ifs with c d d
    · rw [tab_get _ d, ← hw]; exact congrArg₂ (· * ·) rfl ((gt_N a.nF f0 _).trans (by rw [Equiv.apply_symm_apply]))
    all_goals first | omega | rfl
  have e5 : a.eq w = gt (eqA s t) := by rw [← hw]; exact e0
  have eW : a.W b w = wN b B (pullA b B (gt (waA s t)) (gt (wbA s t (UA2 s t))) (gt (wcA s b B (UA2 s t) (eqA s t)))) (mem THa (pw th)) := by
    rw [Ax.W, e1, e2, e3, thm]; rfl
  have e6 : w.η = t.c s.iN 0 := by rw [← hw]; rfl
  have x3 : atN a.nU _ = _ := hx_eq h3.1
  have y3 : atN a.nU _ = _ := hy_eq h3.1
  have y4 : atN a.nC _ = _ := hy_eq h4.1
  refine ⟨?_, fun i => ?_, fun z => ?_, h4.1, fun k => ?_⟩
  · show o4.2 = _
    rw [h4.2, h3.2, h2.2, h1.2, a.kc_exe, CharTwo.sub_eq_add, CharTwo.sub_eq_add]
    simp only [front2, mem_tab]
    rw [x3, y3, e5, eW, ioF_eq]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) rfl) rfl) rfl
    · simp only [v0, sum_eq, Finset.sum_range (n := 3), hN, Finset.sum_range (n := B.d.NI)]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ rfl) rfl) rfl) ?_
      · show (Polynomial.X ^ 3 + Polynomial.X + 1 : Polynomial F).eval _ * ∑ j : Fin 2, _ = _
        rw [Fin.sum_univ_two]
        exact congrArg₂ (· * ·) (by simp [pow_succ]) (congrArg₂ (· + ·) (one_mul _) (congrArg₂ (· * ·) (pow_one _) rfl))
      · refine Eq.trans (sum_congr rfl fun i _ => ?_) (sumN a.nF _)
        rw [← gt_N _ e4, ← hw, ioF_eq, ← hx _ (a.nF i).2]; rfl
    · show gOne _ (a.Gs b w) = _
      rw [Ax.Gs, e1, e2, e3, e4, e5, e6, eW]; rfl
  · show (a.fr b s.Cn lk x).Ap _ _ _ i = _
    rw [a.Ap_exe, x3, y4, Ax.Ts, Ax.Gs, e1, e2, e3, e4, e5, e6, eW]
    simp only [front2, ioF_eq]
    exact Array.getElem!_eq_getD.symm
  · show (a.fr b s.Cn lk x).ee _ _ z = _
    rw [a.ee_exe, y3, eW]
    exact (tab_get _ z.2).symm
  · simp only [frontOk, Bool.and_eq_true] at k
    exact ⟨nz_ok h2.1 k.1.1, nz_ok h3.1 k.1.2, nz_ok h4.1 k.2⟩
end CommitFirst.ByteVerifier
#print axioms CommitFirst.ByteVerifier.front_fw
