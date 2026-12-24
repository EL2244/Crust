import Statement.KeyedStatement
/-! General lemmas. Counting over ciphers, degrees, the clear code. -/
open Classical
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace ReadStatement.Planted
theorem xor_def (x y : W) : x.xor y = ⟨x.a ^^^ y.a, x.b ^^^ y.b, x.c ^^^ y.c, x.d ^^^ y.d⟩ := rfl
theorem xx (a b : U) : a ^^^ b ^^^ b = a := by rw [UInt64.xor_assoc, UInt64.xor_self, UInt64.xor_zero]
def uF : U ≃ Fin (2 ^ 64) := ⟨(·.toFin), .ofFin, fun _ => rfl, fun _ => rfl⟩
instance : Finite U := .of_equiv _ uF.symm
instance : Finite W := .of_injective (fun x : W => (x.a, x.b, x.c, x.d)) fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h => by simpa using h
theorem fin : Finite (Ciph × W) := inferInstance
instance : Nontrivial W := ⟨0, IV, by decide⟩
def xp (b : U × U) : Equiv.Perm Blk := Function.Involutive.toPerm (fun x => (⟨x.1.a ^^^ b.1, x.1.b ^^^ b.2, x.1.c, x.1.d⟩, x.2)) fun x => by simp [xx]
def lo (x : W) : U × U := (x.a, x.b)
abbrev Ω := Ciph × W
theorem thin {A : Ω → Prop} (e : U × U → Ω → Ω) (h : ∀ b c x y, A x → A y → e b x = e c y → b = c ∧ x = y) : (Nat.card {x // A x} : ℝ) ≤ 1 / 2 ^ 128 * Nat.card Ω := by
  have := Nat.card_le_card_of_injective (fun x : {x // A x} × (U × U) => e x.2 x.1.1) fun x y q =>
    have k := h _ _ _ _ x.1.2 y.1.2 q; Prod.ext (Subtype.ext k.2) k.1
  rw [Nat.card_prod, Nat.card_prod U, Nat.card_congr uF, Nat.card_fin] at this
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
  exact_mod_cast this
/-- 128 bits of one answer meet a given value for few ciphers. -/
theorem rare (u : Call) (d : U × U) : (Nat.card {x : Ω // lo (cmp (x.1 ·) u).1 = d} : ℝ) ≤ 1 / 2 ^ 128 * Nat.card Ω := by
  have k : ∀ (E : Ciph) b, lo (cmp (fun m => (E m).trans (xp b)) u).1 = ((lo (cmp (E ·) u).1).1 ^^^ b.1, (lo (cmp (E ·) u).1).2 ^^^ b.2) := fun E b => by
    have : ∀ a b c : U, a ^^^ b ^^^ c = a ^^^ c ^^^ b := fun _ _ _ => by ac_rfl
    exact Prod.ext (this ..) (this ..)
  refine thin (fun b x => (fun m => (x.1 m).trans (xp b), x.2)) fun b c x y e g h => ?_
  have q := congrArg (fun x : Ω => lo (cmp (x.1 ·) u).1) h
  simp only [k, e, g, Prod.mk.injEq, UInt64.xor_right_inj] at q
  obtain rfl : b = c := Prod.ext q.1 q.2
  exact ⟨rfl, Prod.ext (funext fun m => Equiv.ext fun s => (xp b).injective (congrArg (· s) (congrFun (congrArg Prod.fst h) m))) (congrArg (·.2) h)⟩
/-- 128 bits of the key meet a value fixed by the cipher for few keys. -/
theorem rare_key (g : Ciph → U × U) : (Nat.card {x : Ω // lo x.2 = g x.1} : ℝ) ≤ 1 / 2 ^ 128 * Nat.card Ω :=
  thin (fun b x => (x.1, ⟨b.1, b.2, x.2.c, x.2.d⟩)) fun b c ⟨E, _, _, _, _⟩ ⟨F, _, _, _, _⟩ e g h => by
    simp only [Prod.mk.injEq, W.mk.injEq] at h
    obtain ⟨rfl, p, q, rfl, rfl⟩ := h
    cases e.trans g.symm; exact ⟨Prod.ext p q, rfl⟩
theorem pos : (0 : ℝ) < Nat.card Ω := by exact_mod_cast Nat.card_pos
theorem card_or {p q r : Ω → Prop} (h : ∀ E, p E → q E ∨ r E) : (Nat.card {E // p E} : ℝ) ≤ Nat.card {E // q E} + Nat.card {E // r E} := by
  have : ({E | p E} : Set Ω).ncard ≤ _ := (Set.ncard_le_ncard (t := {E | q E} ∪ {E | r E}) h).trans (Set.ncard_union_le _ _)
  exact_mod_cast this
theorem card_mono {p q : Ω → Prop} (h : ∀ E, p E → q E) : (Nat.card {E // p E} : ℝ) ≤ Nat.card {E // q E} := by
  have : ({E | p E} : Set Ω).ncard ≤ _ := Set.ncard_le_ncard (t := {E | q E}) h
  exact_mod_cast this
abbrev Two := Pg (List ByteArray × (W → Pg Unit))
/-- Digests differ on the log but for few ciphers: the part of Step that no validator touches. -/
def Inj (n : ℕ) : Prop := ∀ (P : Two) (Q : ℕ), (Nat.card {x : Ω // ∃ o ∈ (P.log x.1 Q).2,
  ¬ ((P.log x.1 Q).1 ∪ ((o.2 x.2).log x.1 Q).1).InjOn (cmp (x.1 ·) · |>.1)} : ℝ) ≤ (Q / 2 ^ n + Q ^ 2 / 2 ^ 240) * Nat.card Ω
theorem inj_of {V} (s : Step V) : Inj 120 := fun P Q => (card_mono fun _ ⟨o, m, n⟩ => ⟨o, m, fun h => n h.1⟩).trans (s P Q)
def Sure (V : Validator) (f : Cf) (C : Set Call) (κ : W) (fl : List ByteArray) : Prop := ∀ y z, Acc V f C κ fl y z → ∃ v, Reads V f C z z.ds 0 v ∧ V.sat fl.tail ⟨y, z.kind, v⟩
theorem step_sure {V} (i : Inj 120) (h : ∀ f C κ fl, Sure V f C κ fl) : Step V := fun P Q =>
  (card_mono fun _ ⟨o, m, n⟩ => ⟨o, m, fun a => n ⟨a, h _ _ _ _⟩⟩).trans (i P Q)
theorem log0 {α E} (P : Pg α) : (P.log E 0).1 = ∅ := by cases P <;> rfl
theorem step_or {V} (i : Inj 121) (B : Cf → W → List ByteArray → Prop) (r : ∀ (P : Two) Q, (Nat.card {x : Ω // ∃ o ∈ (P.log x.1 Q).2, B (cmp (x.1 ·)) x.2 o.1} : ℝ) ≤ 1 / 2 ^ 128 * Nat.card Ω)
    (h : ∀ f C κ fl, Sure V f C κ fl ∨ C.Nonempty ∧ B f κ fl) : Step V := fun P Q => by
  rcases Q with _ | Q
  · exact (card_mono fun E ⟨o, m, n⟩ => ⟨o, m, fun a => n ⟨a, (h _ _ _ _).resolve_right fun x => by simpa [log0] using x.1⟩⟩).trans ((i P 0).trans (by simp))
  refine (card_or fun E ⟨o, m, n⟩ => ?_).trans ((add_le_add (i P (Q + 1)) (r P (Q + 1))).trans ?_)
  · exact or_iff_not_imp_left.2 fun a => ⟨o, m, ((h _ _ _ _).resolve_left fun s => n ⟨not_not.1 fun b => a ⟨o, m, b⟩, s⟩).2⟩
  rw [← add_mul]; refine mul_le_mul_of_nonneg_right ?_ pos.le
  have : (1 : ℝ) ≤ (Q + 1 : ℕ) := by simp
  linarith
theorem step_but {V} (i : Inj 121) (u d) (h : ∀ f C κ fl, Sure V f C κ fl ∨ u ∈ C ∧ lo (f u).1 = d) : Step V :=
  step_or i (fun f _ _ => lo (f u).1 = d) (fun _ _ => (card_mono fun _ ⟨_, _, x⟩ => x).trans (rare u d)) fun f C κ fl => (h f C κ fl).imp_right (.imp_left fun m => ⟨u, m⟩)
/-- Step fails if one program of one call, or none, is lost on all but few ciphers. -/
theorem step_bite {V} (P : Two) {G : Ω → Prop} (g : (Nat.card {x // G x} : ℝ) ≤ 1 / 2 ^ 128 * Nat.card Ω) (h : ∀ x : Ω, G x ∨ ∃ o ∈ (P.log x.1 1).2,
    ¬ Sure V (cmp (x.1 ·)) ((P.log x.1 1).1 ∪ ((o.2 x.2).log x.1 1).1) x.2 o.1) : ¬ Step V := fun s => by
  have a := (card_or (p := fun _ => True) fun x _ => (h x).imp_right fun ⟨o, m, n⟩ => ⟨o, m, fun a => n a.2⟩).trans (add_le_add g (s P 1))
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => trivial)] at a
  have := pos
  generalize (Nat.card Ω : ℝ) = n at a this
  norm_num at a; linarith
/-- What depends on the answer at u holds on C only if u is in C. -/
theorem on_mem {f C P u} (h : On f C P) (k : ∀ g g', P g → P g' → lo (g u).1 = lo (g' u).1) : u ∈ C := by_contra fun n => by
  have := k _ _ (h f fun _ _ => rfl) (h (fun x => if x = u then (⟨~~~(f u).1.a, 0, 0, 0⟩, 0) else f x) fun x m => if_neg fun e : x = u => n (e ▸ m))
  simp [lo] at this
/-! Degrees. -/
theorem deg_lin (φ : U → U) (l : ∀ a b, φ (a ^^^ b) = φ a ^^^ φ b) : ∀ {d r}, Deg d r → Deg d fun x => φ (r x)
  | 0, _, h => fun x y => congrArg φ (h x y)
  | _ + 1, _, h => fun a => by simpa only [l] using deg_lin φ l (h a)
theorem deg_xor : ∀ {d r s}, Deg d r → Deg d s → Deg d fun x => r x ^^^ s x
  | 0, _, _, h, k => fun x y => congrArg₂ _ (h x y) (k x y)
  | _ + 1, r, s, h, k => fun a => by convert deg_xor (h a) (k a) using 2; beta_reduce; ac_rfl
theorem deg_up : ∀ {d r}, Deg d r → Deg (d + 1) r
  | 0, _, h => fun _ _ _ => congrArg₂ _ (h _ _) (h _ _)
  | _ + 1, _, h => fun a => deg_up (h a)
theorem deg_le {d e r} (h : Deg d r) (l : d ≤ e) : Deg e r := by induction l; exacts [h, deg_up ‹_›]
theorem deg_const (d c) : Deg d fun _ => c := deg_le (d := 0) (fun _ _ => rfl) d.zero_le
theorem deg_var (j) : Deg 1 fun x => x j := fun a x y => by
  have : ∀ x a : U, x ^^^ a ^^^ x = a := fun x a => by rw [UInt64.xor_comm x, xx]
  simp only [this]
theorem andx (a b c : U) : (a ^^^ b) &&& c = (a &&& c) ^^^ (b &&& c) := by
  apply UInt64.toBitVec_inj.1; ext i; simp [Bool.and_xor_distrib_right]
theorem deg_and : ∀ {d r s}, Deg d r → Deg 1 s → Deg (d + 1) fun x => r x &&& s x
  | 0, r, s, h, k => by
    convert deg_lin (· &&& r 0) (fun _ _ => andx ..) k using 2; rw [h _ 0, UInt64.and_comm]
  | d + 1, r, s, h, k => fun a => by
    have k' : Deg 1 fun x => s fun j => x j ^^^ a j := by convert deg_xor (deg_up (k a)) k using 2; rw [xx]
    convert deg_xor (deg_and (h a) k') (deg_lin (· &&& (s (fun j => 0 ^^^ a j) ^^^ s 0)) (fun _ _ => andx ..) h) using 2 with x
    have := k a x 0
    simp only [Pi.zero_apply] at this
    beta_reduce
    rw [← this]
    generalize r _ = a, s _ = c, r x = b, s x = d
    apply UInt64.toBitVec_inj.1; ext i h; simp only [UInt64.toBitVec_xor, UInt64.toBitVec_and, BitVec.getElem_xor, BitVec.getElem_and]
    cases a.toBitVec[i] <;> cases b.toBitVec[i] <;> cases c.toBitVec[i] <;> cases d.toBitVec[i] <;> rfl
/-! The clear code: one place; the table is what dec reads off the call that gave the digest. -/
def clear (k : ℕ) (dec : ℕ → (ℕ → U) → U) : Code := ⟨1, k, 1, fun q => if q = 0 then [] else [[]], k, fun _ j x => x j, dec⟩
theorem at_id {k dec} {v : Table} (l : v.length = k) (q) : (clear k dec).at v q = v := by
  subst l; exact List.ext_getElem (by simp [Code.at, clear]) fun i _ h => by simp [Code.at, clear, h]
theorem few {V : Validator} (h : ∀ i l, ∃ k ≤ 2 ^ 12, ∃ d, V.code i l = clear k d) : Few V := fun i l => by
  obtain ⟨k, b, d, e⟩ := h i l
  simp only [e]
  refine ⟨⟨by simp [clear], b.trans (by norm_num), b, by simp [clear]⟩, fun s => (Set.encard_le_encard (t := {s 0}) ?_).trans (by rw [Set.encard_singleton]; exact one_le_pow₀ one_le_two)⟩
  rintro v ⟨a, m⟩
  obtain ⟨q, x, y⟩ := Set.one_le_encard_iff_nonempty.1 (show (1 : ℕ∞) ≤ _ from m)
  obtain rfl : q = 0 := Nat.lt_one_iff.1 x
  exact (at_id a 0).symm.trans y
def raw (u : Call) : List U := u.t :: u.lf :: [u.k, u.p, u.q].flatMap W.l
theorem reads {V : Validator} {f C z u k d} (e : V.code z.kind 0 = clear k d) (p : V.pass = fun _ _ _ _ _ => true) (m : u ∈ C) :
    Reads V f C z [(f u).1] 0 ((clear k d).col (raw u) []) := by
  simp only [Reads, e, p]
  refine ⟨[], raw u, rfl, ⟨[u], .cons ⟨m, rfl⟩ .nil, by simp [raw]⟩, ?_⟩
  have z : ((0, (clear k d).col (raw u) []) : ℕ × List U) ∈ {x : ℕ × List U | x.1 < (clear k d).n ∧ ∃ s, Col f C (f u).1 ((clear k d).route x.1) s ∧ True ∧
      x.2 = (clear k d).col (raw u) s} := ⟨Nat.one_pos, [], ⟨[], .nil, rfl⟩, trivial, rfl⟩
  refine ⟨Set.one_le_encard_iff_nonempty.2 ⟨_, z⟩, fun v => ⟨fun ⟨a, b⟩ => (at_id (k := k) a 0).symm.trans (b _ z), ?_⟩⟩
  rintro rfl
  have l : ((clear k d).col (raw u) []).length = k := by simp [Code.col, clear]
  refine ⟨l, ?_⟩
  rintro ⟨q, _⟩ ⟨x, s, ⟨_, y, rfl⟩, -, rfl⟩
  obtain rfl : q = 0 := Nat.lt_one_iff.1 x
  cases y; exact at_id l 0
abbrev Cut (fl : List ByteArray) : Prop := fl.map (min ·.size 65) = 40 :: .replicate 200 65 ++ 64 :: (List.replicate 16 [40, 65]).flatten
def V0 : Validator := ⟨fun _ _ _ _ => none, fun _ _ _ _ => none, fun _ _ => clear 0 fun _ _ => 0, fun _ _ _ _ _ => true,
  fun _ _ => [], fun _ => [], fun _ _ _ => true, fun _ _ _ _ => [], fun _ _ _ _ => []⟩
end ReadStatement.Planted
