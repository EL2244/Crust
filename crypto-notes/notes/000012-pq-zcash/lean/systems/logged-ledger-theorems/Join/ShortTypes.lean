import Join.SealHead
/-! The shorter item types: Tie with four names when p = 0, and a node's layout with fewer than eight steps a climb. -/
open Finset Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace LoggedLedger
open TapeTheorems TapeTheorems.NodeRounds TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car WitnessLedger WitnessLedger.Par WitnessLedger.Real
variable {B K Cp Gk Gm Rc Bd : Type} [Field B] [Field K] [Algebra F2 B] [Algebra F2 K] [Algebra B K] [IsScalarTower F2 B K] [Fintype Gm]
  {ga : Gm → (Gk → K) → K} {Dom : Rc → Prop} {Good : Rc → Bd → Prop}
/-- The same circuit on fewer records. -/
abbrev HL.on {Z : Sponge B K Cp} (c : HL ga Z Dom Good) (S : Rc → Prop) : HL ga Z (fun r => Dom r ∧ S r) Good :=
  ⟨c.Sg, c.X, c.len, c.tok, c.len_eq, c.cover, c.rk, c.down, _, c.t, c.body, fun r u d => c.iff r u d.1⟩
namespace Frame
variable {sy : Byte × Byte ≃ B} {C : Car} {D : Std C} {p : St B K (Fin 68) (Fin 4) → St B K (Fin 68) (Fin 4)}
section
variable {π : B →ₗ[F2] K} (lo : Low sy π) {L : Type} [Field L] {V : Side L} (hV : V.fill = D.fill ∧ ∀ s, V.H s = hB sy p (31, s))
/-- The words that are named when p = 0: both y0, B and B'. -/
def four : Fin 4 → Fin 6 := ![0, 1, 4, 5]
/-- **Tie when p = 0**: four calls, and both words y1 are zero. -/
noncomputable def tieLow (c : HL ga (blocks p) Dom Good) (w : Rc → Fin 6 → Fin 32 → c.X ⊕ B) (f : Rc → V.par.Form) (g : Rc → ℕ) (q : Bd → Ports (Wd 64))
    (h : ∀ r d k o, hshB sy (six (q (c.body r d)) k) o = (w r k o).elim d id) :
    HL ga (blocks p) (fun r => Dom r ∧ V.par.pb (f r).l = false) fun r b => Good r b ∧ Tie (f r) (g r) (q b) :=
  (c.on _).more (D.fl 64) (fun r (k : Fin 4) => D.fr sy (List.ofFn (w r (four k)) ++ cs sy (zero 64)) (0 + 2 ^ 51 * 12)) (by simp)
    ((HLin.all fun k : Fin 4 => HLin.comap (V' := c.X ⊕ Fin 4 × Fin 32) (named ga lo (fun _ => True) fun r =>
      ![(f r).N0 (2 * g r + 0), (f r).N0 (2 * g r + 1), (f r).sd.as[g r]?.getD 0, (f r).sd.as[prev (f r).sd.n (g r)]?.getD 0] k) id
        fun _ o => .inr (k, o)).and
      (HLin.linB ga (fun r (z : Fin 2 × Fin 32) => (w r ⟨2 + z.1, by omega⟩ z.2).elim (fun x => .proj (.inl x)) 0)
        fun r z => hshB sy z64 z.2 - (w r ⟨2 + z.1, by omega⟩ z.2).elim (fun _ => 0) id)) fun r d u => by
    have a : ∀ k, (hshB sy).symm ((blocks p).H (spell d (D.fr sy (List.ofFn (w r k) ++ cs sy (zero 64)) (0 + 2 ^ 51 * 12)))) =
        V.par.h (.nm (six (q (c.body r d)) k)) := fun k => by
      rw [← D.fr_eq sy (L := [(six (q (c.body r d)) k).1, zero 64]) (by
        rw [spell_app, byts_app, cs_spell, byts_syms _ _ (by simp), spell, List.map_ofFn]
        exact congrArg₂ _ ((congrArg (byts sy ∘ List.ofFn) (funext fun o => (h r d k o).symm)).trans (byts_rd sy (wd_len _))) (List.append_nil _).symm),
        V.h_eq, hV.2, Side.enc, hV.1]
      rfl
    have b : ∀ (x : Option ℕ) y, x.getD 0 = V.par.name y ↔ x = some (V.par.name y) := fun x y => by
      have := name_pos (P := V.par) y
      cases x <;> simp; omega
    have e : ∀ k, (∀ o, ((w r k o).elim (fun x => LinearMap.proj (.inl x)) 0 : (c.X ⊕ Fin 4 × Fin 32 → B) →ₗ[B] B) (Sum.elim d fun z =>
        (blocks p).H (spell d (D.fr sy (List.ofFn (w r (four z.1)) ++ cs sy (zero 64)) (0 + 2 ^ 51 * 12))) z.2) =
          hshB sy z64 o - (w r k o).elim (fun _ => 0) id) ↔ six (q (c.body r d)) k = z64 := fun k => by
      rw [← (hshB sy).injective.eq_iff, funext_iff]
      exact forall_congr' fun o => by rw [h]; cases w r k o <;> simp [eq_sub_iff_add_eq]
    simp only [Function.comp_def, Sum.elim_inr, a, id]
    refine ⟨fun ⟨x, y⟩ => ⟨fun j l => ?_, fun t => absurd (u.2.symm.trans t) nofun, (b _ _).1 (x 2 trivial), (b _ _).1 (x 3 trivial), fun _ j l => ?_⟩,
      fun t => ⟨fun k => ?_, fun z => ?_⟩⟩
    · interval_cases j; exacts [x 0 trivial, x 1 trivial]
    · interval_cases j; exacts [(e 2).1 fun o => y (0, o), (e 3).1 fun o => y (1, o)]
    · fin_cases k
      exacts [fun _ => t.n0 0 (by omega), fun _ => t.n0 1 (by omega), fun _ => (b _ _).2 t.a, fun _ => (b _ _).2 t.a']
    · obtain ⟨j, o⟩ := z
      fin_cases j
      exacts [(e 2).2 (t.z1 u.2 0 (by omega)) o, (e 3).2 (t.z1 u.2 1 (by omega)) o]
end
namespace NodeFmt
variable {R : Kit (bytes C)} {id : C.Ty} (N : NodeFmt sy D R id) (hR : R.h = hB sy p)
unseal seg in
/-- The layout of a node with cl steps a climb, for roots of depth at most cl. -/
noncomputable abbrev upto (cl : ℕ) : Lay (bytesB sy p D R hR) id :=
  {N.lay hR with
    cap _ := cl
    all _ x := ⟨_, le_rfl, .inl (N.tb_mem.mpr ⟨x, Nat.le_of_lt_succ x.1.2, rfl⟩)⟩
    Range r := ∀ i ≤ R.sys.last id, (r.st i).d.2.1 ≤ cl ∧ (r.st i).d.1.length = 64
    dep_le _ i h l := (h i l).1
    D_eq r d ys b _ g l hy h0 hm i hi := N.climbs hR hy h0 (fun _ _ => hm _) hi (l i) (g i hi).2 _
    top_eq r d ys q _ _ _ := funext fun o => (N.cap _ r q o).trans ((rd_byts sy _ _).trans (dif_neg (N.top _ o).2))}
theorem upto_eight : N.upto hR 8 = N.lay hR := rfl
variable {cl : ℕ} (h : cl ≤ 8)
/-- The verifier's last tests do not read the climbs. -/
def verTo (V : (N.lay hR).Ver ga) : (N.upto hR cl).Ver ga :=
  ⟨V.A, V.t, fun r u ys b e g s => V.acc r u ys b e (fun i l => ⟨(g i l).1.trans h, (g i l).2⟩) {s with}⟩
noncomputable def neatTo (cl : ℕ) : (N.upto hR cl).Neat := {N.neat hR with}
/-- A body whose roots have depth 0 is in range for every cl. -/
theorem flat {r u b} (g : (N.lay hR).Range r) (s : (N.lay hR).Shows r u (fun _ => []) b) (cl) :
    (N.upto hR cl).Range r ∧ (N.upto hR cl).Shows r u (fun _ => []) b :=
  ⟨fun i l => ⟨(s.len i l).symm.trans_le (Nat.zero_le _), (g i l).2⟩, {s with}⟩
include h in
/-- Its calls are calls of the layout with eight steps. -/
theorem ok_to {qn c b} (o : (N.neatTo hR cl).Ok qn c b) : (N.neat hR).Ok qn c b ∧ ∀ i k, c = (1, i, k + 1) → k < cl := by
  rcases c with ⟨_ | _ | _ | _, i, _ | k⟩ <;> first | exact ⟨o, nofun⟩ | skip
  exact ⟨⟨o.1, o.2.1.trans_le h, o.2.2⟩, by rintro _ _ ⟨⟩; exact o.2.1⟩
variable {J I A1 A2 T2 E σ Q : Type} [Fintype B] [Fintype K] [Fintype J] [Fintype I] [Fintype A1] [Fintype A2] [Fintype T2] [Fintype E]
  {M : NodeRounds.Sys F2 B K J I A1 A2 T2 E σ Q} (V : (N.lay hR).Ver (gates M)) (r0 : R.sys.Rec)
noncomputable def kinTo : Kin (bytesB sy p D R hR) M [id] fun _ _ => True where
  lay | ⟨0, _⟩ => N.upto hR cl
  ver | ⟨0, _⟩ => N.verTo hR h V
  r0 := r0
  Cφ := Empty
  aφ _ := Empty.elim
  hφ := by simp
/-- A node whose last tests fit the scalars Sc, and whose calls have distinct numbers below n, has an exact table of n calls. -/
theorem table {Sc : Type} [Fintype Sc] {ub : Sc → Fin 2 → K} (sc : Unit ⊕ V.t.Cn ↪ Sc) (sel : Fin M.k → Option (Empty ⊕ V.t.Ve))
    (hu : ∀ e φ, ub (sc e) 0 = ((HLin.pure _ fun _ => True).and V.t).ub e φ) (hz : ∀ e (_ : Empty ⊕ V.t.Bf), ub e 0 ≠ 0 → ∃ x, sc x = e)
    (own : ∀ r e w j, ((HLin.pure _ fun _ => True).and V.t).g r e w j ≠ 0 → ∀ v v', (∀ n, sel n = some w → v n = v' n) → gates M j v = gates M j v')
    (qn : N.Q ↪ ℕ) {n : ℕ} (f : ℕ × ℕ × ℕ → ℕ → ℕ) (lt : ∀ c b, (N.neatTo hR cl).Ok qn c b → f c b < n) (pos : 0 < n)
    (inj : ∀ c c' b b', (N.neatTo hR cl).Ok qn c b → (N.neatTo hR cl).Ok qn c' b' → f c b = f c' b' → c = c' ∧ b = b') :
    ∃ (T : Tab B K _ _ _ (Fin n) Sc) (m : T.Has ub (N.kinTo hR h V r0).all), m.Exact := by
  let k := N.kinTo hR h V r0
  let ne : ∀ j, (k.lay j).Neat := fun | ⟨0, _⟩ => N.neatTo hR cl
  let H := ((HLin.pure _ (N.upto hR cl).Range).and V.t).comap (fun l : List R.sys.Rec => l.getD 0 r0) fun _ x => (⟨⟨0, one_pos⟩, .inl x⟩ : k.all.X)
  let t := H.tests sc 0 sel
  have ht : ∀ l d, t.Hold (gates M) ub l d ↔ (k.wires ne).A l d := fun l d =>
    (H.tests_iff sc 0 sel hu hz (fun r => own (r.getD 0 r0)) l d).trans ⟨fun a => ⟨fun | ⟨0, _⟩ => a, nofun⟩, fun a => a.1 ⟨0, one_pos⟩⟩
  let ι := k.cells ne (fun | ⟨0, _⟩ => qn) (fun _ c b => (⟨f c b % n, Nat.mod_lt _ pos⟩ : Fin n)) fun
    | ⟨0, _⟩, ⟨0, _⟩, c, c', b, b', o, o', e => ⟨rfl, inj _ _ _ _ o o' (by
      have := Fin.mk.inj e; rwa [Nat.mod_eq_of_lt (lt _ _ o), Nat.mod_eq_of_lt (lt _ _ o')] at this)⟩
  exact ⟨_, ((k.wires ne).has t fun l d _ => (ht l d).mp).cells ι,
    Tab.Has.cells_exact _ _ ((k.wires ne).exact t (ub := ub) (h := fun l d _ => (ht l d).mp) fun l d _ => (ht l d).mpr)⟩
end NodeFmt
end Frame
end LoggedLedger
