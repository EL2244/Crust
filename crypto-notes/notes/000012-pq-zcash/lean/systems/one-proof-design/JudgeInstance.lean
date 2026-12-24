import TowerProofs.ModelParameters
/-! The hypotheses of judge_end_bound hold together, for a toy: a batch, a cut and a top over one leaf format,
whose link tests the rule of the step itself on the calls and tags that the handle lists. -/
namespace OneProof.Toy
open TowerProofs BlakeCipher SlotProgramsModel ModelParams Classical
open TowerField (K)
open Rows (In Out)

def fd (i : Fin 3) : Q × Q := (Q.of i, 0)
theorem fd_inj : Function.Injective fun i => (fd i).1 := fun i j e => Fin.ext (of_inj (by omega) (by omega) e)
noncomputable abbrev π : BlakeCipher.Par := par fd fd_inj
noncomputable abbrev κ : FamilyFormats.Par := ⟨false, 63, {ivD 0}, 0⟩
/-- format 0 lists a leaf, format 1 cuts its list, and format 2 is the top -/
def registry : Regy (Fin 3) := ⟨![.r1, .x 0, .y true 2 1 [1]], ![1, 2, 3], fun _ => 1, fun _ => 1, ![.dig 0, .ct, .ct], {2}⟩
/-- any value can be read from some list of words -/
noncomputable def read (α : Type) [Countable α] [Nonempty α] (w : List K) : α := (exists_surjective_nat α).choose w.length
theorem read_onto (α : Type) [Countable α] [Nonempty α] (a : α) : ∃ w, read α w = a :=
  have ⟨n, e⟩ := (exists_surjective_nat α).choose_spec a; ⟨.replicate n 0, by rw [read, List.length_replicate, e]⟩

abbrev Claim := Option (Fin 3) × Leaf.Dg × Leaf.Dg × Leaf.Dg
def statement (c : Claim) : List Leaf.Dg := if c.1 = some 0 then [c.2.1] else [c.2.1, c.2.2.1, c.2.2.2]
instance : Finite Leaf.Dg := .of_injective (fun d : Leaf.Dg => (d.a, d.b, d.c, d.d)) fun _ _ e => by
  simp only [Prod.mk.injEq] at e; exact Leaf.D.ext e.1 e.2.1 e.2.2.1 e.2.2.2
instance : Nonempty Leaf.Dg := ⟨⟨0, 0, 0, 0⟩⟩
abbrev Listed := List (Gt Unit) × List (FamilyFormats.St × FamilyFormats.St) × List (((Fin 3 ⊕ Unit) × Rows.D × Claim) × Out)

variable (nfm : Leaf.Dg → Leaf.Dg → Leaf.Dg → Leaf.Dg → OP In (Cell π) SealedCell.Mask) (T : SealedCell.Mask → Leaf.Dg)
  (Vf : (Gt Unit → Prop) → Leaf.Dg → Leaf.Dg → (ℕ → K) → Prop) (key : String → Leaf.Dg) (P : (In → Cell π) → SealedCell.Par)
/-- the verifiers: a claim, the handle, a tag -/
@[reducible] noncomputable def frame : JB π κ 1024 where
  b0 := { N := nf fd fd_inj id Function.injective_id (fun _ n => if n = 0 then [0] else []) fun _ _ => .inl 0
          H := hp fd fd_inj key, c := cfg [] 2, R := registry, α := Unit, W := Unit, p := fun _ => .rej, st := fun _ => [], E := fun _ _ _ => (),
          Valid := fun _ _ _ => False, gates := fun _ _ => [],
          L := ⟨Empty, Unit, Unit, Unit, Unit, ⟨Unit, fun _ _ _ _ _ => False, fun _ _ _ _ => False, fun _ _ _ _ _ _ => False, fun _ => id, fun _ => id, id, nofun, nofun, id, nofun⟩,
            nofun, nofun, nofun, nofun, nofun⟩
          lst := nofun, V := fun _ => True, nfm := nfm, T := T, Vf := Vf, alg := 1, depth := 48, par := P, D0 := ∅ }
  N := ⟨Unit, fun _ => ivD 0, fun _ _ _ => rfl, fun _ => Finset.mem_singleton_self _, fun _ => 1, fun _ i => i, fun _ _ => 0, fun _ _ => 1⟩
  DK := ∅
  α := Claim × Out
  β := Claim × Out
  RU := Claim
  chk _ _ := True
  q f := .commit 0 (.send 4 fun m => let x := read ((Leaf.Dg × Leaf.Dg × Leaf.Dg) × Out) m; .ret ((some f, x.1), x.2))
  ql _ := .commit 0 (.send 1 fun a => .send 1 fun t => let y : Leaf.Dg := ⟨a 0, a 1, a 2, a 3⟩; .ret ((none, y, y, y), read Out (List.ofFn t)))
  lh _ := 0
  il _ := 0
  st a := statement a.1
  lst a := a.1.2.1
  tg := id
  tl := id
  Tru _ _ := True
  Valid _ _ _ := True
  ValidL _ _ _ := True
  gates _ w := (read Listed w).1
  kg _ w := (read Listed w).2.1
  vg _ w := (read Listed w).2.2
/-- the rule of a step follows from the calls and tags that w lists -/
def Rule (w : List K) (c : Claim) : Prop := let j := frame nfm T Vf key P
  match c.1 with
  | some f => ∀ B Iss Vt, j.b0.sys.Fn B Iss → (∀ g ∈ j.gates (.inl f) w, Iss g) → (∀ v ∈ j.vN f w, Vt v) →
      registry.Rel j.b0.c (j.b0.Is B) (j.NdM (fun f _ => registry.rank f) B Vt (registry.rank f)) (j.Lf Vt) f (statement c)
  | none => ∀ h B Iss, (∀ e, B e → h e.1 = e.2) → j.b0.sys.Fn B Iss → (∀ g ∈ j.gates (.inr ()) w, Iss g) →
      j.b0.c.Item (j.b0.sys.m.env h Iss) (j.b0.sys.m.Q h B) c.2.1
@[reducible] noncomputable def world : JB π κ 1024 := { frame nfm T Vf key P with
  chk := Rule nfm T Vf key P
  Valid := fun f a w => a.1.1 = some f ∧ Rule nfm T Vf key P w a.1
  ValidL := fun _ a w => a.1.1 = none ∧ Rule nfm T Vf key P w a.1 }
noncomputable instance : Fintype (world nfm T Vf key P).Mu := Fintype.ofFinite ((Fin 3 ⊕ Unit) × Rows.D × Claim)

theorem hyp (ε) : let j := world nfm T Vf key P
    Build.HypM j.b j.l j.vN j.Lf (fun f _ => registry.rank f) (j.NdM fun f _ => registry.rank f) ε where
  nodeRBR f := IOP.peek_safe (V := (world nfm T Vf key P).Valid f) fun _ _ _ _ c => ⟨rfl, c⟩
  leafRBR f := IOP.peek_safe (V := fun a w => True → (world nfm T Vf key P).ValidL f a w) fun _ _ _ _ _ c _ => ⟨rfl, c⟩
  nodeCert _ _ _ _ _ _ := trivial
  leafCert _ _ _ _ _ _ := trivial
  nodeRows B Iss Vt f a w n v g t := by
    have r := v.2; rw [Rule, v.1] at r; exact r B Iss Vt ⟨n.1, n.2, n.3, n.4, n.5, n.6, n.7⟩ g t
  leafRows h B Iss f a w e n v g := by
    have r := v.2; rw [Rule, v.1] at r; exact r h B Iss e ⟨n.1, n.2, n.3, n.4, n.5, n.6, n.7⟩ g
  wt f := by fin_cases f <;> simp [Regy.WT, registry]
  ws f := by fin_cases f <;> simp [Regy.WS, Regy.shape, Regy.size, registry]
  fit := ⟨⟨nm_ok _ _ (by omega), fun k => nm_ok _ _ (by rcases k with f | f | _ | _ <;> first | (fin_cases f <;> simp [Regy.shape, registry]) | simp)⟩, if_neg fun h => absurd h.1 (by show ¬ 64 ≤ "list".length; decide),
    nm_ok _ _ (by omega), fun k m => by
      obtain ⟨f, a, rfl⟩ := Finset.mem_image.1 m; cases Finset.mem_singleton.1 a; simp [Regy.st, Regy.top, Regy.size, registry]⟩

theorem small : let j := world nfm T Vf key P; Build.Small j.b j.l (1 / 2 ^ 132) where
  he := by norm_num
  h0 := Sig.not_rb_empty
  hk _ m := nomatch m
  h1 := Sig.not_rb_empty
  c0 := ⟨(Finset.card_union_le _ _).trans (le_trans (add_le_add Finset.card_image_le Finset.card_image_le) (by simp)), by simp, by simp,
    (Nat.mul_le_mul_right _ Finset.card_image_le).trans (by simp [registry])⟩

/-- so the bound of judge_end_bound holds in this world -/
theorem bound (A) {C : ℕ} (c : C ≤ 2 ^ 129) : let j := world nfm T Vf key P
    (∀ ω, ((j.game A).calls ((j.I3 (by decide) (by decide)).ans ω)).length ≤ C) →
    (j.I3 (by decide) (by decide)).PrC j.D0 (fun ω => j.Acc (by decide) (by decide) A ω ∧ ¬ j.Wit (by decide) (by decide) A ω) ≤ Build.bnd (1 / 2 ^ 132) C + C / 2 ^ 511 :=
  JB.judge_end_bound (μ := fun f _ => registry.rank f) _ _ A (hyp nfm T Vf key P _) (small nfm T Vf key P) c
#print axioms hyp
#print axioms small
#print axioms bound
end OneProof.Toy
